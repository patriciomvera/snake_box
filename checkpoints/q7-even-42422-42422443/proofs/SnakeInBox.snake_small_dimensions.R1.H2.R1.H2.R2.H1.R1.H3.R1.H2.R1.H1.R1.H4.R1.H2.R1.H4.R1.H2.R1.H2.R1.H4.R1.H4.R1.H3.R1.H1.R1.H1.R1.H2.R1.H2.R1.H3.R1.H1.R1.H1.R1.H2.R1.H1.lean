import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34718 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926889590881) (lf 90169885884436) (lf 57349)) (node (lf 18144022470681) (lf 837755301926486044) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557187757) (lf 125354929586206) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202833862875) (lf 806241100657721370) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1122313) (lf 3260709) (lf 114359947362336) (lf 1122313)) (node (lf 15503532199) (lf 107214464712756) (lf 15503532199) (lf 15503532199)) (node (lf 869298094524989600) (lf 117661166649416) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504023753) (lf 135802975191108) (lf 15504023753) (lf 15504023753))) (node (node (lf 99516071190675) (lf 3490135) (lf 999906878006476868) (lf 99516071190675)) (node (lf 12819243183) (lf 1080966174479351866) (lf 12819243183) (lf 12819243183)) (node (lf 1925259) (lf 8412724189696705167388) (lf 1925259) (lf 1925259)) (node (lf 1144046262452601006) (lf 891800696276647944) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 8043492070650799079562) (lf 13087703092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564857) (lf 1135030260728823904) (lf 1564857) (lf 1564857)) (node (lf 14295802005) (lf 13289021559) (lf 14295802005) (lf 14295802005)) (node (lf 1040503) (lf 936857583540109324) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1138823) (lf 3318163) (lf 8191291198819703324692) (lf 1138823)) (node (lf 106113677910169) (lf 1116978478823964700) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971885) (lf 139649252048936) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332689952801) (lf 936847139521822752) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3326257) (lf 13288898596) (lf 1155211)) (node (lf 10920724719606218129416) (lf 138550008963196) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412634141899923931268) (lf 131956428636256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711753897) (lf 135804585820254) (lf 16711753897) (lf 16711753897))) (node (node (lf 5838725143) (lf 3195245) (lf 129757271130206) (lf 5838725143)) (node (lf 132503030849709) (lf 1080969473014235200) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448463) (lf 1008900885134966814) (lf 14027448463) (lf 14027448463)) (node (lf 132507057660081) (lf 7674728314962298044424) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521223397517) (lf 15302418532) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825639465) (lf 1135039056821846128) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 12013600776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 84671925010446) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1409392645) (lf 3260685) (lf 8191201130125690634266) (lf 1409392645)) (node (lf 811043) (lf 1026907585788018718) (lf 811043) (lf 811043)) (node (lf 8523341855) (lf 105564793733166) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 936847139790258212) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1216014782356905990) (lf 3178813) (lf 8707746005082144538672) (lf 1216014782356905990)) (node (lf 12416524425) (lf 1144021519413788718) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 7895918118056491204636) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930667) (lf 14898937907) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 417827) (lf 1117002668079775816) (lf 417827) (lf 417827)) (node (lf 123709085556937) (lf 963880282963492936) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056439) (lf 891790800940285964) (lf 2056439) (lf 2056439))) (node (node (lf 18144022454287) (lf 107213927677976) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 105563317338136) (lf 12416524441) (lf 12416524441)) (node (lf 16711852185) (lf 1062947927746248716) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492541) (lf 7674638246268285353998) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1105927) (lf 3162395) (lf 7674584212968361459744) (lf 1105927)) (node (lf 125906229469349) (lf 954855489308098600) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862469153) (lf 139650057355316) (lf 70922862469153) (lf 70922862469153)) (node (lf 16443547813) (lf 1112503468981616688) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3244363) (lf 999907981544636476) (lf 14161207443)) (node (lf 130304812884109) (lf 1116991672963498036) (lf 130304812884109) (lf 130304812884109)) (node (lf 876611) (lf 7084387479601361141788) (lf 876611) (lf 876611)) (node (lf 9298226494919463764140) (lf 891790800671850504) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10805780617) (lf 10201686040) (lf 10805780617) (lf 10805780617)) (node (lf 103915996881045) (lf 1144030866671910996) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698586323) (lf 9371972915721065496640) (lf 14698586323) (lf 14698586323)) (node (lf 8389566517) (lf 87970325725196) (lf 8389566517) (lf 8389566517))) (node (node (lf 122606352326799) (lf 1080947482781679640) (lf 122606352326799) (lf 122606352326799)) (node (lf 1126003273486450842) (lf 116558702215196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846151899) (lf 135799216537614) (lf 16846151899) (lf 16846151899)) (node (lf 14093884496544902398014) (lf 936826796409225230) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155655) (lf 70926889394241) (lf 891816090244972564) (lf 155655)) (node (lf 35736342732825) (lf 900827138327379996) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399665309) (lf 139648580960286) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612375) (lf 936847139119169562) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9740205143286557491204) (lf 3408169) (lf 129753110380576) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 116559776407636) (lf 15503581351) (lf 15503581351)) (node (lf 1614019) (lf 138551887888456) (lf 1614019) (lf 1614019)) (node (lf 16175128745) (lf 1062957276212330564) (lf 16175128745) (lf 16175128745))) (node (node (lf 99516071190661) (lf 3375457) (lf 1062963874557165648) (lf 99516071190661)) (node (lf 855780697969049742) (lf 1144016569262653498) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432077) (lf 9371954881531346681884) (lf 14027432077) (lf 14027432077)) (node (lf 70926084186193) (lf 8707583853505326350344) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1286173) (lf 12886040640) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1035953271707844708) (lf 1564851) (lf 1564851)) (node (lf 1761367) (lf 806229004821676040) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 108861047439372) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1204363) (lf 3514795) (lf 9933160468) (lf 1204363)) (node (lf 123705863938201) (lf 756691608145297438) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808194401697964) (lf 12886310976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321425) (lf 16577200160) (lf 15101321425) (lf 15101321425))) (node (node (lf 147336437276676) (lf 3473717) (lf 114360215797796) (lf 147336437276676)) (node (lf 97318121824393) (lf 878300895061114926) (lf 97318121824393) (lf 97318121824393)) (node (lf 7896134315035445444742) (lf 138553766936676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117019166727536808) (lf 135805525344364) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 14429659287) (lf 3342701) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833321) (lf 1135012668542779456) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827023) (lf 954857690277511208) (lf 1827023) (lf 1827023)) (node (lf 958515) (lf 13288669192) (lf 958515) (lf 958515))) (node (node (lf 103914386186381) (lf 16107724912) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362543129) (lf 1135043454868357240) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 98415418540040) (lf 14430150809) (lf 14430150809)) (node (lf 8255266875) (lf 891800696679301134) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 936857584479633434) (lf 4630683653)) (node (lf 1351717) (lf 1116979578335592478) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 131953073193006) (lf 17114341567) (lf 17114341567)) (node (lf 59930162274341) (lf 16577232932) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 927828394254614662) (lf 3350935) (lf 1062958375522631728) (lf 927828394254614662)) (node (lf 163834346455074) (lf 900818890849321012) (lf 163834346455074) (lf 163834346455074)) (node (lf 14027399365) (lf 9297870667660967264284) (lf 14027399365) (lf 14027399365)) (node (lf 1639378441399517284) (lf 16577822828) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466531) (lf 1144024269602144328) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906966728) (lf 963886880033259604) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 639588121490604044) (lf 2056371) (lf 2056371))) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 52229017165839) (lf 52229017165839)) (node (lf 1531963) (lf 131951596797976) (lf 1531963) (lf 1531963)) (node (lf 16711753881) (lf 806234502782550030) (lf 16711753881) (lf 16711753881)) (node (lf 139105067180221) (lf 891820487888896014) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617368583) (lf 3293467) (lf 7674638256163890004000) (lf 2617368583)) (node (lf 125906229436549) (lf 1026913083346157608) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421873) (lf 123157785346106) (lf 106115691421873) (lf 106115691421873)) (node (lf 9003074083391570215076) (lf 16577331248) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29138736029715) (lf 3178833) (lf 122058407919676) (lf 29138736029715)) (node (lf 1062952877965025420) (lf 1144013270727770164) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1679555) (lf 9297996768450533867548) (lf 1679555) (lf 1679555)) (node (lf 17114734823) (lf 5682263782215928414216) (lf 17114734823) (lf 17114734823))) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (node (lf 6936804533563976614036) (lf 1080981571400237142) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8043744303020015894674) (lf 9298276011418640646208) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 8707601870102859120652) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 1135014318682636312) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 131951865233436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1126021967331868826) (lf 108863664848916) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1148555360443547838) (lf 5903651739295679725588) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 548883) (lf 70926084087873) (lf 107762072190996) (lf 548883)) (node (lf 10625612834976808796184) (lf 963877533110681628) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100906021021) (lf 102265856147496) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 1062947928685772826) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 110511187370119) (lf 3162411) (lf 96768029491236) (lf 110511187370119)) (node (lf 22542605918217) (lf 123158389948512) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 138552693194836) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 114362497818704) (lf 16712081637) (lf 16712081637))) (node (node (lf 7822230220957885309074) (lf 3375461) (lf 1622144) (lf 7822230220957885309074)) (node (lf 62126769446959) (lf 954868683447631936) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027648652) (lf 9150666010240467468316) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1974509) (lf 8191093033839028895752) (lf 1974509) (lf 1974509))) (node (node (lf 15944730714125) (lf 13423370312) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564823) (lf 1117018065000661092) (lf 1564823) (lf 1564823)) (node (lf 14967038163) (lf 846775145363636232) (lf 14967038163) (lf 14967038163)) (node (lf 1693423836756623476) (lf 129751768203276) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1597587) (lf 3178761) (lf 87971265249306) (lf 1597587)) (node (lf 1008894837821505688) (lf 810734803673841694) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1564735) (lf 15033794656) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 1062937480976498720) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112711552966797) (lf 3408183) (lf 122056797306916) (lf 112711552966797)) (node (lf 97318121808009) (lf 954870335063883822) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 893035) (lf 13959618640) (lf 893035) (lf 893035))) (node (node (lf 14429708439) (lf 3391859) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 954873085252239432) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 53331750412361) (lf 9298275998224501112872) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 114358336749576) (lf 811091) (lf 811091))) (node (node (lf 103914386137229) (lf 16913031292) (lf 103914386137229) (lf 103914386137229)) (node (lf 8120639513) (lf 1144052853146370172) (lf 8120639513) (lf 8120639513)) (node (lf 16711868617) (lf 806241099718197260) (lf 16711868617) (lf 16711868617)) (node (lf 16980598971) (lf 891802895702589454) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 108861986963482) (lf 11074084997)) (node (lf 10773132748219717271556) (lf 94569275416616) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12819226783) (lf 105565196386356) (lf 12819226783) (lf 12819226783)) (node (lf 15906676963) (lf 1062947929356861476) (lf 15906676963) (lf 15906676963))) (node (node (lf 1204243) (lf 3547567) (lf 8707800048277673082928) (lf 1204243)) (node (lf 97318390243469) (lf 963869285632622644) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 900814493943660572) (lf 13490495625) (lf 13490495625)) (node (lf 132507057823917) (lf 1062971569863491678) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893321) (lf 3416479) (lf 10268893321) (lf 10268893321)) (node (lf 93091568025198314593337380) (lf 1026937272601968724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1080987069898670280) (lf 1144050656337707128) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9224480056518695862450) (lf 7231817308207136849932) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86441664369572064459407374) (lf 954846693215076376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 67624059232283) (lf 86871887822876) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117010369560772760) (lf 108861181026318) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 139105000128700) (lf 8707745986390446866446) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 11208302727) (lf 3178785) (lf 8191201133424225517600) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 1080956278874701864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171361) (lf 138550948364346) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892579) (lf 108864269082684) (lf 1892579) (lf 1892579))) (node (node (lf 46731190542357) (lf 3342673) (lf 999907982081507396) (lf 46731190542357)) (node (lf 3288719399) (lf 900827140340645946) (lf 3288719399) (lf 3288719399)) (node (lf 1695939) (lf 9150449837458353291292) (lf 1695939) (lf 1695939)) (node (lf 17114685671) (lf 8191020976244990836744) (lf 17114685671) (lf 17114685671))) (node (node (lf 50031738707987) (lf 13087604776) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002857884217955877012) (lf 1144031962425442390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531287650685304900) (lf 9298240000213807661152) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549861) (lf 96766418878476) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 878288799225069596) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221977629) (lf 92369580261406) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 9933086740) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841345) (lf 84672327663636) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 999907978860281876) (lf 1138821)) (node (lf 10625756967207516209176) (lf 1026927927893983260) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115557073053) (lf 123156577386536) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918370892693662) (lf 846764694902824992) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 900812293645844612) (lf 3326251) (lf 891820489365291044) (lf 900812293645844612)) (node (lf 31339370061833) (lf 131952939196528) (lf 31339370061833) (lf 31339370061833)) (node (lf 11953940565910645915652) (lf 138552827412566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16711983273) (lf 1622135) (lf 16711983273) (lf 16711983273))) (node (node (lf 1237015) (lf 3408231) (lf 122059750096976) (lf 1237015)) (node (lf 1369155863667154990) (lf 1008913531800387648) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 6375989263) (lf 9372062967922403770396) (lf 6375989263) (lf 6375989263)) (node (lf 1974449) (lf 96766150443016) (lf 1974449) (lf 1974449))) (node (node (lf 33537319477269) (lf 14362894422) (lf 33537319477269) (lf 33537319477269)) (node (lf 2023575) (lf 1080990367493259366) (lf 2023575) (lf 2023575)) (node (lf 14967038103) (lf 135802974699528) (lf 14967038103) (lf 14967038103)) (node (lf 2040053) (lf 891794099609436174) (lf 2040053) (lf 2040053)))) (node (node (node (lf 872488965) (lf 3326217) (lf 891809493577760794) (lf 872488965)) (node (lf 1008911880453062808) (lf 900806796221415454) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228341807) (lf 16912842876) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 846775147242684452) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828892453707914) (lf 3359035) (lf 103365904662576) (lf 918828892453707914)) (node (lf 11342749833) (lf 1035935128356700206) (lf 11342749833) (lf 11342749833)) (node (lf 13490512069) (lf 774711505085333528) (lf 13490512069) (lf 13490512069)) (node (lf 1925347) (lf 1062963873282097232) (lf 1925347) (lf 1925347))) (node (node (lf 13745439023113) (lf 3252619) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080969475564863656) (lf 1026930679290298440) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1513262256791076936) (lf 900822191598796858) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056437) (lf 129751499767816) (lf 2056437) (lf 2056437))) (node (node (lf 846764701413228684) (lf 878287699444989976) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16711622837) (lf 11543969816) (lf 16711622837) (lf 16711622837)) (node (lf 16711950549) (lf 1112503466565697548) (lf 16711950549) (lf 16711950549)) (node (lf 16846250171) (lf 8707601871202370748430) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 122056126218266) (lf 13221601413)) (node (lf 99517413499043) (lf 810740301231980584) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862583857) (lf 125356405981236) (lf 70922862583857) (lf 70922862583857)) (node (lf 16443613413) (lf 882803945067020336) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3293509) (lf 891820490975903804) (lf 10134659219)) (node (lf 130304007577741) (lf 1026927929504596020) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 6862999529118679597084) (lf 14027399305) (lf 14027399305)) (node (lf 9298240007368016167116) (lf 7674476113383164837896) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (node (lf 103916265447573) (lf 1080980471888609364) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107603027) (lf 8855446067257749012544) (lf 6107603027) (lf 6107603027)) (node (lf 8121131093) (lf 8191048000041778364428) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606352326811) (lf 1008913529116033048) (lf 122606352326811) (lf 122606352326811)) (node (lf 138001394393243) (lf 98966515908636) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087635) (lf 12013649934) (lf 6376087635) (lf 6376087635)) (node (lf 2089087) (lf 999907978457628686) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355835527) (lf 3326241) (lf 13288865824) (lf 13355835527)) (node (lf 3154452519) (lf 1144006673658003496) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 131954281152576) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15503777959) (lf 16577429564) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980732527781374738436) (lf 3490133) (lf 122058944790596) (lf 83418980732527781374738436)) (node (lf 4228243471) (lf 1008913531397734458) (lf 4228243471) (lf 4228243471)) (node (lf 1794243) (lf 9150539909450900865052) (lf 1794243) (lf 1794243)) (node (lf 17114456239) (lf 84671522357256) (lf 17114456239) (lf 17114456239))) (node (node (lf 10404369013426366930962) (lf 11678081070) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 417815) (lf 1080987065200279648) (lf 417815) (lf 417815)) (node (lf 14295916741) (lf 9298276037806919712880) (lf 14295916741) (lf 14295916741)) (node (lf 16443547829) (lf 107761535320076) (lf 16443547829) (lf 16443547829))) (node (node (lf 8191210140627843104910) (lf 783712106397941788) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658900736126696767516) (lf 102265185058846) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105785658228184424664186958) (lf 1062930883906732052) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023743073) (lf 6936714443421567451156) (lf 70927023743073) (lf 70927023743073)))))) (node (node (node (node (node (lf 155653) (lf 70926889590849) (lf 8191093040436098662420) (lf 155653)) (node (lf 53328528793629) (lf 878304192388087836) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557187741) (lf 131951999451166) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862871) (lf 846775146571595802) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 22541666164743) (lf 3309861) (lf 8191291205416773091360) (lf 22541666164743)) (node (lf 11745419427) (lf 102266125246522) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 123158724870216) (lf 565315) (lf 565315)) (node (lf 15504023721) (lf 13154803780) (lf 15504023721) (lf 15504023721))) (node (node (lf 99516339626131) (lf 3162463) (lf 1062957272789778500) (lf 99516339626131)) (node (lf 11879702671) (lf 1080971125435793466) (lf 11879702671) (lf 11879702671)) (node (lf 8634058124478226382986) (lf 8855446047466539712540) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1144046262184165550) (lf 7674566185375712411656) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 8043618172539944263818) (lf 12483387450) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515687) (lf 1135030264486920288) (lf 1515687) (lf 1515687)) (node (lf 16443416725) (lf 806221308240166920) (lf 16443416725) (lf 16443416725)) (node (lf 974951) (lf 13288701964) (lf 974951) (lf 974951)))) (node (node (node (lf 1204359) (lf 3326211) (lf 8707800032884510294036) (lf 1204359)) (node (lf 123705863954585) (lf 1116999920441557020) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100905971869) (lf 11678351406) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010329633) (lf 1112503467907874848) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 1171595) (lf 3375413) (lf 999907979934023716) (lf 1171595)) (node (lf 97318121824421) (lf 139649520590974) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 136354475212896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1117024664420122824) (lf 129755660517427) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 10268893331) (lf 3244397) (lf 14899216478) (lf 10268893331)) (node (lf 106114751783081) (lf 1080969471201927232) (lf 106114751783081) (lf 106114751783081)) (node (lf 14966972615) (lf 8855301933377975222302) (lf 14966972615) (lf 14966972615)) (node (lf 16174948529) (lf 107761266884616) (lf 16174948529) (lf 16174948529))) (node (node (lf 103914654638235) (lf 15436177510) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639449) (lf 1135039060579942512) (lf 3825639449) (lf 3825639449)) (node (lf 15101255893) (lf 16577003528) (lf 15101255893) (lf 15101255893)) (node (lf 8389615707) (lf 6051252710184853962766) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 891820488694202394) (lf 2483134469)) (node (lf 11208532131) (lf 1035914785042776094) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 109962840309806) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520101) (lf 1112503468176310308) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1216014783430647814) (lf 3195197) (lf 936857585956028464) (lf 1216014783430647814)) (node (lf 6789194545579406164104) (lf 837768496066019380) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646791) (lf 8264852999531353325596) (lf 1646791) (lf 1646791)) (node (lf 68727060930661) (lf 14899634270) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10330428896601853558792) (lf 3473785) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 417811) (lf 1117002671837872200) (lf 417811) (lf 417811)) (node (lf 132505178579145) (lf 1080973873275338824) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023651) (lf 78074720927756) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165851) (lf 783709907374686232) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622825) (lf 109961363914776) (lf 16711622825) (lf 16711622825)) (node (lf 16711950537) (lf 98415686975500) (lf 16711950537) (lf 16711950537)) (node (lf 14020102025499227619436) (lf 96766553096206) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1006706695) (lf 3195163) (lf 90170691190816) (lf 1006706695)) (node (lf 99517413499013) (lf 954870334661230632) (lf 99517413499013) (lf 99517413499013)) (node (lf 96716463925156082222497824) (lf 105565599039546) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369543845) (lf 11811577904) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161240211) (lf 3260747) (lf 1062958376327938108) (lf 14161240211)) (node (lf 846773498580074636) (lf 1116999922052169780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 876635) (lf 8264979100320919928860) (lf 876635) (lf 876635)) (node (lf 9298240007367613317292) (lf 78074452492296) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12416458905) (lf 10201096216) (lf 12416458905) (lf 12416458905)) (node (lf 134702859460773) (lf 1008923977362178134) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698602707) (lf 9150666030031676768320) (lf 14698602707) (lf 14698602707)) (node (lf 7852564565) (lf 6936714439023520940044) (lf 7852564565) (lf 7852564565))) (node (node (lf 122608365609119) (lf 1080971123154092056) (lf 122608365609119) (lf 122608365609119)) (node (lf 1126004372998078618) (lf 117658213859356) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14967070875) (lf 806232304161914900) (lf 14967070875) (lf 14967070875)) (node (lf 17114816735) (lf 122055320911886) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 286727) (lf 70926621089889) (lf 103364025614356) (lf 286727)) (node (lf 53328528777241) (lf 954848892238331932) (lf 53328528777241) (lf 53328528777241)) (node (lf 139100906021045) (lf 11544100904) (lf 139100906021045) (lf 139100906021045)) (node (lf 122610245099679) (lf 10335182874) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9740205152082650513412) (lf 3457321) (lf 10738466848) (lf 9740205152082650513412)) (node (lf 15503515783) (lf 116561320181844) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 139651399532616) (lf 1630403) (lf 1630403)) (node (lf 16711999689) (lf 107764153057348) (lf 16711999689) (lf 16711999689))) (node (node (lf 117110136316053) (lf 3440993) (lf 114362497892432) (lf 117110136316053)) (node (lf 1450033) (lf 1144021520219095098) (lf 1450033) (lf 1450033)) (node (lf 15906480325) (lf 8855464061865049227292) (lf 15906480325) (lf 15906480325)) (node (lf 70926084186161) (lf 891802895299936264) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 18143888236565) (lf 12885450816) (lf 18143888236565) (lf 18143888236565)) (node (lf 1466535) (lf 1080989264223535204) (lf 1466535) (lf 1466535)) (node (lf 1540295950055694418) (lf 806232303356608520) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 2023655) (lf 114358605185036) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7231844337501482516506) (lf 1335435)) (node (lf 123708011454621) (lf 94568604327966) (lf 123708011454621) (lf 123708011454621)) (node (lf 9298023808194401697948) (lf 13423181896) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321377) (lf 999897534305124384) (lf 15101321377) (lf 15101321377))) (node (node (lf 17985282052) (lf 3506485) (lf 8191291207615796346916) (lf 17985282052)) (node (lf 11879653543) (lf 837765197531136046) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 131956831289446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117024664419893416) (lf 13289021568) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607917) (lf 1135014321366990912) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972559) (lf 9150593959243499175976) (lf 14966972559) (lf 14966972559)) (node (lf 974931) (lf 999907978054975496) (lf 974931) (lf 974931))) (node (node (lf 88521223348365) (lf 16644137080) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120705081) (lf 1135043458626453624) (lf 8120705081) (lf 8120705081)) (node (lf 15101255881) (lf 135798813884424) (lf 15101255881) (lf 15101255881)) (node (lf 17114833147) (lf 7674566188674247294990) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 13288816666) (lf 4630814725)) (node (lf 55528088969251) (lf 1134993976845107230) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325103) (lf 136351119769646) (lf 12819325103) (lf 12819325103)) (node (lf 13134604257418382426180) (lf 999889283538378788) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 927837190347636870) (lf 3375425) (lf 108863463358512) (lf 927837190347636870)) (node (lf 163834346553390) (lf 900827139937992756) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027399365) (lf 9371657643955939688476) (lf 14027399365) (lf 14027399365)) (node (lf 1639378441600868452) (lf 1048627) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10268893333) (lf 3219847) (lf 10268893333) (lf 10268893333)) (node (lf 1466515) (lf 963886877818667092) (lf 1466515) (lf 1466515)) (node (lf 1008921229322191048) (lf 1117009267364134996) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7231790286609372577804) (lf 1859795) (lf 1859795))) (node (node (lf 52228882915343) (lf 837753102903230488) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228358203) (lf 136349643374616) (lf 4228358203) (lf 4228358203)) (node (lf 1117015867253227720) (lf 806241099852414990) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 139104664527037) (lf 7674728318260832927758) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 9666265043505212620807) (lf 3408159) (lf 96767761055776) (lf 9666265043505212620807)) (node (lf 6641602578041397330052) (lf 1026927928699289640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691421857) (lf 125356808634426) (lf 106115691421857) (lf 106115691421857)) (node (lf 1612353544697692198) (lf 999897535378866224) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 46730922074131) (lf 3211601) (lf 129754989428796) (lf 46730922074131)) (node (lf 1062952877763625100) (lf 1144021519816441908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1794253) (lf 9371783744745506291740) (lf 1794253) (lf 1794253)) (node (lf 16175128751) (lf 5903624711100845686792) (lf 16175128751) (lf 16175128751))) (node (node (lf 32437673631771) (lf 10604339230) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759972) (lf 1117010364661170262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 9372062987713613070400) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 7231916387398939181068) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 1143997877564981272) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504349) (lf 136349911810076) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 135802974797844) (lf 1826911) (lf 1826911)) (node (lf 70927023841401) (lf 7231817312605183361044) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 548899) (lf 116061638510497148122693696) (lf 8191237155624174780436) (lf 548899)) (node (lf 10625756950164884652056) (lf 1008892087766876188) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557138605) (lf 105564391079976) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265145767599913156766) (lf 806234503990509600) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 110512261243017) (lf 3195179) (lf 8191147092427720228900) (lf 110512261243017)) (node (lf 31339370061861) (lf 125355869429860) (lf 31339370061861) (lf 31339370061861)) (node (lf 55531042054213) (lf 139652204838996) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175112393) (lf 135803646296144) (lf 16175112393) (lf 16175112393))) (node (node (lf 7822230218758660702340) (lf 3391845) (lf 1062971571138560094) (lf 7822230218758660702340)) (node (lf 62126769446953) (lf 954870336271843392) (lf 62126769446953) (lf 62126769446953)) (node (lf 1695823) (lf 9298239962830412316700) (lf 1695823) (lf 1695823)) (node (lf 16175177937) (lf 738665114269679624) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537051025429) (lf 14228217940) (lf 33537051025429) (lf 33537051025429)) (node (lf 2023615) (lf 1135032463510175844) (lf 2023615) (lf 2023615)) (node (lf 14430134471) (lf 882803942382665736) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515448) (lf 9396289548) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597603) (lf 3211529) (lf 6936714446720102334490) (lf 1597603)) (node (lf 8265006124671624773784) (lf 878300893987373086) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362592315) (lf 15302230116) (lf 4362592315) (lf 4362592315)) (node (lf 6913040483) (lf 98417029152800) (lf 6913040483) (lf 6913040483))) (node (node (lf 774704907278172292) (lf 3424567) (lf 129753378816036) (lf 774704907278172292)) (node (lf 11879653541) (lf 1008913530592428078) (lf 11879653541) (lf 11879653541)) (node (lf 44535120437257) (lf 138555109113976) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941739) (lf 16577593424) (lf 1941739) (lf 1941739))) (node (node (lf 14429642887) (lf 3424627) (lf 14429642887) (lf 14429642887)) (node (lf 1080961229026328744) (lf 963880284506996808) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62128917192783) (lf 9372080988917983051816) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 8191291192222633558024) (lf 811059) (lf 811059))) (node (node (lf 6936696433977169445004) (lf 17046790270) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953526453) (lf 1144052856904466556) (lf 12953526453) (lf 12953526453)) (node (lf 14430052505) (lf 108863664783372) (lf 14430052505) (lf 14430052505)) (node (lf 17114816747) (lf 7674584203072756809742) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 114359544709146) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 107213927809064) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325167) (lf 109963242962996) (lf 17114325167) (lf 17114325167)) (node (lf 15369789637) (lf 90168543830052) (lf 15369789637) (lf 15369789637))) (node (node (lf 1812111379) (lf 3178821) (lf 122057602613296) (lf 1812111379)) (node (lf 130304007577765) (lf 1008905281906409524) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1008900885000749084) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091565) (lf 129754385612908) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520954912905) (lf 3441021) (lf 88520954912905) (lf 88520954912905)) (node (lf 93091568025198314593337364) (lf 1026937276360065108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 8412553066105004310580) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2007157) (lf 891797398010150924) (lf 2007157) (lf 2007157))) (node (node (lf 88521357615255) (lf 954870333587488792) (lf 88521357615255) (lf 88521357615255)) (node (lf 8254873627) (lf 92369446043676) (lf 8254873627) (lf 8254873627)) (node (lf 1117015867253129368) (lf 108863664799758) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139105000063164) (lf 882783600880680974) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 13355786375) (lf 3211553) (lf 107762877497376) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 1080971124227833896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557105825) (lf 109964048269376) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007367) (lf 135802975125564) (lf 15504007367) (lf 15504007367))) (node (node (lf 46732801155093) (lf 3375445) (lf 108864805535812) (lf 46732801155093)) (node (lf 4228259887) (lf 954870335869190202) (lf 4228259887) (lf 4228259887)) (node (lf 1794255) (lf 9298023790048298139676) (lf 1794255) (lf 1794255)) (node (lf 17114685615) (lf 5903651732698609958920) (lf 17114685615) (lf 17114685615))) (node (node (lf 10404224882845128286226) (lf 1409163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 466995) (lf 1144031966183538774) (lf 466995) (lf 466995)) (node (lf 1531287650685304852) (lf 9372026976508780085344) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16980549845) (lf 891816089708101644) (lf 16980549845) (lf 16980549845))) (node (node (lf 7010483411371519295630) (lf 756690508633669660) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311925) (lf 11544018974) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 999897533499818004) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808625) (lf 7231844334202947633172) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 1062958373643583508) (lf 1204357)) (node (lf 88521357631641) (lf 1035913685531148316) (lf 88521357631641) (lf 88521357631641)) (node (lf 139101174472877) (lf 131952670539816) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 846775146974248992) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 7379454317793297612932) (lf 3178801) (lf 107763145932836) (lf 7379454317793297612932)) (node (lf 10920724719606218145828) (lf 131954482970736) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377182341) (lf 139652339056726) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712081609) (lf 2023622) (lf 16712081609) (lf 16712081609))) (node (node (lf 2080579607) (lf 3457383) (lf 129756331606096) (lf 2080579607)) (node (lf 1369155863667154984) (lf 1026926277485690944) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14027448519) (lf 9372080982320913285148) (lf 14027448519) (lf 14027448519)) (node (lf 16174948529) (lf 891816089439666184) (lf 16174948529) (lf 16174948529))) (node (node (lf 33537319477261) (lf 15033524320) (lf 33537319477261) (lf 33537319477261)) (node (lf 9076653869361316282518) (lf 1144040762276560998) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430036119) (lf 936847137911209992) (lf 14430036119) (lf 14430036119)) (node (lf 16712114361) (lf 81373390077966) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 96767358402586) (lf 1409359877)) (node (lf 1335331) (lf 954849991749959710) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 17047060606) (lf 4228341791) (lf 4228341791)) (node (lf 15772442787) (lf 882803944261713956) (lf 15772442787) (lf 15772442787))) (node (node (lf 7527046286980775231620) (lf 3391803) (lf 891820490170597424) (lf 7527046286980775231620)) (node (lf 101716705222793) (lf 1080959577409585198) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 9150666008041444212760) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056427) (lf 1112518864292118608) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768329) (lf 3375481) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466419) (lf 1035937878545055816) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099144) (lf 954865387127341114) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 2007267) (lf 9127854088) (lf 2007267) (lf 2007267))) (node (node (lf 846763051944411276) (lf 711652313336627224) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526441) (lf 95667712540696) (lf 12953526441) (lf 12953526441)) (node (lf 15101239449) (lf 12013633548) (lf 15101239449) (lf 15101239449)) (node (lf 16846119099) (lf 738668412804562958) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074183301) (lf 3408153) (lf 129752707727386) (lf 11074183301)) (node (lf 125906229436579) (lf 837761898996252712) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 126455917625396) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676933) (lf 1112496871911751728) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403094675) (lf 3342661) (lf 107764756545596) (lf 10403094675)) (node (lf 103915460010125) (lf 1035935128759353396) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646729) (lf 7084360458003596869660) (lf 1646729) (lf 1646729)) (node (lf 9298240007368016167084) (lf 76974940848136) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10268876937) (lf 3441023) (lf 10268876937) (lf 10268876937)) (node (lf 101716973625493) (lf 1117009265149542484) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 9150593972437638709312) (lf 5704933395) (lf 5704933395)) (node (lf 8121131061) (lf 6936696424625011425292) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521357582479) (lf 1026904287253135384) (lf 88521357582479) (lf 88521357582479)) (node (lf 138001528610971) (lf 102265050841116) (lf 138001528610971) (lf 138001528610971)) (node (lf 8255168603) (lf 999897533097164814) (lf 8255168603) (lf 8255168603)) (node (lf 70927023595583) (lf 1062958373240930318) (lf 70927023595583) (lf 70927023595583)))) (node (node (node (lf 13355901063) (lf 3178789) (lf 999907979665588256) (lf 13355901063)) (node (lf 6912548903) (lf 1144021519011135528) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118368) (lf 136352327729216) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 999902477677985843) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237074) (lf 3359063) (lf 129755526299716) (lf 83418980840616371656237074)) (node (lf 97318524477583) (lf 1026922978950807610) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925315) (lf 8265105201110486532124) (lf 1925315) (lf 1925315)) (node (lf 1144046262452797646) (lf 6051252706886319079432) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 10404369013426501148690) (lf 13087653934) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 974871) (lf 1080987068958376032) (lf 974871) (lf 974871)) (node (lf 14295916693) (lf 9372063014101892137072) (lf 14295916693) (lf 14295916693)) (node (lf 16443416757) (lf 8191237151226128269324) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140627843072142) (lf 878297595318222876) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658900734477227950108) (lf 109961766567966) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 105784551419033653416149022) (lf 1112518860265586708) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023743041) (lf 7231862348601457147924) (lf 70927023743041) (lf 70927023743041)))))) (node (node (node (node (node (lf 286725) (lf 70926889525345) (lf 7231916391796985692180) (lf 286725)) (node (lf 35736342749209) (lf 864776899690758172) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472891) (lf 136350046027806) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862863) (lf 882803943590625306) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 40134926082057) (lf 3326245) (lf 8707800039481580060704) (lf 40134926082057)) (node (lf 15503515811) (lf 105564660129856) (lf 15503515811) (lf 15503515811)) (node (lf 680003) (lf 131954818023496) (lf 680003) (lf 680003)) (node (lf 16712081639) (lf 16577495108) (lf 16712081639) (lf 16712081639))) (node (node (lf 99516339658901) (lf 3277151) (lf 13960265808) (lf 99516339658901)) (node (lf 11745419407) (lf 1116994971498381370) (lf 11745419407) (lf 11745419407)) (node (lf 14027432133) (lf 9150593952646429409308) (lf 14027432133) (lf 14027432133)) (node (lf 1144042963649282222) (lf 87970057289736) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 8043618171440365453450) (lf 12482797626) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515671) (lf 1144037459983581280) (lf 1515671) (lf 1515671)) (node (lf 134704470204565) (lf 806222407751811080) (lf 134704470204565) (lf 134704470204565)) (node (lf 974935) (lf 999907978323410956) (lf 974935) (lf 974935)))) (node (node (node (lf 1335431) (lf 3416479) (lf 122055723565076) (lf 1335431)) (node (lf 123708011454623) (lf 1134992877333479452) (lf 123708011454623) (lf 123708011454623)) (node (lf 139100905906333) (lf 12081004596) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010214945) (lf 10737836064) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 1269899) (lf 3391797) (lf 1062958374717325348) (lf 1269899)) (node (lf 92919941079177) (lf 139651064365182) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172895966150788) (lf 138553498501216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1117024664420122792) (lf 129755661099116) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 10671562903) (lf 3260781) (lf 15838740588) (lf 10671562903)) (node (lf 132504104607919) (lf 1080971125838446656) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695943) (lf 9298023791147809767454) (lf 1695943) (lf 1695943)) (node (lf 974965) (lf 8707745983091911983112) (lf 974965) (lf 974965))) (node (node (lf 86322065875085) (lf 15436636262) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639541) (lf 1144046256076603504) (lf 8120639541) (lf 8120639541)) (node (lf 14430150857) (lf 999897532694511624) (lf 14430150857) (lf 14430150857)) (node (lf 8389615675) (lf 6936696425724523053070) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 107762474844186) (lf 4630618117)) (node (lf 15235063971) (lf 1080950781316562974) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 123156980039726) (lf 12953575599) (lf 12953575599)) (node (lf 64328745918533) (lf 11006271524) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1216014783430770703) (lf 3277117) (lf 13288996912) (lf 1216014783430770703)) (node (lf 3959808035) (lf 864790093830291508) (lf 3959808035) (lf 3959808035)) (node (lf 13490512009) (lf 8412426952121298173980) (lf 13490512009) (lf 13490512009)) (node (lf 1639371844329750628) (lf 15839158380) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10330428900450345598984) (lf 3506553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 1135017070347386952) (lf 1482931) (lf 1482931)) (node (lf 132506252353741) (lf 1135017068803883080) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056419) (lf 8190993956846249820172) (lf 2056419) (lf 2056419))) (node (node (lf 18144022421519) (lf 878297595049787416) (lf 18144022421519) (lf 18144022421519)) (node (lf 16711622809) (lf 116558433779736) (lf 16711622809) (lf 16711622809)) (node (lf 15101141145) (lf 806225706689396750) (lf 15101141145) (lf 15101141145)) (node (lf 14020102025499227619388) (lf 891816089842319374) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1543577607) (lf 3244315) (lf 738678308409212960) (lf 1543577607)) (node (lf 125906229502117) (lf 1008898684836642856) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 109963645616186) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497435301) (lf 12013928496) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7748434236364146507923) (lf 3293515) (lf 108864268664892) (lf 7748434236364146507923)) (node (lf 1062952877965025444) (lf 1135006071473012788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1486246157188972610) (lf 8412553052910864777244) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 17114734827) (lf 8190993954647226564616) (lf 17114734827) (lf 17114734827))) (node (node (lf 12416393353) (lf 13087473688) (lf 12416393353) (lf 12416393353)) (node (lf 134702859460757) (lf 1026938375871692886) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430134419) (lf 9298239982621621616704) (lf 14430134419) (lf 14430134419)) (node (lf 7852564533) (lf 891802895568371724) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 1116976279800709144) (lf 87421577519247) (lf 87421577519247)) (node (lf 1548349) (lf 123155772080156) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 806234503185203220) (lf 14698569883) (lf 14698569883)) (node (lf 17114816703) (lf 129751902421006) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 548871) (lf 70926621089857) (lf 8191201126827155750932) (lf 548871)) (node (lf 53330676293661) (lf 954870333855924252) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399599773) (lf 95668786282536) (lf 103916399599773) (lf 103916399599773)) (node (lf 140202699612319) (lf 12013748250) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9740205152083657170950) (lf 3506473) (lf 7231916400593078714404) (lf 9740205152083657170950)) (node (lf 8486285992611741450374) (lf 117660831809622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 123159530176596) (lf 1728707) (lf 1728707)) (node (lf 16711999657) (lf 114362497499187) (lf 16711999657) (lf 16711999657))) (node (node (lf 6641530511650192507012) (lf 3490145) (lf 14899789918) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 900825487919087680) (lf 35737416622121) (lf 35737416622121)) (node (lf 13758931085) (lf 9150611967044938924060) (lf 13758931085) (lf 13758931085)) (node (lf 62129722499121) (lf 7674584199774221926408) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 18143888236557) (lf 13087801408) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466519) (lf 1080989267981631588) (lf 1466519) (lf 1466519)) (node (lf 12618104422856248672278) (lf 806234502379896840) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023639) (lf 8707800028486463782924) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597579) (lf 3383707) (lf 891800697484607514) (lf 1597579)) (node (lf 123708011454617) (lf 107213927727134) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401632412) (lf 14228488276) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123710025113761) (lf 1062937480237834272) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 17985404941) (lf 3522869) (lf 8707800041680603316260) (lf 17985404941)) (node (lf 11342766217) (lf 864786795295408174) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 136355548954736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117024664285675688) (lf 13959299123) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14429642899) (lf 3482023) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607913) (lf 1144019867797536832) (lf 132504104607913) (lf 132504104607913)) (node (lf 1695887) (lf 9298167911833444024360) (lf 1695887) (lf 1695887)) (node (lf 1007699) (lf 1062958372838277128) (lf 1007699) (lf 1007699))) (node (node (lf 103914654638229) (lf 16644595832) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825541145) (lf 1144050654123114616) (lf 3825541145) (lf 3825541145)) (node (lf 16711950551) (lf 806222408020246540) (lf 16711950551) (lf 16711950551)) (node (lf 16980599019) (lf 87970459942926) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 999907979262935066) (lf 9463472261)) (node (lf 55528894275619) (lf 1144001176099864606) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 139649654702126) (lf 12819325087) (lf 12819325087)) (node (lf 13134604257418382426148) (lf 999897534573559844) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 927837191354310794) (lf 3408193) (lf 114361021104176) (lf 927837191354310794)) (node (lf 163834346553378) (lf 954862086377865268) (lf 163834346553378) (lf 163834346553378)) (node (lf 114912455598217) (lf 774711505353768988) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1466496) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520954929289) (lf 3375485) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 963886881576763476) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118984) (lf 1144030865128407124) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1859763) (lf 891794099475218444) (lf 1859763) (lf 1859763))) (node (node (lf 86441664369572614550798358) (lf 864774700667502616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638710399003) (lf 138548666662936) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008923978503880856) (lf 846775145766289422) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 139105000128748) (lf 107761669537806) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 891816091050278944) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 1035920282600914984) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 131953878499386) (lf 106115691323553) (lf 106115691323553)) (node (lf 1612353544697692198) (lf 1062947930162167856) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 46732801122323) (lf 3244369) (lf 12617515068) (lf 46732801122323)) (node (lf 8707709976289488437388) (lf 864793392365174842) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925325) (lf 8265006121918684200988) (lf 1925325) (lf 1925325)) (node (lf 17114734799) (lf 891794099206782984) (lf 17114734799) (lf 17114734799))) (node (node (lf 50031738724379) (lf 13087522846) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002857885867424759956) (lf 1135024763170685014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 46734814781461) (lf 9372081002112122585152) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 891809492638236684) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 1144021517937393688) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570860085) (lf 138548935098396) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690034719) (lf 9932529684) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023841393) (lf 891797398547021844) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 9518817198302440767492) (lf 116061638501487749844697152) (lf 936857584076980244) (lf 9518817198302440767492)) (node (lf 10625756967207516225564) (lf 1008913529384468508) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138589) (lf 109962437656616) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194654) (lf 1112479278651703328) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 756688309476966532) (lf 3244331) (lf 891816091318714404) (lf 756688309476966532)) (node (lf 26940786647049) (lf 125357413204068) (lf 26940786647049) (lf 26940786647049)) (node (lf 11953868501719538221060) (lf 123159664394326) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16175112361) (lf 1622067) (lf 16175112361) (lf 16175112361))) (node (node (lf 7822230220957683957892) (lf 3457381) (lf 122059079286878) (lf 7822230220957683957892)) (node (lf 1369129474381430824) (lf 963875882702389312) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6376005711) (lf 9372026939125384740892) (lf 6376005711) (lf 6376005711)) (node (lf 16175177905) (lf 891809492369801224) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537051025421) (lf 14228676692) (lf 33537051025421) (lf 33537051025421)) (node (lf 1368215) (lf 1144039659006836836) (lf 1368215) (lf 1368215)) (node (lf 14430134423) (lf 108860778373128) (lf 14430134423) (lf 14430134423)) (node (lf 1693419988264583224) (lf 999876091680899084) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7674584209669826576410) (lf 7158066364012550996100)) (node (lf 1008911880453079196) (lf 837756401438113822) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362592303) (lf 16107536496) (lf 4362592303) (lf 4362592303)) (node (lf 7181475939) (lf 135800424497184) (lf 7181475939) (lf 7181475939))) (node (node (lf 918820095354028164) (lf 3506487) (lf 11006902308) (lf 918820095354028164)) (node (lf 101716168319113) (lf 1026927929101942830) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 139654620758136) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726115) (lf 999913478498795600) (lf 15906726115) (lf 15906726115))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564880044) (lf 1008916280780783688) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62128917192777) (lf 1026919682630516788) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 8707800026287440527368) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 720662262378037388) (lf 17047249022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416622761) (lf 85772107743256) (lf 12416622761) (lf 12416622761)) (node (lf 16711868569) (lf 135802974732300) (lf 16711868569) (lf 16711868569)) (node (lf 17114816731) (lf 90169483231246) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 10000375941) (lf 3227925) (lf 8191291202118238208026) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 783718703467708456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 116560312827956) (lf 17114325151) (lf 17114325151)) (node (lf 15369789605) (lf 98417297588260) (lf 15369789605) (lf 15369789605))) (node (node (lf 1812127763) (lf 3195205) (lf 129754184122416) (lf 1812127763)) (node (lf 103915728511117) (lf 1008913530995081268) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712329) (lf 1116987276057837596) (lf 1712329) (lf 1712329)) (node (lf 139104127590573) (lf 5460866824533992112136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 101715631349909) (lf 3539325) (lf 101715631349909) (lf 101715631349909)) (node (lf 93091568007182266614972436) (lf 1035944475614822484) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1728595) (lf 8855301948771138011194) (lf 1728595) (lf 1728595)) (node (lf 8389599349) (lf 7674539165976971395084) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521357615247) (lf 963853892469833752) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178124558541550665754) (lf 11544002588) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867118911640) (lf 108861181583374) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 1139548161054703804) (lf 936857583674327054) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134610055) (lf 3277089) (lf 8191237162221244547104) (lf 10134610055)) (node (lf 8412526040113757855876) (lf 1134999474403246120) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115288670369) (lf 123158187999296) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892551) (lf 12616958003) (lf 1892551) (lf 1892551))) (node (node (lf 46732801187861) (lf 3391829) (lf 114362363281476) (lf 46732801187861)) (node (lf 3288719375) (lf 963872584167505978) (lf 3288719375) (lf 3288719375)) (node (lf 1925327) (lf 8265096193911231774748) (lf 1925327) (lf 1925327)) (node (lf 17114652847) (lf 891797397741715464) (lf 17114652847) (lf 17114652847))) (node (node (lf 10404368998033204142098) (lf 1409091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 516147) (lf 1026943873429831776) (lf 516147) (lf 516147)) (node (lf 12544308434414017740820) (lf 9298276029010826690656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16980549813) (lf 103363488743436) (lf 16980549813) (lf 16980549813))) (node (node (lf 8191075032088930599054) (lf 94568470110236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723570810909) (lf 95668115193886) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 1062930883168067604) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808609) (lf 891800697081954324) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 108861584310292) (lf 1335429)) (node (lf 106113677910173) (lf 1080949681804935196) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 136350717116456) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843297) (lf 882803943993278496) (lf 1843297) (lf 1843297))) (node (node (lf 900812294652502150) (lf 3211569) (lf 8707745998485074772004) (lf 900812294652502150)) (node (lf 10920724715757726105608) (lf 136350985707640) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8412670172896167502018) (lf 125359358771296) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16712081577) (lf 122059079704670) (lf 16712081577) (lf 16712081577))) (node (node (lf 1677910023) (lf 3539303) (lf 13959692368) (lf 1677910023)) (node (lf 97318524526761) (lf 1026927930309902400) (lf 97318524526761) (lf 97318524526761)) (node (lf 14966989007) (lf 837764099294576670) (lf 14966989007) (lf 14966989007)) (node (lf 16175177937) (lf 103363220307976) (lf 16175177937) (lf 16175177937))) (node (node (lf 33537050976269) (lf 15033983072) (lf 33537050976269) (lf 33537050976269)) (node (lf 1515577) (lf 1117024658312331376) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 1112503466297262088) (lf 122609976631447) (lf 122609976631447)) (node (lf 2039993) (lf 8707529813608332689422) (lf 2039993) (lf 2039993)))) (node (node (node (lf 2483101701) (lf 3195149) (lf 891816090647625754) (lf 2483101701)) (node (lf 303139) (lf 963857191004717086) (lf 303139) (lf 303139)) (node (lf 8523341883) (lf 98967723868206) (lf 8523341883) (lf 8523341883)) (node (lf 8634112179769926238370) (lf 108863664980004) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3440955) (lf 107763951239216) (lf 1171471)) (node (lf 12416589993) (lf 1080971124630487086) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 9298239960631389061144) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 114361222824016) (lf 1941613) (lf 1941613))) (node (node (lf 18143619751945) (lf 3408249) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 1080973871060746312) (lf 434227) (lf 434227)) (node (lf 1513271053890756686) (lf 1080966176693944378) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2007251) (lf 8707863076682223829000) (lf 2007251) (lf 2007251))) (node (node (lf 846764701413179532) (lf 756688309610414104) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526425) (lf 98966247473176) (lf 12953526425) (lf 12953526425)) (node (lf 16711852233) (lf 16577036300) (lf 16711852233) (lf 16711852233)) (node (lf 9372081034554964132026) (lf 7231916388498450808846) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 10335813658) (lf 13221666949)) (node (lf 99517413531813) (lf 864783496760524840) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567473) (lf 131953475846196) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906676901) (lf 108863665078320) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3162443) (lf 936857586761334844) (lf 14161191059)) (node (lf 130304812884133) (lf 1080962875944468532) (lf 130304812884133) (lf 130304812884133)) (node (lf 745551) (lf 8855247889082935050268) (lf 745551) (lf 745551)) (node (lf 8855504637150434525356) (lf 5460875831733246869512) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416393365) (lf 3211649) (lf 12416393365) (lf 12416393365)) (node (lf 134702591025317) (lf 1135023667417153620) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107586579) (lf 9298167925027583557696) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 891800696545083404) (lf 8389566565) (lf 8389566565))) (node (node (lf 122606352326807) (lf 1026927927625547800) (lf 122606352326807) (lf 122606352326807)) (node (lf 855787295844221082) (lf 105563585773596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6376087579) (lf 1062947927880466446) (lf 6376087579) (lf 6376087579)) (node (lf 14093889002893577470014) (lf 108861181657102) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 13356032135) (lf 3195173) (lf 1062958374448889888) (lf 13356032135)) (node (lf 6912598055) (lf 107214062059566) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305052832) (lf 138551351017536) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16175128805) (lf 1062952878165819452) (lf 16175128805) (lf 16175128805))) (node (node (lf 83418980840616371454885892) (lf 3408215) (lf 13154385988) (lf 83418980840616371454885892)) (node (lf 11879702695) (lf 1026927929907249210) (lf 11879702695) (lf 11879702695)) (node (lf 1925339) (lf 9150548916650155622428) (lf 1925339) (lf 1925339)) (node (lf 1144046262452797614) (lf 6493974564656153624584) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 120407194837147) (lf 12080734260) (lf 120407194837147) (lf 120407194837147)) (node (lf 93696104730989123072213014) (lf 1117015862219309152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 117112149942421) (lf 9372081028500401651824) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040562678857908) (lf 8707745985290935238668) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8191210140077751713934) (lf 810733704162213916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658900736126696718364) (lf 117658348077086) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 105785658228184424664121374) (lf 806232304564568090) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023611969) (lf 891802896105242644) (lf 70927023611969) (lf 70927023611969)))))) (node (node (node (node (node (lf 548869) (lf 70926889525313) (lf 96766955749396) (lf 548869)) (node (lf 53328528793625) (lf 900805696709787676) (lf 53328528793625) (lf 53328528793625)) (node (lf 103916399665325) (lf 138549069316126) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862815) (lf 108863664898074) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 9740061028098481635332) (lf 3375401) (lf 122056528871456) (lf 9740061028098481635332)) (node (lf 11745419399) (lf 109964250415176) (lf 11745419399) (lf 11745419399)) (node (lf 811075) (lf 136352864600136) (lf 811075) (lf 811075)) (node (lf 16175128777) (lf 999906881429028932) (lf 16175128777) (lf 16175128777))) (node (node (lf 117108525703317) (lf 3318163) (lf 999913479773864016) (lf 117108525703317)) (node (lf 12819226767) (lf 1135009370007896122) (lf 12819226767) (lf 12819226767)) (node (lf 15906513101) (lf 9298167905236374257692) (lf 15906513101) (lf 15906513101)) (node (lf 1974385) (lf 8191075019440519381000) (lf 1974385) (lf 1974385))) (node (node (lf 8043618172539877081226) (lf 13087752250) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023609) (lf 1144037463741677664) (lf 2023609) (lf 2023609)) (node (lf 1098995421161226388) (lf 806225706286743560) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2040055) (lf 1062958373106712588) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1597575) (lf 3449251) (lf 129752305074196) (lf 1597575)) (node (lf 106113677893785) (lf 1144000076588236828) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 12483657786) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1585337444088922144) (lf 12013797408) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 1155085) (lf 3424565) (lf 108862658052132) (lf 1155085)) (node (lf 11342766245) (lf 810743599766863918) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093634) (lf 139653010145376) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080990369708572840) (lf 129755660607596) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10268893319) (lf 3309933) (lf 10268893319) (lf 10268893319)) (node (lf 106114751766697) (lf 1116998270033264704) (lf 106114751766697) (lf 106114751766697)) (node (lf 13893165199) (lf 900814494748966952) (lf 13893165199) (lf 13893165199)) (node (lf 958547) (lf 936857583271673864) (lf 958547) (lf 958547))) (node (node (lf 103914386186389) (lf 16107266160) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543145) (lf 1144046259834699888) (lf 4362543145) (lf 4362543145)) (node (lf 16711868629) (lf 1062947927477813256) (lf 16711868629) (lf 16711868629)) (node (lf 8523833403) (lf 7231844330904412749838) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 8191237158922709663770) (lf 2483200005)) (node (lf 1017911383462019235) (lf 1080971123556745246) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 125356003328046) (lf 12953575583) (lf 12953575583)) (node (lf 64328745918501) (lf 12013830180) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 9961593105864873598982) (lf 3309885) (lf 999907980739330096) (lf 9961593105864873598982)) (node (lf 163831125229602) (lf 878307492533633076) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512009) (lf 9150296715071022415900) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441600868458) (lf 15838666860) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10330428900450345582600) (lf 3539321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1532083) (lf 1144024265844047944) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 1144024268058640456) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 8707502790911056789516) (lf 2056403) (lf 2056403))) (node (node (lf 34636831121423) (lf 810731505138958360) (lf 34636831121423) (lf 34636831121423)) (node (lf 9150449853405299277976) (lf 123155503644696) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711950489) (lf 806232303759261710) (lf 16711950489) (lf 16711950489)) (node (lf 14020088513050675347516) (lf 103363622961166) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543626759) (lf 3277083) (lf 891809493980413984) (lf 1543626759)) (node (lf 125905692565637) (lf 1008913530189774888) (lf 125905692565637) (lf 125905692565637)) (node (lf 96718788228421268288241696) (lf 117660227125306) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705543946405) (lf 11812134960) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1220629) (lf 3342667) (lf 114361826410556) (lf 1220629)) (node (lf 1062946280693858444) (lf 1135014320561684532) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695949) (lf 9150422815860589019164) (lf 1695949) (lf 1695949)) (node (lf 16175161519) (lf 639585922467348488) (lf 16175161519) (lf 16175161519))) (node (node (lf 6789122479188201341064) (lf 10470121500) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 134702322458773) (lf 1080981567642140758) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569875) (lf 9372026958916594040896) (lf 14698569875) (lf 14698569875)) (node (lf 7852433461) (lf 90169349013516) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076311) (lf 1116999920173121560) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738222026805) (lf 125354795368476) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846119067) (lf 882803943187972116) (lf 16846119067) (lf 16846119067)) (node (lf 17114587327) (lf 9530507278) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 286739) (lf 70926620958785) (lf 891820488291549204) (lf 286739)) (node (lf 53330676293657) (lf 963856091493089308) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021037) (lf 98967321215016) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579551) (lf 16577151002) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9740205152083657170948) (lf 3522857) (lf 891809494248849444) (lf 9740205152083657170948)) (node (lf 1384489) (lf 123156846174304) (lf 1384489) (lf 1384489)) (node (lf 1859779) (lf 131955623329876) (lf 1859779) (lf 1859779)) (node (lf 15503794345) (lf 114362498310224) (lf 15503794345) (lf 15503794345))) (node (node (lf 7822122132367603810436) (lf 3514795) (lf 15839314028) (lf 7822122132367603810436)) (node (lf 62125695688745) (lf 900827140743299136) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906480269) (lf 9371972895929856196636) (lf 15906480269) (lf 15906480269)) (node (lf 70926083956785) (lf 90169080578056) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 33537319477275) (lf 13422911560) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564839) (lf 1117018061242564708) (lf 1564839) (lf 1564839)) (node (lf 1540295949585891350) (lf 806241099449761800) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2039929) (lf 122055186694156) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335443) (lf 3457287) (lf 7674566195271317061658) (lf 1335443)) (node (lf 864779649745649816) (lf 783713205909569566) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298010295745849426076) (lf 14362706006) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15101206689) (lf 1062947929088426016) (lf 15101206689) (lf 15101206689))) (node (node (lf 147336437276676) (lf 3359031) (lf 936838891037130788) (lf 147336437276676)) (node (lf 101716705222821) (lf 900827139535339566) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489704943750) (lf 138554572243056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 13960110160) (lf 1925227) (lf 1925227))) (node (node (lf 10671546503) (lf 3359091) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912544936) (lf 1144021520621748288) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1712209) (lf 9371954888128416448552) (lf 1712209) (lf 1712209)) (node (lf 1007667) (lf 108860779003912) (lf 1007667) (lf 1007667))) (node (node (lf 103914654638221) (lf 16912572540) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120639529) (lf 1144050657881211000) (lf 8120639529) (lf 8120639529)) (node (lf 15101255833) (lf 806232303625043980) (lf 15101255833) (lf 15101255833)) (node (lf 16980599003) (lf 720654014295048206) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 1062958374046236698) (lf 10000343173)) (node (lf 55528894308389) (lf 1144021518340046878) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 102266661453876) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382180388) (lf 1112511164757819428) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7600842271574514024582) (lf 3440961) (lf 8191291214212866113584) (lf 7600842271574514024582)) (node (lf 103915728511141) (lf 954870335466537012) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646789) (lf 8855193845887406506012) (lf 1646789) (lf 1646789)) (node (lf 139104396091621) (lf 2023552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805780631) (lf 3391869) (lf 10805780631) (lf 10805780631)) (node (lf 33538661720085) (lf 1008922877850550356) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898670284) (lf 1135039059036438640) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1728691) (lf 81373255860236) (lf 1728691) (lf 1728691))) (node (node (lf 86441664369572614550765582) (lf 900827138058944536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094124059) (lf 139648178307096) (lf 4094124059) (lf 4094124059)) (node (lf 1117015867253227672) (lf 882803942785318926) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1139548161054703804) (lf 8191237152325639897102) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 103364830920736) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 1035935127954047016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171377) (lf 136351925076026) (lf 106115557171377) (lf 106115557171377)) (node (lf 196820501061670) (lf 882808893070671932) (lf 196820501061670) (lf 196820501061670))) (node (node (lf 29139004497941) (lf 3293521) (lf 13289160772) (lf 29139004497941)) (node (lf 1433647) (lf 878307492936286266) (lf 1433647) (lf 1433647)) (node (lf 1679499) (lf 8855301932278463594524) (lf 1679499) (lf 1679499)) (node (lf 17114734767) (lf 7674512142180183867400) (lf 17114734767) (lf 17114734767))) (node (node (lf 50031738740763) (lf 11275427880) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002839869819446395028) (lf 1135024766928781398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 9150666047623862812768) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114357) (lf 7674638245168773726220) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 711654512359882780) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860061) (lf 139648446742556) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701911) (lf 12013699092) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841377) (lf 7674539170375017906196) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 13288767508) (lf 1106053)) (node (lf 10625756967207516225560) (lf 1026906486276390940) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139101174472885) (lf 117659019165736) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161129118) (lf 792721498770374688) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 900803497552822404) (lf 3309867) (lf 103365099356196) (lf 900803497552822404)) (node (lf 31338833158153) (lf 126456924831846) (lf 31338833158153) (lf 31338833158153)) (node (lf 11953940559313576148996) (lf 136353804124246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711983305) (lf 1622195) (lf 16711983305) (lf 16711983305))) (node (node (lf 7822230220957885309060) (lf 3359079) (lf 129755660681324) (lf 7822230220957885309060)) (node (lf 1369155862660497448) (lf 1008911878976176192) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 5436465167) (lf 9298275991627431346204) (lf 5436465167) (lf 5436465167)) (node (lf 1974481) (lf 7674638242969750470664) (lf 1974481) (lf 1974481))) (node (node (lf 18143888187405) (lf 14362435670) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023591) (lf 1144039662764933220) (lf 2023591) (lf 2023591)) (node (lf 14967038151) (lf 108863664750600) (lf 14967038151) (lf 14967038151)) (node (lf 1693423836756623416) (lf 7231790287708884205582) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1089541) (lf 3293449) (lf 90170288537626) (lf 1089541)) (node (lf 1008911880453079192) (lf 864777999202385950) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592287) (lf 16644407416) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 846766893926080548) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828891447050372) (lf 3522871) (lf 891816092124020784) (lf 918828891447050372)) (node (lf 12416524453) (lf 1035923581135798318) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 139654889193596) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 1112511167710609488) (lf 16846266603) (lf 16846266603))) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (node (lf 1080969475564880040) (lf 1026930675532202056) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12396716473473078771784) (lf 1080962878159061044) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 2023669) (lf 122054918258696) (lf 2023669) (lf 2023669))) (node (node (lf 846764701413228692) (lf 702645114081869848) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12416622745) (lf 92369177608216) (lf 12416622745) (lf 12416622745)) (node (lf 15101239497) (lf 936847138179645452) (lf 15101239497) (lf 15101239497)) (node (lf 17114816699) (lf 8191093037137563779086) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074117765) (lf 3277077) (lf 8707800036183045177370) (lf 11074117765)) (node (lf 10773348927599102173188) (lf 878297596123529256) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1581121) (lf 123157382692916) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 90168544387108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5570256915) (lf 3227973) (lf 11812208688) (lf 5570256915)) (node (lf 130304812916909) (lf 1026919680415924276) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399305) (lf 1135001674567352348) (lf 14027399305) (lf 14027399305)) (node (lf 139104127393965) (lf 891789701160206344) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10805780629) (lf 3359103) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447589) (lf 1080980468130512980) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839167571) (lf 8265042170506912530496) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 84671790792716) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014166282395) (lf 1008889888743620632) (lf 105014166282395) (lf 105014166282395)) (node (lf 105016045559963) (lf 95667980976156) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 9529876494) (lf 1794139) (lf 1794139)) (node (lf 139104597409980) (lf 13288718350) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 11208351879) (lf 3293473) (lf 936857584882286624) (lf 11208351879)) (node (lf 1368103) (lf 1135014319756378152) (lf 1368103) (lf 1368103)) (node (lf 7121298999747529801888) (lf 125357211287616) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892519) (lf 12617932860) (lf 1892519) (lf 1892519))) (node (node (lf 83417800140907063963435012) (lf 3473749) (lf 936856483223175236) (lf 83417800140907063963435012)) (node (lf 3154436111) (lf 1008908580441292858) (lf 3154436111) (lf 3154436111)) (node (lf 1695883) (lf 8412670146501176623132) (lf 1695883) (lf 1695883)) (node (lf 15503843503) (lf 7674539163777948139528) (lf 15503843503) (lf 15503843503))) (node (node (lf 10404369013426501156891) (lf 1597612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 417831) (lf 1035951072684589152) (lf 417831) (lf 417831)) (node (lf 1531287650685190164) (lf 9372063005305799114848) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16443547861) (lf 891820487754678284) (lf 16443547861) (lf 16443547861))) (node (node (lf 8191210140627843104918) (lf 107213927710748) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11658630518499585720348) (lf 98966650126366) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 69825364353055) (lf 1062947928283119636) (lf 69825364353055) (lf 69825364353055)) (node (lf 70927023808577) (lf 87970862596116) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 114359142055956) (lf 1597573)) (node (lf 123705863954589) (lf 1080971123422527516) (lf 123705863954589) (lf 123705863954589)) (node (lf 103915996946589) (lf 138549740404776) (lf 103915996946589) (lf 103915996946589)) (node (lf 70925010329681) (lf 108863664947232) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 900812294652502148) (lf 3309873) (lf 936857585150722084) (lf 900812294652502148)) (node (lf 10920724719606218145800) (lf 136352529481848) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7822338331541218279556) (lf 126458870415456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16174882985) (lf 122059079213150) (lf 16174882985) (lf 16174882985))) (node (node (lf 5838675991) (lf 3178861) (lf 8707863116264642429008) (lf 5838675991)) (node (lf 106114751783085) (lf 1035933476740448320) (lf 106114751783085) (lf 106114751783085)) (node (lf 1712335) (lf 954857689606422558) (lf 1712335) (lf 1712335)) (node (lf 16175177905) (lf 891820487486242824) (lf 16175177905) (lf 16175177905))) (node (node (lf 88521223397525) (lf 15301959780) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543157) (lf 1117024662070427760) (lf 4362543157) (lf 4362543157)) (node (lf 122609976533143) (lf 9127223304) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 891797398144368654) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630585349) (lf 3244301) (lf 103364428267546) (lf 4630585349)) (node (lf 319523) (lf 1008913529518686238) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 102266258800686) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 135802974928932) (lf 1876069) (lf 1876069))) (node (node (lf 1215997190170861574) (lf 3522875) (lf 8191237171017337569328) (lf 1215997190170861574)) (node (lf 11879653513) (lf 1116988374428614702) (lf 11879653513) (lf 11879653513)) (node (lf 14027399367) (lf 7084261378811794538524) (lf 14027399367) (lf 14027399367)) (node (lf 62129722712165) (lf 135803645722704) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 31337759285257) (lf 3424633) (lf 31337759285257) (lf 31337759285257)) (node (lf 483379) (lf 1080973874818842696) (lf 483379) (lf 483379)) (node (lf 1513271053890756680) (lf 900825490133680192) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 2007219) (lf 7231763265011608305676) (lf 2007219) (lf 2007219))) (node (node (lf 1302559) (lf 94568201674776) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 102264782405656) (lf 16711688377) (lf 16711688377)) (node (lf 14295834777) (lf 999897532962947084) (lf 14295834777) (lf 14295834777)) (node (lf 2072701) (lf 891809492772454414) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 891802896910549024) (lf 13221798021)) (node (lf 125905692598437) (lf 900827139132686376) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862567457) (lf 138550545711156) (lf 70922862567457) (lf 70922862567457)) (node (lf 16443547845) (lf 135802975027248) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403111059) (lf 3195211) (lf 13289095228) (lf 10403111059)) (node (lf 130303739076749) (lf 1080971125033140276) (lf 130303739076749) (lf 130303739076749)) (node (lf 876623) (lf 9297969746852769595420) (lf 876623) (lf 876623)) (node (lf 9298240007368015970476) (lf 5903597689503081414664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 101715631349897) (lf 3309953) (lf 101715631349897) (lf 101715631349897)) (node (lf 134702591025301) (lf 1144030862913814612) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430150867) (lf 9371954901322555981888) (lf 14430150867) (lf 14430150867)) (node (lf 8389566549) (lf 7674566187574735667212) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014166282383) (lf 1035911486507892760) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004373065261234) (lf 109961632350236) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967070931) (lf 98415821193230) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634616894) (lf 114358739402766) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 7305658333200028598407) (lf 3227941) (lf 108862389616672) (lf 7305658333200028598407)) (node (lf 11745435815) (lf 98967590363188) (lf 11745435815) (lf 11745435815)) (node (lf 869299194036617376) (lf 139650862661696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16711999717) (lf 108864805953604) (lf 16711999717) (lf 16711999717))) (node (node (lf 83418980840616371656237060) (lf 3424599) (lf 8707863109667572662340) (lf 83418980840616371656237060)) (node (lf 105015240155279) (lf 1035930178205564986) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 9371909845535072895004) (lf 1794187) (lf 1794187)) (node (lf 1080992568866095278) (lf 6936696422425988169736) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 6862900449933387776138) (lf 12080144436) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515699) (lf 1117015865977405536) (lf 1515699) (lf 1515699)) (node (lf 16443416773) (lf 9372081032898448162936) (lf 16443416773) (lf 16443416773)) (node (lf 991351) (lf 882782501369053196) (lf 991351) (lf 991351))) (node (node (lf 1318945) (lf 878300893853155356) (lf 1318945) (lf 1318945)) (node (lf 106115557187765) (lf 123155906297886) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025195735) (lf 806234503587856410) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889590897) (lf 7674584206371291693076) (lf 70926889590897) (lf 70926889590897)))))))
set_option maxRecDepth 524288 in
private def p34718 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11548df51ef8eea1f428f6c77523d71eac3e851c1814a02848e051e9814a02847b08ff7032240c28f3c44908fd479622183dca3c71dec20b87d0a37f02940518131237d47861d9877b068a00ac00c841706d61f5c36786d304dd246e496891aa3bb47740a0492f905a24bc39a51dfa34e21628eed1db10b5233646691db92a222928eac3850702029405181f30c5607f28e8c7b70fd1472e41688af06f9470e4ac8916a36700ac01087e90dde1ba42cc91c29dab05041be915b10b125e64bc896e975311243d5918b0fd125e64bc8ba913563b548d951c790221fe459651b393121fec4d94ed59daa171c4d987f913353b568d980a5014225844d987f90fda266c4d785b90b86263c0428ed504563ba620e81b89dab264c4b080290032259c0878ed501e218ac1128edd12d52ea64bc87070a0213bc5d484491dd2472c8e389ab13361e743cc8697100a11e44d7841b0f561b743e651c7a39647447748ba912f226ac22487070a0213fc016802b00521e743cc868b0d2e16f42d8863d0ad2266c40291db08f647543c484ff09ee029405191c70c2607cc1c687e30ea1476e28084ef08e6476c18f86dd0fae26ba8edc50109ee1bfa8ebc7490735472e8e88ee91752472c4bc899b100a475c3d589aea3af46cc22487890fd2475c27b8021005a465c4b0898f010a3c9a8ecc41b12e5475e29a898ea3ab0ccc20d89aea367008400c91b2a3a32ea477484490f1225e44d585b523161fa43d5899b100a26ba8c5c4ff09ee0294051802d0056008400c8613231608840f94ee9a3a23ba2778c77906dd3ba6010801923662ea44d58ee9089200a400c879d0b72170c23d8ef1021e25848db89931daa259a778c0a5014200a400c8415022606d2774c62b044a08ac4d58029003216e42e1810f12c2263c4c9896b12ce02140788edc9197232c2314edd814a028c76e8ef103963ba28e9c78908a61fa43a482fd073547462e389aaa377136c8dac16101352ea64bc91d1237625e438391b517521e6419c8989100e474a8e3c4530f121fa43a491c6a3a7473c4d74ba992f21c1c593880717521bd43528771239e0ce28ddc9790e0e0cdc8e891b5935613dc01680210b8e16b48dd85c3131212a44c78313236a3c528e8c9891022266a8e7c7ab0f9a0b5c3e851cd964e20445be51cb92f21c1c27b84ef239313542a651c7814a028c014802108a607e417e91c5826a0e6a76ac0f11da9470e146839aa3833fc47a78eeb831a3fda76ac0a501423ba4775818d1da946be26a87230a9925e68d78978a37f183c0fe512d868e44b28dec3470f121edc3a84a939526093c53f49a3868a0daa1b7c34506dd25e64d18979134d46ee01080191e3d46e63d587cca36b02144b051a982b6026a896c7b7225925e68d489789e3f136c04c4979a36a3c7c27b8021003202544bc89ab0d3612ac0518ee105ea3c5278fc4f709de00b4010801913561a4434d85c1094212ac78f51b589ee13bc051802d004200644d5896f12f21a44342869b0942267c255898f010a25842e0899309263f2417a90ba934746bc4d387110dd61bbc4d1896f236a26ac4b0869b236f02144c751b5936613fc27b84ef005a008400c91b5095626ac34885b50b82171c2508611131e267c4cb8993133617bc24990f0a36b1a6c4d549a3934626aa8d9c4db0135268e348869b236625bc4cf89a30f0609ec8938917105a221c8da83ad12c146d6050829d04920b9c4b951b3804213dc25584ef003200b425085c11e3f02644c7899f1326124c78f51b1922e256442c51af8e32269a8d6c7fd164146ae35886c6a3531a144d551a792b223ea8d2c101021600d427784a4a347090c14648579256215a1b4c34506d11f5e3eb87390fa546861a387b107c112061a383dc88fb12041c0847c9ae7357c6b9880d1aed35e66b18d790fe235ea8cfc0db0301467622487e8a33706ac8ccc0a100aa02d28cbc5970951465605082df0a1e015c05b49239246235e49c88d6a3270e3c23c512b80b244aa255c48b0955464605080590a1a02da8c7cbad16fa1ff4593518d85a202da8c5c1250246184c27f8034a313028c0655187808602ac18b9185907a252c44e5183814603240658099012e04c422883c1050146064a48890903b02ac41f881d11ae125a8bfc3b308f545f62418649092d45ee24186490096125a410c821112d45e63598502a2ef1c842a751758096120c24b825522e72364441c907110545c62ef87509127252c449516fa28621ea8b6c0c3227744ec449516b8a4215328b4c5e30a0544de02191370155459e28f87170a994596012801d22c70afc04c516187860b0a8afc3bd08fd457635886c491470df4451915b92b222ba8acc2ef0e0e0cca8abc2b10131455609e8212a2a722444a4883aa2a30ae404c514f8a0e1c4c8a6c51f0a99452e22a87ab225d4526061914789be0b228a2c83b228725244235141829a0e6a89fc94910c144f6431913b9296212289cc927120e210a89bc253226b20fc43fc93910fd154e29080ca8aa315442738552a2671d7c3e2490d921e2432898c5570b1944be3c486070fd10a063c58281073544b622783e2922314b40674411882206f2327c7850aae1d8c249858f0c9e23ec4ac8910a257143425041298b4204a42ea5129857a0aac1cd4465873e0f9c23251278c6619aa3c8c77f0f21) (ReplayFast.packedGroup 6 0x1fdc4f58a27041247a2335c979041629d433580a50142209c315893f0e6226f452e8449138e483c23d81b9076627cc8db8a58938f26f40148019083a105c4dbc9f314b204348db473192f2082c53a866b104e18ac30385eb0c0624fc39887d3139a26fc4db920e937f029405081b5244628124dbc9b7158a108454249b7805200641a6810d084a2a12398c7ab005200644db92210e6126de3d58449014a02844df920f08f606e43e883b3136e1dcc4e391c101ea27424dfc41b137d1cc6398877323c61f4420e841b021a25f48db89f48e63112457283af005200644ed841d082e043c4e189cb067a1d6c8db86f50e62286a4edc4490f561dfc05280a1241e11ec0dc87d107661d4c3ca893b105a23ec4e191b7141644c450749cb814202940da84171402270e5668edd13f924fe40689a6904f1eac3c4919d0fd210c4227845508a61f4c49f8827139a20344f0493f94ba2034538482782360ec441387710f9a1b54542880d153122be50284231589209e3bf88af101a2bb45568827163522be3bf8b0115762e2c413c33f04f21d5c90f47d3946e2034522466b8f561e240158029003222bc0ff862b233a1fa4218844f08aa114c3748a890fa62a0c33587750ee228a451b8a35147628c40898a4104e20f9c079824f14563fe4212822e8fa71dfc4de89cd138627444ef83af04f20c343ac8795127624fc4168827122e233c893846313b60f9436787d68cd72a240ff877f005200641d8811b15061dd43b881130fa629545308a6d14d22964079827d0c6605048d8866a8fa700ac3ba80190ee209c43a983b1154e272c3e9822f084a25ca4e5c33d0ee21dd43a980a501421b4c3e58a93037627e40779000915f1eac052802100322ec44e588af0ea61d5c3ac875b0fa21f343678b1b14d229044ed8b5115ae08142db84230816026c59b8a1715f602140b58ef293f30ebc3bf89f904f2487a457c78f115e26ee1c887ab0f1213dc01087e70dd218c42a3871309561f3439e87730b421742457c9cb17621eac3c4877f15ca1fa437486ef0bd6180c4dd83b1244222bc55b833d067e2a9c5768aab146a1dd418682050f9a1c5470b48af814a028452e8a5b14aa28a4536833f0866081413e837d115e22cc416882710b221b40a081cd01ce05ac0da896693972ec438387ab0f7e272c5288789233a180c377844915ca17ac37489bb24420ec455b833b067a2c1c1d98aa6956f1dfc3988ab715fe09e421c921e8e631dfc13d8795127620b445788fb122e0df433587310b1a2bd421d8a3c954f1dfc5538ac304f210e419f921e93ab256449d49cb8ea61d5c3ad87d10f9a105c3678ad693771dfc4de89bb1386272c4ea83af04f210e419f812106fa22bc45a882d105224ec48087950e4e163253aca752389481e1d7877f240d47164bc89af10062622445c92d111529d653a89729dbb03c48e04bb1814a028c30381f4960f1e2401480210fd246cc90a860723892b9605283e3868e1edc1f14a7592c229d4209841908020f94105897907623b74583833f15ca1d6c91280ef06a62294412893d134e2ec44b75225944a1ffc50e4ae595ca1ffc56e4edd803200a42098419021a100422486ef065625bc76e847f23aa280451889fd244708048f44a0187621dfc19e875b236e27e450089ef04f210e408d921f86fa22bc416893b0f2946de07791c09dbb0064014810d08921e2401084710c5608943f480950e9248541cd896712fa25ac09a80ef1dba16ac8db4a7592f2112490f83b308f20cac53a5221823e046c51e521f94ea1b46050832b0da20ba25d8c3af0efe1ffc5728a7f8eb61e5253ac9af0ffe269a368c0a10056006419586d104e20b8a105c99b12f2202c40087f50416294453f920917622a8c20d8fe894a329d45288a71083647fe36987d694ff25e440089af041625e440580a5014200ac00c87ab14fe2a6420d90330fae483c3e881bb16021b543ba8a1d04e22e2c56e83eb049e425a53fc7ab12f21e3c53f85cf15131dcc541c7110f9929fe10587ab12f246fc5418a7f0ee647643e84a8388921e241a283b3236529fe01480190226484405291ff080a106c54489f5150628ac53f921d81ea48060b58ff0841725e440787f510161e3c014801923ee2a145908a5d165a1b4c1d787ab0fa61f3421292010ee604342e7820b237e08ca90dcb2d101e2e1290cc8cf242f250449f4b8197622e143f58b80976320043fa8bb0a42b00ac01086e90dde0a325d0d21516f220045d052158ffe202c5c04b07960e1ffc580521394261fd451352118e221f5a907c02900321eac3e887730eea044a906c6dd0ee21f42905cb790fe62e12904c80b0fea2e941958aa2a3ff107421291fe86e30d141b851e58fea1fdc58b5033814a0d1c8f24f63814a02847fc903303223d8a903c29f0f2a4816445892d12853fa60508ba51fd22a8a901c34507660db27f4c6d305d1082e1f280a501462b145428b2d139a281419e875b081e03bc1058aed06a63fa4452816b104a28dc42d845503e604640a05201882e10848ffca85101e2a3a532ca65100229d28fecad310022b928fdc79506a247e68ed893ca3ef47dc5c08803162d47de400880f16512a865478801154107e622381f283eb07d41c881f897531e245d451f5814a02840da8a2101ea47028f9c21323e320f44a58872a37f)) (q (ReplayFast.packedGroup 6 0x276c3688147077a07e45d2844908f6106c54c41f992f228a44ed86d103f2051c45687f5148a106c5514a4b8efe1d64898879513aa23ea456c3bd175211243d591bf08fe22b438a87cc948b0ef423e847b0892482251ac29b06fa456c4434a318eea0dba4edc9db145307e44cd49db92f2276c512c80f131127e68f2921a93b71b448ec89da93e72ba407a8b5e93b7051c110822702c61b440fc897913b6284c909880b08921eac50e88ad0fa1276e0a386d103f225e44ed8ba913361fd44d949dba066051c11086d102ae24fc0fc89790b521f5c4f989db1336202c4d349f3814a298452c8a29243a296a4edc0a5014200ac00c86cf0da609c45498f632002064c0ce8f568da307e40a389790efe47dc5328ba117020ef41d787890892276c4f989f9144a28c40ab8221115a29141cd83450e9e47f42c3875b0f2a24f441288a5146a1b445504a4583f225e45d09215170128d619e83e506a603d44c94a31828e25e40fc91f717422e0422483bd08fe0cac5504a25829e052c4f749f988921e241de89f9029e28948c587e90e9248541cd4a2589de00b400c85a90b66127a4fcc44915ca0ef4277802d0056008400c847b08fe0cac21789ef02164694349849e93e7284c4008a2493df082c8e049db92f207e48fb8147014a028411381b908322a82456c78909fe13dc39c873f0fd246cc30941f9828e25e405280a103f208a445681b4935f113c57248ad845216ec0738105115a1d643ad8acc915b26bc4be833d0efe02940508795127a2094452835307ca06e2415c82b115926be1d783a514b11f4e19e835283f325e40a385bb03f2282c3ac85af141e155c4d789f3075e1dfc4ed466b904a277a0fcc1470b5e16ec4bc81f904461dfc4b7896b132e264c1d781210aae1d643ca89ef127507e64d781470b5e16ec4bc81f90cd627e43e94a2b8f56453c3e649f9932e264c090877f0eb2155c2b988f313df20b447d858e8fa7051c4bc85bb0b5e1f4c4fc896b0c0e286c4f78b150fee2dc250dcb5f0fee2c424fcca2914ba181c3fb8a7893df17ac1d785570eb21dfc3ca893b105a23ec2c547d38efe029405181f5145228ec51b87d3075e1d643fb8795149a24ec3c487ab105a1fa448b84530dd228bc52182790cdd19ae4d7866b2381277e47a85728cd707e40148019028e16ec08a83bd082e11ec2228447089211f42d784ff09ee186c28087d70c621c8438041f9935e051c2dd899312f2051c4b783af0b5e1dfc3ac81f90cd6200c4ef8b148cd71d641d7877f16da2ca42ab87f70f2a27bc49d8bb1105a292c47d81210b1d07e64bc814712de16bc33581f913df1d641d7877f16e2277e2ab89db8f2a27462b9893d1307254447a466b828e00b42e285af09ee0084254844915ca2ec44b5898302d619aa4d7c147135e259a4e5c5570efe0294051858f0b1604842f581f513dd26be01685c50b5e13dc01084a9014219ac0c88f828cd70294825420b81ce47a405280a113f1051e33589b312f2051c0fcc7eb135d051e4b0820b13961c9c4bc877f076207e449f814703fe08944be875b12ce25ac4dbc0ef023627440a041478416272c393896703f224fc0a391b71385051e4e581f9127e051c10587270ad616dc4db8085159246dc50341f98416272c3938029003207e408647278456277a0fcc147139619ac1058979005200640fc822b021e16dc8f08a01010a25ba0fcc147139619ac1058979005200644ef810f0ad616dc8f089b7010a28020a3c9790762272c105802900321c9c0a389df03f2039c086810f0286105c1d985a308f6111c91041f98416272c4bc83b10e4e051c4ef80a5014624fc4ed81430232046c8e081f913dd276e10589cb12f20ec4393814713be029405180a113b6475422381f308f6046420d814513ea27e60cb818b1ead276e1d8896701de28c408d82010289051e0ff822b044a051c0a280e7023624fc4f780ef14611c9e4bc83b10efe217441489450e4e271e3ac87948e4f272c4ed872713be00a400c810f141624fc8db8acc927f0d1420b83b30eea0db2393c9db136e2174414894512f20ec44e5866b04161e3c3bf87730b6e1c9c38387f30f2a1d6c3568ae9068a105c1d9836b0cba1f5a393c9df07621c9c5138ba5127e47848db8ae88e4f277c2d189c70e4d277e05280a11dd1271e8f0885d105225141d8877f138e29fc4fe472790ba20a44a28859105a23ec1d8877f014a028c5b38795023e1c9c2c685eb0bea07d452249c78b462174414894510b220b447d83b10efe029405180290032478408691b715a2047c3ca872713f216342f581f4936f272c3358979014a0284014801914f229843f98a71138e47840dc89b693b7082c4e582250cd625e44ed89df16be1fcc5ab49df90ba20a44a28859105a23ec1d8877f0b4648843ca8727142e2e945b389df1489285e3f989b294032d1c3f98b3c93b72174414894510b220b447d83b10efe276c3ca822504561dfc01480190e4e1d4c3ad89f9021e2b3420b920293f3168c8f0922114622b444efc5f50b19276e5af89db23c21d6c57449db8efe274642e8829128a1e52457c0f101e622ba4e5c9890cd625e44dec7f7136524fe073877f0b6e168c5a38b71010a047c0a1885910ba20b441488fb128a1e54393858e904f029405080290032043c089842303711cc605080a5036a) (q (ReplayFast.packedGroup 6 0x20a447d885d0282039c2c385550b1d25ce0fc85b70b761dcc0a382090d3a25cc3188a2b12f218c4515869d005200644d589b30fee2624393847d082e26fc4b3497383f2168c3b98147041227343698972937b26244de89aa939b13dc280869d09fe028c3e687ab0c361a244bc870508a228a24bcc32d06522a8c456ca850fee2a72104c209134d0d4e014801902ae043a104c1f9028e140427b84ef014608241a985b90ee622b44bc49c3888a29724dfc10d13dd22b63d584490fa21f3452e841b11590d4e0a38209077607e4393802900320d4c3c487ab08924674315847b135f105c08a89ef12cd0d4e0a383530d3225e650b89aa86a7051c10483bb03f21c9c277802d0052006425289790fe6289c5af8b9506a617141168a01092626bc08a83450eea105c1b582b308f926be05280a1127e27cc7f98f4b031a3faa1a9cb5f0eb2289c3bf80a50052006408789eb127e0ec40788ae90f2a0cf449e8825114a0d4c1f283eb23422c224bcc50109ee25e437d802d09de00642528727014a028c014868d0d1e2d6c5c78a211682124c4d7810f13ca270c07890131fd6072c7cb49af975a06fc27f84f7014a02842d7822d16d6186c2fa90471ef6063483a4979814a028c4bc868d1492089422381f503e604944e149798a0213dc37d4209841207e40a3850109ee26bc51b914b165a1fcc4bc8b26935f08240fc81470a0213fc27b84ef014600b40158029004200640df89af164e1a8434685b90b5a1a6458684a9093e2c4458a89d716362cb430d84930bea43c24d7c20903f2051c28084ef0efe1fcc59687ab13f21dcc2dd87d10f9a27341f283b1137e18ac4d7868316361b743ab8421084a1e545628a05127a03bc41288a50fa526fe2dd89cd0ee61f343e8850109de00a400c89bf14c2289436e84210219298636a8a8493f31eac3c4850109fe13bc01680291622299458a8569024227e42f58a4b074a2b143ba87d10f9a108436e83450ca319443a849f99622299458a8557005a00a427f85690eb21dfc4d789f90d061a3c3ba8b1b161a2b1424983a50f2a298449e4a658eb21eac3c4877f0b5616bc3018b0d139a1fa44d783b1072219d434187950b422c6c49e85550926298641288f50ae1278609085570b1d08260fc8147101a08244f049c3814a028431588271385289628084ef014a02840dc87cd084a1b72104c7ab04121dc434c87cd0daa2a724e1c9ef14d108263d580a5014208242e185b70b8a1a3c5ad89e5135e18ac5308827036a1dd48fa89c2935f1eac3c4850109ee2892104c50109fe13dc27780a3005a00ac01489d70d1a2d0433a89af160a0cfc5c784ef003200b425087ab04121cf43a987730eea2d6c570849307ce2994536c7890c061fa41c885a094cb2d6c5b585d10aae2994455882911f215c2534c1b5144129961cf80a501420d4c54e80f5144208a421281b884132e3c3d5850109de29942dd85a313ca1f443e68b6b0752047c1f286dd084210945708a210eca082407791dd0fa529965c787ab0f1213fc016802916b6124c53087e913f2114c2b48abf0b5e0c445ad850109de00a400c87d10f9a1b7421082d7084a044c570900501ea2882530c50109de00a400c862b0fa21f3436e8421084a04544f78a2093f31eac3c487e9071219c43a849d78f561a8c3b485b90b5a15a44eb87cc93c31fec40681470a0213dc5d689798d1a1bea0fcc9e103f225e427b814713c207e44fc868d0a02028c37f845304fe0c2418e89a7151e20445424a5d84fe0c8c1844a5b89ee13bc26a854883f347640fc4a5982c2025a509c33d0eb6284a52ac5970c2529460b08232948b1d44367863c945309fc18449e183f247640a3869d13c1284e3bf83a523f5276e0ab810c83f3051c0fc869d14251f3e3a387d083f3051c0fc8345076a1dd41b5826104ba140427786dd0fad07e60a3850109fe13dc27780a3005a00ac01481f914261a744ed87690f0e1a3434e87ab0f9e275c2b48591144b1fa450ec4530dfd284e4d58147242227e41dd8a13089211e41938a1c93f327e45bc8b9d101e2c824fcd1cd13f2202c58b4a1da4222a74547880b153127e6406880f16f127864d58a2513351b461dd8449065a11e20fcc147014a0284015802100321dcc0fc87d10fae06ec3d5810713c21b444fc83bb14261b3c369832d04e611e41c782c30d3e025a509d20b10161fd45d249e1828e1a744ed497993c22c5c4bc8b8493c3471c8d68ba493b7266c4d987f9134d1b465be8bad0ff22e743698a9c83f31dcc05291a103f247ac36849d78f121a7434686990c7a1b743a8838907161bfc18e83088da3051c27f84f700520064368918f0b7a17042d3810d0c221a7450e89db162e25e63fd8b788da3051c27f84f7005a008436889790b7a17042d384a90c221a7450e89db15ee2b4c50989e113ad287627b8021005a12a45848ae9144e27ac4f0c3eb01de40224edc7f913c22d9c56e8a1d160203bc2f783eb201925e61dd84ff09ee02945be8b0515c228845d683eb0ff22e741968479088e292430b85f302d64102368c1470052006408685c102ae2df45d6847d0ff20cb45ce41f98ee61b440a387d10fae1eac0fc880b0fea2e941968fe883f32e143f981f8915b1bfc34186dc8da347ac4fc41f996f21b4c547414792f2051c5128a28828f25e451487f51016) (ReplayFast.packedGroup 6 0x2a240c78a829513028c28984df209e3bd4363806d1242032c542c94b05de227418c4a8388b6028c28984df14f21b1c796806d01960bbc53483191122252444d4a7f8336063c7a94a7989ba27f64fe891e94eb29342898a371e02282c48f806d129222445349188914f063c82547259166229c1be872506a929c64a0895a949b29348884a6989be0bbc532c3cf0595293628b8a4d1fad290e0508a42949b293405084df221e1b1c490894b113a144c06682ef0632117486f4a618912143402c86630941293628b8fd70a2629347948a5d8146290a526d10f1f06292601c89f2948b0ff41a682e904d528be0518513145e290e03680c89483066c0564a3d81b6178c0c04a3b89be1b1c8894a3789be1b1c83e4a2f907a248426f86c71e5a3e1c515c039015528a629f831b144f26ec47749f389be27ca512c78d0f12186a50bc4eb09ce272e3c687890c2126f627684e70cea26de38c86fe8a67272c4db89bd0a6614c430e84eb09d2139c2cb84b70c22129c3748c84939726dc4de85150a2e139c4e58fe28f371e6c3a849bda1de283c4de85150a66137c30e84eb09ce1434886910f1d363e0c74b91110c4a41e40f086170c261f9c2cc8a1721be286c03b839b02c611c411b4a218072022a50dc4ef09ce032250bc4eb09de1f043638927120e210c0568189032a0674825919f202d283e28b8fd6941707840f5902c940306344d980d30aa9219e495886693fb252443083cf02ed27e6029809a93eb01cc25d84aa93e7275405549ef82ae27ae2c0810e93cb1b1c4efd1390159275e1a583490069275689c86c693a30a5412849cd920e249c36349cb80f226fa4e3d1890dd632124dfc675097212aa4dec50b136f145428b861d09d6139c87c90fd1f9a43bc31289b720e526ee483889e936f165c0f08612936701040cb80a8935f076c0ef839a935709ec8934997a2721b124c9c907124d1bb628680ba8c33017c25146158c3213cc30a46e58dda1b9428147e98f12113c8e843dd8f121fa21b5c347080e0db41b583dd00b6096406d8034931f014c26884a292fb0d1408283b706d925e611e9136908f211c4a4883092e719dc14648e791ce13924b0c69f11d525660228957815614e44a2c845119223c248bc3bf089211e247dc4d50a9523d6055883f011620d649c883491ab107423e48cd93aa255a45cc849115f252c49048ad919a1f4a452c69d0ba521762d7861a905b11241df847e87ab0cfc0b583d490530cfc1ea4827870a0e040f9482592b2255a3cbc5dd039605d2398c39108fd1c9e06981748d9f1404055469f929623522c5c7170a9115d641d80a88aab05d489f883a8a03211446488da89ff240c4a488e884474514060420b82b6025a104c941114d07e64ac88b8805b1dfc3cb40218042263c0a3869f041100ae22883088043051c104869d1356051c1048973003207e4014802107620eac1d2802b13121c9c196847d082e04544f789fc80572624116896080431dfc4b9820903f2051c0148019005616bc01680210e4e0cb4087893f041607fc112899312fa25ac4b38759136d082e23e89ef083627d2010c1f9005616bc3c68973028e082434e80a50142008441389ef036a281439887ab0c0626ec3f44021805a00ac4b984b1041207e40a384f7004207fc315820b162213fc3ac878d0efe1a5458d84930f2a24f44a28825105223d4489885d0d122c7c319864b0d7a1f5c45781410aea04642aa85a0841707e4315802b0412051c10582230d3a140427b80a30d1225e4514870484471fdc25884f70042088c27fc6890955088e1c8878d0b421cf43a387cd0da62a8a105c62b0f1a12c427b80210f561fa41c886e90956168439e8a82805b07e401585af12c100ae4b9814704121a740148019041607fc2c5802b137a0cb4111402b805a00a427f856900321e243ec87ab0d121b3c49d802b105a045447d89ef1416272c507402b8a0200b401583450eea29143e6458b828e07e410489730d3a082c0ff80a501421c9c0dc84250b16245c8a58a1b115a2dc42ab8759014202940da80e71149162e0ff80a1014a06d407389970b161fdc3678993127a1d642ab866a8b17048405080a5036a039c3bf8b110eb2155c4ef882511fa24f489885f50d9d082e2588973028e082434e85d103f20294050820b0e4e08a40dc81b507ca108c07389af122e162c58a8b4b15a21fdc3ac87d323f21b3a48bc917147926be8a589bc922f028405281b501ce28dc51d87f70eb2155c452c9d10d9d162e25884f7004200b425484ff037e04842c5907b0c361f64367893d1496209456688a50eb61f4a2c5c0a5014640b40e58fa88417051c4b982090d3a12c42e881f900520064105832d045a088e4d7847c841712c44b9814704121a742e8877f03f2082c58a8b110eb21e544a288291202155c05280a313c2162c51b85eb044607d2105c4b112e6051c104869d0ba207e43fb86cf127624f44168825122e23d44d989bf16be2dc45138a4d0eb2155c111820b0ae526fe3bf87ab0dde452c3448a2f0e22290c3e6827d0ee219b43198a408d9f1dfc4df87ab0f2a1d4c3ab87590f9a1b3c5a849bf8efe271c5af49b391f61dfc4c989e1132d25ce0a382090d3a07e43b985bb0b6e168c4b981ff0d2a13bc00c802d094226ac4cb8961133e1dfc1d8811f0eae1e5449d8945105a)))) (q (q (ReplayFast.packedGroup 6 0x2aee73b8e7907352ade3148548955b122402f84a095573e6c0c98fa0947b029451e4aa78302008c0644aa39f1e065482c4aa18f6a0f7251dcd311a5a1fd469948919476224254ec63f04e12a6608981ba952701b4547c04f01292a26544819b031e3d5a544cf61032a40c2542c5090a9d2a0e63f8c750fea31ea066c0cd0dde185a53fc7c11fcd29e622d831894eb198c13848a191922282538c55f0ea124c6498873494d301540d280db022929960c79052949b00941374921831e3d521e6c3cd21bd023e490894b11d5023604780010119280626a8550879b28041e64a4981fa215649c8854948b034c0bc490ba42e242a51dc94911a523fe4a088fe87bf0d1c1ef4861842221844a48870946f01b48c44a2f80da013404c4879919221e2507c50314171aec35c8750940344444fec7c1221d230e05180cc913f116c10a4897802e0094174826e90ef122402984d10941204e23e8c2887a309c41ad839a879b437c44f8813079a0f447eb85090fae30e4050830b09be0b9402b80b50312068443b86c7209e445c461845d112d21de490894b113a0bd418c845d10ee41421e6c3cd2209279609b810e92bb1f9c30b49278f620f7a492c48f0ea1227e44f83d1124e116c26f8924924f0bd47eb48fb85ea3f5244fc3d11f5228dc490894b113a227c462c2f50631230e17a8fda90ef137c88b88770bee1b1a44bc3cf10ee0fe444889491181095e1a6825690ef137c532487586b6044a2fbd181123d0f4686f881301460f3418588fb079a204c2fb84df10ea06fc0ea83d10a12466c43b86c7209e406c39388611292226c44b911690ef17dc40983cd10ea06fc0ea83d10a12466c490894b113a21dc44bc5090146117418c82ef0aa6005c05a87d7043a31f243bc91f1292218480e90510e4f137439343d189be137488483d1209121d61e688130bee028c28984df09ba0324066801705de441428480b50356068443a86c7209e406c0698a69112e0f3c483886902f121d6490894b113a0c6422e911090270c2c17487d7187117de05183cd0616137c43b887511864384871906d21ba14243638921129621cc4ae85f7031223122fbd0e508c2188c40985f70429230e43a80a3079a0c2c46188fb8312441428488c5816a02e402b82e491870f3443a887709be231422d8927037e441446188fb0a12028c439889d0422085418c82ef0aa6005c03680b513ca188c88849e59e56413409e81a52031230e49381bf09be29e44614927918a116c051851309be033417789258632227447dc94b1242230a462c30b08fa41fc22e88fa90eb144c26f887521c63dcc52489f30d8e3c6c002891f00da25248c4889105de0b2243ac87520f2066c7c1487590ee137c43a845b118a06fc4928a3b0d8e3e1c056883d129621cc10a8623222d24964938907108602b47c148c58146144c26f8a2f1296227418c831b05de033c00b802500da230c147830b124a249c4958907118a210c0568ed7052a29147b248c38d8e443a43bc0a3079a144c43b88c30312279483690dd0a12466405a9009002e062c06481eb20792796461818910ee0f344f281eb13fa14248cc8a01141606647f64a01831e064c7fa49fda0ee063c82449e59186062443b80a3079a144c88285090192005c05a48c3918641b418590e508fa118447dc7d718f9230e43b83cd0a26137c46181bf03e207ac4f2845b13fa413c82486c70a1224844a58873042a187447d49fd88b60c2c24083cf08fa318a4f2c8c3037e137451b89fd1415230e43b89e508b6028c1e6851309be230c50086c71d4a442482785090bc603240668023004e061c281844b0f720f7a500c0a3019a2a1449048c38146144c06682ef063222744a588c3141d27960518513146e2484066894b05de227418c889f88ba41fa43bc87721be028c44f81eb14fe40b40ca8f5c913f062444f8f5d14fe06642f1919f1e99227e0cd907890ef137c43b90e313ca3dca43bc0a3079a137c26e887508b621dc0df81eb113e3e047a98f870d8e247c49089251292252c495886110e62274462817504220c6418d83fd01a2034c177834d1e9a280453a8ed6940304dc14a8a4d1ec9227e43a845b01460f3426f84dd015a210c41d883d120e25244a58927113e231c43088730d8e0c6418d83fd0422442482782ef069a05d450080d1203629c47968a7580da154a538c137052a4294526c05b0372043243bc87508b6028c28984df145e29344a5889d06320bbc067802310ee3d4c7c385e3030e1b1c1e4892507f2273649588c490ef144c0518a2f1296227418c82ef019e01b426f80ad10ee210c4e68f2c949b028c28984df145e252c44e887508b60c6417780cf00da293476b89e51e59293626f88771f0e1b1c492892b118a283e1e783f890ef29248874875946e277c7ae4845919221121e6c3cd141d1f860ca80ac879b293428a83cd03c244321e6d0df079a145488643cd949a06fc26f81eb14ea41e422d83cd031e413c82886c70c4a24844a58873113a23ac10b831b010a14fa1e6c45b09be0f3482790510d8e189449282150e4b24ac43a43cd89be13741e683d193fa1b1a1e6c45b0a2a137488b8ea71d46189410a887310ee252c48388631186227c4af817702ea0ff418c831b10260f341e880d301aa09e414c82950fc229c43924a75949a06fc0f58a7508b6) (ReplayFast.packedGroup 6 0x26bc52e4ba58a5a2e928fac0ab23d7140424b51e9821a043c3bd89a2a3cb1de41b851e381a606443cb42578ad6124c12b8110a3c312242858502a3bb0a3c04549eb80ba27aa58dc50b1635476635985250e222e3a8eac2450ce618f28e8c0dd0ad14736017826e96371994556411796360db2088c117003604428e3c295144328ac5618a20a38b00e441e51c183aa033a8dfc5e50ea146de5bc83030196077c0ed89af225211d419b51b383aa3ba28d8c44b121d46968d280a8a35b2b0c05449ef80ba27ba8d2c83f106a02228d0c52d14852f0e24a8bc301e6314a8cfc06d09a629628cec2a9012926ae421883b1042450c4d551978cb62d4258fc2d3163d463e4248abf0159463632d84cf1255196625c84a08ca31964328518b898624ca8a3d14716d9460e27384f50db945b60648075073545a626784a0a2b71acc38a86dca2831acc38886dca26314ac30b46b7a0ea1adc35a912b8af215fc3a84b1f80a21c54158833316220ce417e8b1f224f057c8a050e591b6211405450e38e3e197436e50dd80a616047f950a58ee61f4283ac50b0e3e196c36e504780b2143425c86630941410600580bea07b015408a503380ae0b44059502f8572025246ec64901a6120c358823d09ca239c46e8867110a235c0ba825501ea1262816c39b025704ac0978034a027450c060500d8046025a804c23d059140163a586689ff319d42534ff58a5245a27f9c4d1093d3fb603980349fd7165c2534fe985ea3d8c42480c29ec7224c35882f5116a004c16448238d6208f441188e69ebf1ac445a4b3d967a125a5afc2f522da2d7a7aac16101393bd677a82c89e9708f432482c90bee1b1277ac89911cd3bce286805901692e061228b809233244c48c4eeb80e62342774c19f17593b7631586129d4f090c01a457d8afa1d42751c05d0949385e33b86fe9a67195c33387509683016c5a04d3189a60272696c051056202525d8c3c905992eb606d8180975300e40544a8f82a62a3a5d2c30323112e868948336973b1ac44584b958a4a2e3e33a86fe971717742aa4b8580c6030258fcb1f01292e0632a8b7d8ce218f25bcc30316e314b4461424d849a205a5b6c06301852dae2938079019d294622b8a5096cf02ac00080c296bf1ac45adc2f50595113e3db844f07bd2c5e0e5879700120302584c4c309552a9e33a84aa857701e446840c78016031a154c2a905760e6a4f0c52700f203224e3c063107626fe8a180c29357030c00582c892bf018c4aec2f50185254601c8b08819b14b4066494f8a5a271a4a5c06d23052076022881c82531e340944555808215524a4c483162d2506294895c92731e144f049378f0626aa49ac1911dd524ce2919196926302848c6492d8f06449a336c7830cd919be3c1866e892b120c24a44998906126224bc483092d16363c2858c924f1e1489847938efe1e4a3cac77f0f29163e3c2858e8fbf1e043ef47dd8f021f721a8c33d06a10d5619e835488cb10cc232490f868e249a46fc52b154d234629289be917f234445f488f91a2223a42fc8d110bd23264a088de905f250441748239192208a44cc8c911312216464888490a3232442848b5929622d200ac94b002921f64a5887c9203243c48048f9921e23e2035c92d00d52456496891492272544498490792a2253a481c951122522ee4a888ba91cb241c4af48c7920e231a40dc939103522c64a488b0902f252440b48e39292240a39ac9370e69238649a873491bf24cc39a44e591c6139246ec8e109c922d646f84e49167239427248b191ba13921bec8b506f920be459837c903322c41be406b905e01aa00ac8190029208e4118014903f207c00a481b9036005240bc81700292d5e0d080b509d606025a8c0530941263e244898e8ddb02843764619891218625a5c7892339060e052818282ff02940bf4185814a06120c3c0a5030d12be24584ae894f122c253491181462442067c0a3019d0f861a383e0830302940c04569891a15a205cc0a1017102ee05080ba81670284059449f8912127a072c34b01c90db61a2836c895b122c25644a9891612a231ec48f0c791276244849c894b122425244a38912128a250c4890941091e1a482468193028c06445538146154a05bc0a1016d02d605080b48b431e342d040cb8a5a032a495c4892255241649589048aab06440698555015d2d1e0398153009e131404b4b41873605541ad810c967b1a7c4194b378a4a140a41ec83d10912cb62918a5496530bec1cd4b278ca6197c3a84b218a5a0c0c37f483d929620f258fc47516192c1626d8b049637016c1374b17808a192440e483d907a02aa58ac833109202240608137037e08c2586c06f16192c462368301066d2c36038839a961328840448a35875a28d2583c9230d8920e64648838960b058404fc2bf013b027400b809e960313542e94275856e0e6a136c275003a09b2065c0a300ee0c140654aff8ee21f5257dc1e507352bde007817895eb21c410a4aed89b6025a574c2c107352486574819b12412ba67af8195205d2b964108868916f0df446888b695a32b441e648639296218a532ca6521012b86017811295bb485c3c84ad780a20ae413a4ad195a24424569c70f222d2b46385870d22152b362448505093d2a9e05185e303d62a9a564cf75158b41bc0c6903e958720cc55fc94b1079)) (q (ReplayFast.packedGroup 6 0x4d0408d843f04f20eb476a536d832a2c5a252c05909494b4e031851725a60222094c1290b954dae159826c95c3016c5708272a6d30a6c9b3d2050f294d963918548a6c7155c2b94b3789162cda423c0630a2e2e144239340a6c3063497f535f80f2149c254535d824223f27fcc5251ff14d6e1de847a918b26ec46249038f2a240c49e5359896614e29abc01724854d5628e854aa6a71c8c356535180b6044c9a7c02f04e14d3623e83c6a697145c29c4c8d83962e125f3cbdf17c2124c5f34c83990632342498c9ca6931d643c9482f8efe0ec408d882e8a6b30c429a8c2aa68b34cc9a2534798ba31e41f38c6ca68b017c2524b098cea1bfc184807916114d0e01f8b3d2681048e093812300694d06259803f01114cfe28b80c2a67b37240318d8ca07b0d141a5903ca67723a429d4b17a27e450c28c8b16a3d701148f55339825a00d299bc867108202ba99ac78b0f121c1205fc063017d24264128908a667145c06253318a2e14ea997c04909294a163ad9284a65b01143678494a65713f427993298f161e2437d5327807a4c96031808aa64701ec255532180b6043240ec48310394c7e38692e4a63b064c873531ba27a1e5a952c05b0222043c1a292a4961b2c3404d53198e1a14f2111c06304454c5e0268096a62b142405a504185ea0c6444e889b1126450c820928aa4ef062c93b5313831a02b2988c5090a994c3e04b809904fe49b2986c04d24f927564ea80aea61711cc19a494b80a612ec4a5519da24e4672984c52d14b905560aa847504714c1e4a2853ca60b09e44a8435986b20432981c6b105994c064b08494a5ff01140545279827a062c06980f910a6450c89f9278a5fb14b48c4527d8a1e49f297dc52d146d4be6348826e8dc71d5c3c846db8db613b43715207810a481a301c7ab0c062d2a97bc5e303050a0e01a89d705060e6a3d6c7ad0f5e140a97ac017004a09ca979c30703be230a978c48309662072977c75b0f294bb6115841508f54bae03c852723114ba6211897ca43303cc0a0446790060eac3c9921908cd4b9e26f88ed0a754b9628b853b10a2030a971c6b30dbd4b863d583dca5bf1c742838548a54f072c2ee92a701814b7602180aaa5b71c5429686fea5b30b4405d493180ae24c296bc015111308f4120c241047e222248cc919126d488644588a8889b11345d648898536222432651b78e3246da36ec4fd0db9222648188888b0b00ec910457d8b0a15f296ac5e3034a2eb2969d2bf0a714b460b1814f0735404e80988309763224c55f86b1116a02ac2eb8005176206120b6c893157e1ac445a80ad015605b400282cca59f1e1c35252cd903620fa965c65b22814b2629581e101914b1e80988e890a3214447852c5916223a2961c1c101814b0695e8885910a24a295fc83911e146b601c91aca0db145c83652bd847a094a95dc0390d8a44e405550b7928a02aa836c51520da42dc7e290e1257307845bc513183c244c295bc04101554ad68a1889aa56714640e480c4a563002c9454a0f8916283a448c04b112245f2957c02301354ab62f181faa5571a7c24a52a98d661c02953c85111cd28f60f58a3ca5231de494852a581b20e6a951c49711b2236c441883904a6002c045525f85de497a576c15b15d94a8609b8112a2e745cc129529f8c7e450294ec1ef019132e614a8cb8a53701542869246a533178428152978096192424c52958b3612a24f2c03f092a02242b589e4a527136c04e529184ca268a8cbc4d3232d491e2679246a4e71604939528f9486114451b4a0f8a4a283a946c2f5058d4a2e35882c8a44f06149138180a5130ae4138494b8a4e01cc255894b09514a1e039848b098a24ca938c07324e14a161d28792a507130c90f518b8916462a940c0d324a949fe22b8336889b11340c2527d85b202da93dc1bf042549e60318726a4ef00ec0319221106620c443191430e4d49d60e08b84a4e712dc24f4639850a18e41235271898e487a937c39b02b22a4a574c2ad15d149b60b28151073549ae35886c8965303245949188a4d30edc1b6526783de07c41cd4b2988a22ca2932c05100da455a931c0db0309498628181850f720f7a92fc1bf019d497624f84a10ca644aa92dc39b0f3a1ab212dc25b006949663318618917f20a445f8734a4af0e040fb5255838617740ba51ad832e46b4910487582ba21d2929c3071185494603a80770735493e02f84eb0bce179469984a495f707a457d48e18ae623e447048fd8aae16342b9898311f9493628590dca4971dbc3ce89a2a493017428592478b02127a922c1591619490e0128270a483472c443829ea47f282c7fa523d8e0219f4382523b82ba052c1cd52398d620b348a980aca423122c9085237a45e084c91ac725109946a602791a8a467014404b523180fa0e6a917c519245d1c9e0e08727018148be0e480c0a45b16442b4522b8182451405452298d663fd60528ff4a44f1134487522580c602228f5d1eb0151488e02280aaa44304f4044521f8a4a2a9a90ec65b1255452617a823d2291486e02680b481d308f412880e91035485633a86a6a427143c16f8057017548463598b36a41f143c16c80b8849b093407e4555839615528cbc50b232d40be028902ea41714640e580c494a306fc5285209821a1dec08751fd888a11e28fdc1e10a5629728fbc52d0196) (q (ReplayFast.packedGroup 6 0x38663ba92e897031ae45c0473389ea1b7a1b9c63f0cba386472243698e660da41b94e19808a51aa62dccb518fe200c65b4bc392c214ea08bc11704d929260559153059928c603984c122ad25864b084968e67011424183430682367c031873286d30afc74a8073098e46a41b44733902e20ec055471d888a4d6a336c12503f50da638e8ded0cda1ccc1b48197033a38621b4cded0e3a19b439980730d7a01141a1833d25fe292441f885501ee04dc919836925fe2afc4758843118e145c19f833d250e28c424985392842083c1fb8e7a94634bfc4218883008a0d0419e8a3104aa392a518d2ff10821c944218883008a0d0419e86210392085412a8e3708be394a399c5171c4a4a1c0cb89b31d8220ec4208abf0c4207248a1872511d614f406282150e0e0bbc22b83111cc60b5ca36466d960a0dce9468e6286d30204022837906e60d0c1bb8733067a4bfc524883f10aa235c07b8137028a025c04e885910b601448e1890706d22f0c249866d18b21a0c62d43698e5e1ca419f83b506d228c41f287c717da1024638471d8e3a3ab2524c04506860cf452492fea51b01149fb928c8e3b146c38e547988c20c62a3bc821260551ae0558843110651aaa3ac2b9013951ce0df8186813f056c04f4aed809e2bb2a38c3dd0e010d660ae8358a8df067c0eb940b088608ca966c3430682011496692fe943b287437d53eb80a24faaa36c2bf06614e5602d9394a8d70d0419e804304a92926524883ea8d3143449846ed80b21bb2a33c343067a04f407b546589762d429fbc82127ed27461a0833d13a1518e19f833d0336116c1fb528d867e0d04946546183460f5c0eb817ea8bf07642f181a30301517617080b6a8b7141c390854ca2af01448ab5459a4da026a52cc06d14b1515e0ef8ae8a8ab42dc29e545380a6134c8b1545191d614daa27c1b71de551361729190a897148c281544991d2450c475889305ea4ac44ae5447830213cc064544590fe2252a21c4d50e3945de2839176a8834514646543f9586023258ac063162950f60808034a87715ac99654398b2e130c7fc543780f24a0aa10c515284150d6031922e924b1234492458b8a3e162a940c18b250150ce03089e4a863133c530542f8c7e4e1a499c079126550b62d184a6a8571c6c8a654298dfe1bf422a86bb225d509e28584b7093b196c24e542591a6236c46b9143107223b4061808b061e14ea8b9d173092d505e14a8063007a505aa11c893251550863108538a83f060c0c380db037950762cb85cca8371464060541980aa02eaa0bc08b229320c48a1883311264522a0ac51d0a9d504e3178550899b1c6c2668505229950460368ba4a81f04dc91bc1c9246d4a16110935a8e07103c8d846fd8e0613d437e475b8eb647e4942540d8a1e02eaa05c0db02fd3a9e245807d1d4d1be62cc86128de71bcc37c8502a8131e943e254078eca1f4aa02c1911f212b2605280a115132a2456449278be2249aa01c77b021649a2a00c27d12594ffe1d7802c95bb2b744a953fda42e1e4a9fdd1a712994fe6317854ea7ef210c05553f58b82043214fc085053d4fce2258308a7e31d843e9475b8eb60d429f7c3b327db1dd44d14829820a06ca0fcc1f910514fae158826ea7d310843eb53e788961c029f2c5170447088c5d453e38f4220ac4aa87c495ef460489f82cb058e138c57b53e18f261f149efc9071279140602280ab0a024a5a89ad13504a9119e3aa8466a7bb114c97047a78f4e1f7a9edc3b50ef209841b753d9897e487a9ebc44708f5451e41d9143108620848a34b5787720db208ec11d16ad27364e68840a79b08f41284b5782364f3426e80c0933726744cd8034943707540d08b57016a008c50d420b809e082a8c2c31b230a02b29eac41908f94f4e06292b50631289e230853d144e0c629e8c317074e0c629e7c29506354f3606a811b02e94f2e2589392a79301e401a53c7834a466299dc95d22864cea646c51919194f1628b895ca7870bd49e0c95d256a0c5a9dbc057276d4efe17a8316a77b14248cd53bb89f61c129dcc46122054ede16d80baa76b18bc2a553b3876e0da27f5c5231fd54ec60398098a75f0f3c16653ad845e171411a53ab86064baa962d2c50a6d019e03381c501814ea60ad809ca027404c04453a7826e08ca526c01714994e0e28d9382a74b06fc09b861d046d4e8e28b80630a764afc04553a190d24e7e41082cca73b06bc16a80b2a737037c0e98180a7330ed41b45397835e02ca9cac36104d54e4e03c921ea723069c51e538f85620ce29c6c5150a7914ce29d85330a7d1b7627586dca717014c25149b7867e10ec45b48b388361f5a433c52d060626da38ec71d0a0e1532272c6b1079e13944598867104205e40079302a2fb012c8be88d91042264c324823d0d6245d498186c9069a0f243df842ea713143c17080b8a6ab18a49aa4ff3809a14347f953878e1a1ac429e808f811e1b12987c03f0966125251bca37251e4c3a9c2c04509294e0e25e854aa703197436d537f8a0a12d424f537d81c615a29bdc1e113c124ce24584b712654de62458932a6ef11bc198537588de0abc19c4aad89722ab290cc3a32431249e09089268aef1d7c2bb53738a12486a918c07b24614dc6286849ea6df11540c34947928e1e5276ac4b300c6145c41d883f228620d406180c10116) (ReplayFast.packedGroup 6 0x12c3248b06a95b0d141a48270a95319a43248b38a4a7136c92954959cbe525426d852d295152ae0d880b2a953013403680a3146e26444eb5495a92a3e420a4c04f0292036408754a78e1e51e2a52c4db18550bce26d86ac85e30bc41798818a92b49c4a4a8f6ca9470bbc80454a194161c02a4fc4db235152760d38184a93709bc138836105d13c7e15c805100da3c7aa4cc2710c7e4572a4bc1250735525638692711cbe52549738f64a92b49c497d82b900a236cc0368305060e516626d9458a9271ca447454918292036409a4ea983863aa2804c6b120114b9e8bd804b0c92235c9738b069f0f04c40fb4ea9831e227a72fcf871cbe2a4c7498d9989663662549c5271525397e7c38eb30f1a1e2c258806d095a36d47548e5f145e2bb4386828f057237ac71f8049291f1924960d2c122b95236025948b8c9252264c986b1291245721b9c52b03d60dcc0c354899042220c95e830f20113e1e7c38eaf096212cca4493931b2d52263a6873f0922028c03693931b663a940268a2f13ae0ae471e86690c9226827c3d3cb1f0e4412a43c30703e224427a5c6b11e9551f62308623042951b615686770d553e1e9e584b31f0e3ca213ac2a704e9518e2598f2881bf037c0c34f87a796518c7c354678c4a3e22a31c4b10a5628dc7c14f8789664f2c7948f870962494e2968a369f0f4f2c25884831eba3e1c7c28f6d0e1a05e447492531ea64fde3588728a4a73db4386817911d622bc7b6870d00da1ac49428f6500a20ae404d852d057201b4929830527c719dc8d1525382ca49b457d9252a71b070c2ee85faa70f22ec40c52e981b60694087529d81b6069c99052858c921b128eec621270d28de036804d146d47360d2940a811f023c0bc51bf833608528d9c6b3250946c622f8214a16f028c036805113ad41be17f88c3088e0cd249ac93520de065c818506f926a3fc212dc26904b53b2e136893f06713b0600d91cc9ceb01848ee8a4c9c8b066c8404e25837a51b40dc4e0b80ea4a726ebc1eb1222008c0c34d9f83362a3a69ec7890f1a078430d4d3789d613f436f4b2980ee2ca2570c2ff11852b1603c89e103b62ca2549c78b0f1a01e42574a3d8312066c0cb8ac521d228f48054a8fa0de06747fb4a5588e643b2524c475057a0ce24e8c153152527363a483dc920f0114437d0b70a751f0e2598f0083df01d40f7859901b2052c09a47338f1612ba397c4e70e651ca628a84dd8bba22c21fdc36115c209b409b828f01190fde09e8585001203da1bcc71f27010da6157947a868717740e1817686830d2c1a3818483a31884312912280d70da4035804509060d041a180ab1076205c030913f1086208419f81d1058e138c1778911037e07540bd8e0a80d70de418589cd00d60de416e80450156210c4418e4513a2367c9388e9486f3398c022848306820d0c055883b102e01845d2436986d2375a035c36900d6375a1b9c02301910ad615a809480d70dcc03583778a0e45021bac0db034e016c1b08114839f179c8df406b86e601aa0bcc621271901ae1bb806b27ee398c0ff836906f20d0c39783750e520cfc19e86bd008a39d405588431076231c89f84dd1c1606540b9817907f60fdc2ee845d039e1f0c483886a89bb011473a80ab1086231c19f833d09ba37b40ce83f708ba3b2a26ec1d5008a120c1a08343015620ec40b80612366067c27984eb09fa502c06791b10dc10dde03593f7139901ae0358d370e0e3ab41bb886f06860cfc0228e0b1bda0644054883b157e44fc475817302f206fc26e85d70bba14f4760861d1d2a14ac52a486f83aa0d0c19f8341008a120c05588431076208440b82c700c20bbc4884377a7ee06b4731837700b60d84139802f02ae4c821bbc34306820cf402284831c8a4b74421883b1106205c4e8825100c2367c1478a8e83a30cfc1a08045149101ae69b8ead0e0e0d0c19f8045090638940358e0b27c651f405492cd038620ec55f80611d8244fc475817909ba14ec25893791d2901ae9fb8e630e0e05a469e870706d20de41bb8375008a120ca338ded01524b3441f8841157e215439288eb25d23b2c31284610a7a085428a81d100d621ba69ec045034e28f476080ab0c4214549834d37a7ee1b7436d87bf1a6e273419f833d008a39d40558843118e0fec0ce81951bda46cc70549cd808a39d47318e2528c627340554d379d5a4fdc36d8e631d961c3c19f833d1a6e102c69e53f786d24fdc6eb5485a60e02a2a41c4b30a75520629581e1118551fe00f803304d551f61a1833f008a063499b8172a7ef1c7c9fb547b86ae09b2a36c0db030d51ae3bc89a2a2db26bc8b65467832e37b2a2ec78d02620e6a967c78b259d4fde19d83030a5a1acc9948ba50e020ccc461812f08aa44a29f7c3b327ad4a1633a9284a7c70634705537188de0ce29a1c14915254bce1b0826ca2e7012c8b952ef8fde4f8a953c519254d4976267925c8e4f062c39340cd814603325b3c51716cd4bb625993428aab17742aa516389b2458a974c03b28cd274601e89d08eb70e943ad52db8eae1e5293cc03b24f14a361d992eca50b0c0c96d50e385a6438a8b2c4d922c949ce287945c8f4f111c942443d887a1e9a923c05d248d48ce1d292eea45b14b497951538bbe48b273dc05d24e52c1e58384969c97105c9f74e3780b24dc2252c50d0949))))) (q (q (q (ReplayFast.packedGroup 6 0x535484786490156210c4c9915c8a63023425985310e1a5344484808d0962149c0368aa6921314c43868ad28a6302349e585308fbf1f7c48486268a63019404685310962518c0b0809d051e01b402280ab108626ec18b82ef25f914c6298808d09664b9a298d43700ca011429880ab1086522c0328045015621043928843137601b478f905f214e1894230831906360bbc1478911293e06fca4d8ffc8a6302342598065008a5344055884310822afc4dd872511d650dc296907d15a214c480d8461222d406e83e806d06320c6c177828f1186527c0df901b2937065c10a4ad18a7a189488b408da9360194046894915a24e9ea1b90a095a30194046870d008a02ac55f88eb0a7e14ec4f9883f106a210c4dd881d0c7e532ca6f8515286e18745688f29221a0784888880906320c6c177828f1222005c01280611cea09c40448413083e4e9aa6fc065011a1c3402280ab157e23ac29f943729bb41e4a6dc625222153661d9839aa9af18fc40e54d580da4542a69c4db22a1533e312853ea997019403680a709b645441738c2aa9832ba404e515180a24542a23c79d0ba54e5e02b9396943750dc82445378a6e286a032c06510e54fde0ab8a9d8356043252cc52b03c2033a15bc6ef0dea1a92032c06529820adc25884b3153a29640269093a86e3c5252cca591e312a762598a9d0e1a14b42589093002e0134a65509394b24b9a54ec4b129a2013452c42b780ca530415b8a9c8a6f005c00d81d50342511a15bc03f0a5a023415b8537002e015c02a92c9019246240df81d505de424c28a93f6a127224484953f7a076424480385dd11b914de04682b727ee14dc38490d68a6f286c28a8483207617747af88eb0a6e187c86b53f7a1a6286c065922d03c218ac7348e6520764b4411890d7035e120485c87d7079e1f0463842b7811a14b415b8017259203240ea93f6856f023450d82b727ef1c3424194cf0a2a14ec474943727ee412aa67d43722190ade6dc870d019648b401f937b1d363a5c96886b1160e18fc15b90a0a95f0d6c08854519ebe514254ec06529822a7478c8065298e530254ed4d3298e1c3429694cf29a6531c3868a9d09be52bca1b8ad11e164e5e16d9396953b534ca638a9ca9a7531ca68d4371e59533e00b94cb80ae532c8c44a9d8906286c54e870d1df21ac439488e90a6e533630f8f3a953b1c3454e8f370e1a5204a65c2ef1e963c3a54ec0cb245a14b454e54c98f1a1e2430a42b7a592009431581e1245a08dc11881af296609c415b8478a967032c916852d068a0ecc8b64a9d9b42368c79b916d25a2078431592c929020adc11b802505de0ecc54e94b2a98f013426d8a58a98b2ba4893809c8f370e6c13a879b0d49530e0ab81ad06c20442a60d4371f0552fe5058a1ca97b17747af54b98f3a0e6a15ac4831ebd057e028815f05693aa60b084db013a0b048fb4e5f8f0e174a032c06510e5248e24b89230d9115660c7855894f350dc80a4873a86e44122accea910e6218c2ac4861838621849404a2f805e4c8214cc57b053101965178e5f14f20194a4dd4372189432e38490ca9aaf16443a848e18f720f823d1d437219115b60c78559879e0d0a032c06505e350dc83c429981ba454a032d43700ca02346dc90a0811b50dc88740659aae4b9c38680650a7e1894a1b911080cb0234a1b870d11d622bc8d586b1007e1a7c24b8641261e1d8c2418ad100ca22d43d185591d2a3a64470408d85b623b441a803f11d61a7c24b863f1cea4c3c2b583fb2506405c032c70d11d622bc8d5803f0d3e125c320930f0ec623b441a8893027a16142b68e95011a002c0328e9905324a2c98182f10f4a244a6abcd5725cd4a862b593509aaf355ca10910f287244826abd49b11d61a7c987803f092e18fc2b594a5297211843128631204e4a8423e8d572977130c88754b9a86e445aa52d439221d526e47688350b0a0184941910ea92b50e4794548d97021d42a33d46704e14a8602b82db2541519e0178114a5cf50dc79452a183620d84929c115005e09ca7c6c0eb102d3b5e0d2926294f329e476b80791ed93b5e9418f6c9cc319845054a7994f239847c84e739236250a730ce5f1b7250dc7b24db98e1a4b9a53cca79286e3d7253cca2f1f22397c73082ef1ce650dc3868db911d623b444988352516002c2c28a7900b63d3a53cc03f11d61a7c24b863f11da20d4449928b001608ec53c4e73a86e3b5a730ca2f0a5a3e4472f92eb2312005c01280611dae00fc38686b1160e18fc53c883511da36e6a33853e94f316140458f4d051e526a409c2e908b6204a51bc21301a24a82517ce5f146e29e46dc8ebb1cc228bca468e4294f328dc72f8f8d14f239a270ac4eb0c2129e6764870d25f60bbc53c8f4b145e385253cc70d152629e473984df295e38fa739c70d0a7623ac34f917b1c7d29e697d82ef009a2a4c53c8ad105b6529253cc70d0a7623ac47789bb14f226ec44988af22ba4a2c18b863f04760a3c73982db04dd3e3651b8a931b6928dea4a8e5f1f1a28dc9294aed80da2bb2a5bc821201152a6a4488d8912322448044a378a5a28bc26d804d00da12440518a370e7e1d344eb94a91c8152d63ec8704a91b45eca4688d8a4a752547c54f8da92a3e3475c9252a9671ac48ae8b07123e0014a58d181251545ce3249172945f136c15c8a2ea95f) (ReplayFast.packedGroup 6 0xacc978863f2729071e02280ab157e23ac4a481391f465084a1c8fb6838b0c841658f2705de04e41858fd500c62524515883b107e450c41a80bf20ee3a4474681c5038e254411f914687971f0422f83fc85970c8417780450596534477042cb86420bbc09c830b008a271c4a492f1015618fc421883f104220d47d88fa91baa374415986b125160b2c005823f235a02247cc813b29d225441e58fc49ac31c24a67432189863584159881d185618fc19094f29ac31af42488c2b06420c74a8449c7808a145c4e380aa96831f6454187f70ffa328a4e6c6492012511495e457583aa061a09cc1390a5a1c64181948125d648b42ba89cd0d760f7437e878b1d5646da4eac5e90a05248e0cf94ee8aeb49fc09c8575286e3a4c74791b68aeb15d45828139286e12cc6cc8d97236d15d66b082b3027201147218dab1c9e0b3c87387c10d62248c31f85750e0e4b3c5d291b7002e52b22bac6b10f820acca7294e713aa06245bc8ba501961c6491681d503b6008c96785751c122d02727c2b30272393c38383030665393e72781389c8704e472181391ac207fc18580450e123af4167890713e61f04a1b906c9d7b1c2409c8d611c9f0acc02286b1160e18fc5268ba49c830ebc9b44d6182721af402284911d7a0c0c2968719245a273435786b90d760f7437e878b236e1cfc3348e410c92248c58387c1100e1fb438490e708e63582720c1391c8236ac7274ebda57204e26d5c7091b5539863248922939b0c0ca40922d265227343804e438606520475b8eb5236d27364e691b69c83390c72091b69c9f0c0ca408e4d1c9e46da6d5c515120d04e693f8138932f07645964139827212c478989971b563af475f910b0e320acc7d94dab827212c47898f55132e1c641598dab1b3a366c7d98f269b57265c6d590e70f82398435891390d913ece33a92830a4a3fe4a7986ab0b2619843ce8a0b2a0d39864cb8f130c7e0acc38c8fb29b573c4c15987192995265e78981390962011425989971eaa3b9c6d48dab1e5e1c6415994d10cea14947fc94f305de1bfc2c98e60932f04e42588f131eaa12cc0228719056652fca79863f132d52fe3848ee10156534442182ef132646ac3e08f1b08e651e616783309e27124402286bd02723c4ca5f95052446210c44191050e3212c4a3c95099ff21e3429292830cea53cc355879d0f3219a43a686b92a0f287491855059e2642a2a5fc719096218fc3248e431c82427c33a85251ff253cc99186a30b2644a43cc94be9e2704e425984b1008a2c14a8280ab108620ec4c9888322863ca428b87190cea50e494185251ff201843c6859301860bbc37f86fd0d5e1aec1ee838914161e6435186ab0c7e0a3c3628709257a3c4aa82cb05027212cc7715503a28e28aa4cbc6b101561c244cb55018cd21aa289cd139145553fe012801d012d53f63bc9268a9f7078c30954f98e8e1f322cfd2310b3e12ba809c063202553de3c486fc945f0d8451753958e3253ca857c71929e6427a7d9d4f32209395e30e934a9ca7011438c82b3103a18fc72994f31e5d394e159863f29d653cc7934139a4fe04e257bc4f309d6153209cd3951f6653dc0ff830b008a2c1485780ab0a2e20ec41f8949228620d47898e571ca6018c561808b16da3b54060813915ed53de7d99395008a53aca7ac94921514e5693f9394a42b12fc90a54ef81b62d029cac71929dd28be5179394a9df0acca77881d0c7e53cc88854ef8566532c35e87d71f660114a7590e70f8244142618c888aeb15d47f754eb8e12538a2bac1950ae9504e31685509f673ecc93fc7231f771354a094fb3a4fe01140538fbb1f6619248bd88d91106208438c94ea9f771c64582927f1f761c2402294f50c9253bc58354f59f6253c62618c84a4ff1c6493f54e58f8206744ea527f85662c140ff94cb29ca3f7a2bac0af1086231c2ba83cf05de49fc1fc54e585660c2c02294f50e125394a7854f59dce4bc431f8fdd29e7130c90a54f1920e3214261906ca9df137c48354ed9f8e06747cd50af929242baa75cfb328f23ecc35e94a3066e0ccc23982ea9f773b9c7dd864925e12b0e5158ac3244953a616792f2a9cf1f040ca89d4a99711cca6551f58c7e47d2a72c9070f8227ca7aac2b11ea9538e28b886ea9c30f240bf54df92923eca91cc19d01e60f9c044800b247126ae4d580aaa9ab073c0c354d18a2e4ac60558843107620848a192b0a6034c0429d52b1a562030a9d8c4c72761532e1678338a93750cc3b886aca8f30a3c95e543f8cc21dd413652ab8ad64aaaa19c6ad0d5618dc3345305837e08ca57bc43f260915d61e7819515ee15d29e5c4f109d2153a51bc18d038651f2046c08d038628da94ec36125394e163cc83670b061df299bca931d354a860228497270a18fc95052fd804650ca92ac295287e4b728fbd271213d432e842864920c1424e27e85691415417e27687009baf0f3c57b415f80da057c8fb490f8bc6375a42dc15b205d19ae35d83dc880b110c202890e82830504335885aa03717542bd85a090e71e741e3406580ca21ca7fec41b04653e367c6808890eb016c43a4f1f831a4cdc0464ad388c20862568c48f048a00d2553c62308c2085a484c3b10f291e8e1a281128a631c2ca3c408d831a4952032c08d096614c484994370a621e8c8658065011a14c43d184b1008a)) (q (ReplayFast.packedGroup 6 0x4ec0c481110e323754239911b0a2e4d2c69380c09bab011441f88d7092e18fc41a9325051e492ca5d86ac9ba314648094daba6521e8a6cfc0db033e04326ccd21520f9351694391109a831974a744d3982763f92693c61d2609334603193250a2e4cc4061828f22b1271e38f918292a30a643a841f9809e0264922809c827704ec15f81f907f71c8c26c8551013a171ca6b935283f304ec1fd8951027607e42a6d271220907e64e3813b03f204e4022854d1b3e49c40578abf11d63344a6e934a99a333440228139138e07e42a68d9f015e2afc4758d611fcd334609d813924e2011466894eb20fd33469388fa88a9b07e409c804501562afc475854d008a3e94a7590ec9437112438049c7827623d615f881d89b64ea23d1c39b05fa1c0419b87e70fca2d2a2a6cd6121d90fee09d941107f50fde039949e85fb0bf41fb440986961e8a150c4d70a9907e609d941107f60b3c09d82b100a209241f28081008a0c2c4e388f50156207441f863f10aa293413694e922c60d3450d8d41032e136c8178d2719a204dc20a8423081203dc69f8d451a72034c1d387a5086607e41504d41a4e2405250dc13b05620b3c40e863f04da01140558abf11d620ec8a18645265a5084a7185170e0e1b0c0338a1b032e136c6a2842319a1286e52688fd09b640bc35685b51a8123d6a6b83fb02760b3c47a8fdf02760fec15882cf138e0144137823b008a02ac4218821157e23ac1218a4d121a358494582ef1bc2286a4e3c3fb138e535c09d82cf11ea04ec02882b1059e09bc121823b149a243409c80450156210c410928b05de36647118a1b8e32286a6ccc13b05620b3c028826f048629344868139008a538ca7587071c6a286e198846928b1271e09c813b07f60b3c47a8fab027604e438c84db1436350a422c1a717590fee09d89c70d7a124439184d9057e154404e884507f529e63c587870d550fee40e83fb1909271e09d894923ee01140558abf11d625244e3813b1ac249c48534a1b8e123eba4e3c139008a25247d1906129d641924a8c4db24c924361a2834904d523d615880510e4613648b2916306724dd42a8809d04d601c40378469068a0e6c2e3878b0d5521162e3949a813f136404f43f786020e6a165c075088e211209dc81d0c7e0fdc159813b0e460b2c90a8f28910f44a419941f983f2221a422d2cf10890f4602d94ad004a01d41e8488d88de0cda3add12924b51afe25f851b0a990f2e26a83ca85970fdc40e813b0e460acc165875b059e1afa422c36704e11d6e31f8c351d961b0c61c42cb82760fdc40e863f0e460114055883f106a4cb42b582cb0d7f1af426a8c850fae0fee3618c888113022408f88fc87ef20744a4813b02721af4053872307ee0fec26a8c2b190a0bac3618c89084a2f7c0cb900087f704e439183f7103a252435e80a709aa30ac6428af705d61b0c6448425081e2f7c0c69263206d0fde4a49062879718a42a843698c5250721b3c34529b10b2e16783fa840f02ac55f88eb1076450c28b8ac3038b2e14103934a827704ec798813b038a2114165836706062dac88243678566011405588410e4a20fc42a8835265a15ac40e863f037e0c0c1b390e70e3217b49678369079629e402d80db295a1afa1e5c19b008a02ac41d913f108620840e38a1a86cf0acc41f8855106a011416794e904da0d341e58a78859704eca7a423f842647c4054413b82760b2c11f804501562afc4758d611e5d08fe09d82cb02723c0209dc1c5008a02ac55f88eb059621146b083030a5a04ec11f80cf00c246b480e423f838a4bc431f804501560b2c55f88eb108a3584a108949214e0acc18187190bda4b3c11f813b037e2104392883f10aa20d49968367203243841b4c197027a0fdc91c821086cf07144a4804501560b2c4228abf11d63584a1090a705664bc431f8719060617b44218821107644fc967823f037e07ac87683fd20a108fe167826d06d20d14933911482774bc431f81c51292011418580ab0596211455f88eb1ac2508485382b30e324b3c18185ed0a5a20fc46b8835107644fc42188210906016ca7494ad111a23d4067802500c201d497e827101164d041cd818906ce04ec21892cd0eb63a7c4a8823f04f24a2a47ac1bf15f6499c87083fd209922361ad815d25412116165813920f11d6e3f3829929411afe43a8afa8bdb01dc9f143fd832a071a1e5c19707ed0b2ea1b81c4838f0f3c981800f02e507160e382cb1e4e071c1658139038a2524786881d0c7e0acc2f642cb838e01141658063158628ac40e8137108620fc31f88c7106a235c045828f07fa1afc3ad91ad202a53a495090e7069a066c1e5910a8eb704e483b46bf838e04e40e282cb07fa01140318a2b107e20d4045828f103a18fc2f6c7190cea0ccc19b86fd0d4a0b3c22483bf08f50ff60228063145620fc41a808b051e207431f8949215d0c863f5875a85973f5402280ab1086264c40e863f29be1ac41598fe1098630ac16790e70f821b1c38394f2838f04e40e389490596145c4ac8e531df6188478894391e150b2e09c81c7008a3b7c0558abf11d6358477341c7861601142418949038e145c03189c725e22b0c51594e329d6256447a83ad1076211435f82790536450c473888d018224342f682070c4d071e09c804501562afc47581c71f5235847ee41c7838e) (q (ReplayFast.packedGroup 6 0x51a48c882d501ae0d1c1a287a9027a2ef45df8e71069e0f3c6ff47a9868e0d146c48d8d1b2213761a783cf189d03b6a08838d06fe039c0b38ba500c20c0c97580ed1b410b163248c6a81db04f45dd8e7f068e04f45df8963068a2ef401d84b3268220cc34f932f01da0b1400a40d786e63b0a06ace6507120e342f5913903ee2de2008c5dd0386188428a80391e3e063400880d701aa2ea441d8841157e44fc47184dd0e4a23ac1a1938d0bfa1ea410a817908661fec3ee895b11fe163a8a3c3030a5a1acc38a86fea2733994a089135227236ec8a38def034a46642758340a28f368431085eb0a5e0dfc1c680e7027a059c3188bc6a27350446d086210a2a00e44ab513589624e4c74b4fed86920d2c2458feca22f122c1a4834b009e3fb21b9c5e306e522b60368f1088cb0e7c1f388ad08c933ce2f1818699c333cc1f68ce0a21731a462b83e718e92f661a3834517b62f641f38bdca1c30b84a0650cb831a412a857c4b3027541fe06d83d9293941de06d81b8a0e301742c084cf094541b62589248a0cb01546fd4d4185663502486c2b3121941862b58e36a04724fc1984ffb8c2e168c30d4fe1a42e21b27dbc663099e1ab235bc6b709393ebe26786a69f5710d48e5449d8a16133c24e4fa9a2523bea7d2cc2527662ee27d1c0db293938b63e08e2c9e7b14248d74f2f875e0a6a793c053233d3c4e0d28ef2910b22143624f118912014c4eb4f09808602ba685c6250a79337602984d124da025a667cd0b199e093c66e4f019502093c54a40f7808e06641a780f69df70b5c9b84ee7808601047fd4ee1833a0d3c89a80ae9bf70b54a55417395ca05ca6fbcdfb1bee0e6a705c52b1c15273602589cc9dbf01444864ed5857e4a4a765d3b301393b1e09291e88f9f1cf43e74ebfa01606547f84ebda68649ba74fc17d03653a46a3593ed0db53a3609281f68a6b14d461a47438f0e1e2c39b87432a01394e1278a129c9f1d048eb4915922a439a721cfad03363f1a0a0c361028138d65f48bdd0ff62fba0a0c05b028105de0b98177001e138c1664e31a1d6065482d4e2d88be0fe2711d2ad030937e61778d9987920b1a6a2d4fd04d50abe15782a30735050624b84950c7e15ac9294089808a022438f8141057e351426c8551013a47d42e393529a8b05046fc8d990a9a01140558abf11d64d2c6a28e09a4e241e26a2c6251a8a07426fcc14100ce2c147cd8df91f5a3f7c55f88eb28423f8c9438fd69bf326cc7d64d99960a0502141c283050e0e6a0a0c0890282222626a851f28b505060a08f311bf20114055883f11ae125c99680890276120c18588891b3137e67ef8141808a02ac55f88eb011201ac09d830b1bf24d2c7048045015620fc46b8497265a120c444814081070944004808301ed3826a4a836891131d8c055883f106a222441d4df9808a02ac55f88eb1fce382428a8df89c1314e430f8df99fc623f6a1c8fd687f7454c3a8408981120afc1fd88fc9a7330ac1958c7291fb04ec88d8067011234e447e813b211226cc55f88eb28424484943910e9beb4a1c88b4d39960a022609d8f3900ce022469c8063027623f48d6908891fb04ec8134089a4fe019c69c813b008a120c18580ab265a20ec41f883511ae125c3b180891e6a408c444cac300c64c941d68888811307fc09d830b1e720114055932d107e235c24b8763106a20ec2418ac300c64c941d68089111322247c640899bea37e476a4067811223f4033408980ce1934033808901ce38247988d999c123662693c4970c7e20d46934e098e3e01ac02280ab107e235c24b863f02823ca42618c2b0d6637820a0c045040e05026f0d4f31bab0c745ca4d99a20a0114515883f106a235c24b863f0e3e349e992828f29e51cae3b487d08ab7036c0cf818486f7130c2ad4369a99a3cda0a0d32d008a02ac41f88d7092e1d8c41a8ac3264a0da41d6837b0e56050248ad0ed0c4a187c838408980ce022447ec04501564cb441f856b11ae125c31f88fd057e1c7c02784db02b6527c3568023004a044c92582d327d523f6996856b008a02ac41f88d7092e18fc15f871f05ae1b6c027815b293e008c0898423021d23de11e93ae8113019c044864d89aa453a31ac4d50a3a18a496f40898c9a3f5c7ef932d008a02ac41f88d7092e1d8c55f88eb106a039c7718fad0986508431a93790b2e01840448c808c9b3f5c7ef8ee3265a15ac0ab84c30ab601140558abf11d618d67f1851526b2187c7f3455b8c5650721fbc2fd0dfd019e47a806684830afc1fb406780ce34e447e813b06160114561932d090628ac41d8063049220fc41a932511ae125c1d687630482205c2ad88431042039c2b983ad048223dc48a888b0c9a0a6c31a827905910da65158045040e3b52033cd3900ce0da447ec13b1e710da6391813b008a2b0c5158063026e20ec41f932d228620d446b856b264a125c31f927f11fa48bc26a912106d2443a47ec28f1b31019e69c80e7027601146938dd51e6a3c24055851712b220ec41f932d0c42450c46b8f3d00ce125c3b188fd1e5a130c2cb8c809bab039c09d80451456018c41d883f2286235c24b8dd5245e081c88f94392211375671690cb1c623b52693c13b1e72039c09d8045090628ac0318d27259a446c0ff8ec71da9349e0228a2b15864cb42b58abf11d620ec8a1813700c6) (ReplayFast.packedGroup 6 0xc242c28ddc982336841bf838b001a0c2c3ea82c31822391a61fcdc9267a1c3417a92e498230a546054b9d896636e229cc00d01aa1f5429c830b07120dfc23b838b05862e7470d8e39052a304c607c46121d92e7600680d50faa14e41bf838b06160b0c1a38345173a116c7098295181e0f9c6084b9d801a03543ea853906160e241bf847707160b0c5ce8c128a730c2c1c4837f08ee0e2c161874d0e7e0d146c58d8d1b22116c6148539147231dc36a866898030e241bf8347068a11fc2134b9d852a391a3eac00d06160e241bf8b9d08ee03543a4873f232a300470e87d51cdd30068ca800d061614bc1c5838900ca0c2405080571802275c006830b232a14bc032806107120dfc5ce8477187e12cc6c58d911b0a116c5fb4c3f801a0c2c297806507120dfc23b8d53068e0d1461e8c3f18820f9c73e931f1b99354e185838906fe11dc3a4873f05ea371c3ea8dcc98030034185838906fe2e7423b848b068e0d144c38981131a0f9c7384b9d80ae0d141a482db04d609cc006865d0d321a541f28249068a2e745fac70d1d892e766568a1318b903561a4834500b22e7406a82db0cc609ca06ac00d06162e7409f838b07120e3406a806d061237140f98c011c2637246ff82f503822fd2600cb9d01aa0ca460082e11aa63a926e2c1a90fb9354e006813f00da0ca40308dd30a2e0bd44ae8d35a27640225ddc95d1bb10356713813f001a0c2c5ce80d517760dfc1c582c31b4200341c6837f173a03540b38295176e04f46f74cb9827a2eda5ddc38d06fe059c0068e131bca363409e8bbb00f238f25ddc30b07160e246e4830905ea2eea06ac1b101a93006006830b173a0e2c1bf86ed1c8e06c467982c3071a0dfc0b38e271bde368409e8cb8973b2e7473b4bf785ea31025ced18d001a389c185838906fe11dc3a4873f0fab116c3ea8a39868e0d144b5cc5118c60fb463e46659b2e0a5471e458585ea303229ccc13049e314206ac5812079019e6c48d87079e0d3c6a9400d9cca0354713806700190ca60508d34827f0284244805913ad00360068dd881af160471b400d87120e34006816903e616140c681c10a2e02b441d8abf228644fc58b88eb018200240ba85d701ae04fc29c80890c3a0ca473f8b2d1d0d0ca651c8e96827f1614006818d015a035c28b81c11076450c0608061162e0e241c6816903e6029c09f8053027e014402784b10e9a1cfc334866517e62f4460083290366300c21287a90d86301a332c74d0e7e04fc028866909620d145fb8c0117e2093c3324831a4e239fa3d4cea526f23b42332ce3d26f2393209fc96d12d6275a06bc00d038216140c6883b0a2e450c0608061162e4f943d48d96801b383400685850fba0624332883b22863684031813f27c900362c2800d1076035c3ee8665831202b206bd2dd1bfe035c1678a411c0500368a18517001a04fc060400d9d2e3b14006851707120e341a3834b1c1a4a1c0fd81870bae2e722c2cdbb19e616148a186650a2e3684031813f170916166dd86651062214c6e28bbf031238346d081a50352018c6f78e770b0a04f401d84b109663a0c71b8a610ad6391c1a780fe9b8b36ec679c0a119e534760798c5e98d70b540db46659b760e241c6816903e61994050851718d6450c93a8d1c9a6b01347f64c6b814220c46358d1d9b4233ce0268fed1d2d31ae031813d24ee49e49a084b10ad638dc74146659d8a07043a4873f068e0d14635804d17f22fdc6f78dfb0faa199473b4c6b9bde36840e08517170a450c474890d1ac23b32486c4b325363a0a332c3ed180d03ae16880571219019e71380d51cca03ac03386651b7528e60398f11097628e2332c18d1bb207049f2866518d63682332c037008a010c7418e4705a61992635c18d015220ec58b8ec3250e3a5a033c0eb1cca389c06a80671c1a06fc1a3834b030e178c120cdd903923b0a033cdbb0482019a5dfce0d0fbb0e241c68347069605fc9568340848337644d9883b2286145c060806125063a5a103c2d301ad019e0338def040e41b474142078966368410382411c0d081e05291171d2d019e03382071b423a0c9268dee8ccb0d241a2866504e5081e0448dba80cf1f7401f8067040e36ea3eecdd900c636ec74187dd1bdd019e6e280671b5903ae06a8e271cca0b649868bbf18d6368467980eb24ee3762075d30d1b421af409e803f1bb2145c03180eb027e404a679ccf3281a34746f781a51c193476679940d07120e341a3816903e637bc0d88dd91cee07041e78d1c99e701546f74c6b977e4c342598da0977f3a0c2b7c2d90d6641d209fd22f037e0d1c1a58e0d19e63b0a075c03f0966120c031884910961a7c41a930f092e4d04992856f01d604fc96b4a758d7a1d3439f834504920d3c32486691a69258e261807e92b70d241a28a74906712cc04440d785623b7a06ace2701aa035c76189331d2d1f7602e8345069600e42c08113022a04dc0c491a481db39fc2598d9681af035c0768e648f53462c6d240ed81da3b14162d1b31d2d03b6a088e831b4242bc6dd40d781aa39941a38ba5002e03b43d480d71bde49f46fd8e771d8a0b141e78e0c858b1d3439f8347184e0b443348e83058a391a3d4c0ed01aa1ea4732919105aa1434923944e8f530d1c1b98f131be503b673280d506064baca08837f071a0d1c073816701da)))) (q (q (ReplayFast.packedGroup 6 0xd2c99888eb15de05b47064b0980be0acc4ad4aef957e145c05580ad000e06245d8416d957e02ac003816c95af035456b87091d992b5e02194e31bb12b1e03c8527095505d64318174858b14348cd40d581aa0b147414a9d868a0d2c4ed47d585de10a628b8b6c858b3b143ea8a9d08520b140444a9d801a12cc5828da088532a745638dbb001a483c0d581af08512b1e0068dbb0342483a4b0c4b312c24d6226ec5e3068e0d2c26e4a9d868a28e616982b30cba09b24d5c4c3135527ce1a2834b00aa2a724d5c6750d55253e1a2834b00aa4fda48dc50f233522b601f80491b0d22a60d793888fab3b1474b85250d660e2c1c4871116111ea614a91868e9f028c1a4834b09164f22373d2711d2d19968cd80b5034210a67238e0d1cee10a46f74659a8220192213c347068a0b54213460b98d2315c1f68ca48b0b068490d453f98ca314c1f38c7287fb142c1fe4533899e2c6a06ac0d51d8a142c32d916887fb196c32c40d581aa0ff46ec442788e6109a1fec0d507fa14cc00b88d11d4914ce00b800d0a660bbc17a853f0e3e0b5c985453f91a23972299c50b00be014c00b838b07120dfc1a2865b11a2450416b82c30612303461e8c47049e38f2289c2d720e913760ec81868107002c04143fd9d8a1d2435987110d9a429424e40d580a603546d3805300be363402c8d83002e00dc02e8d87174a142c11e83fd05c6364494f8ee087fb1acc02c80531b06017c6c6800d002e01746c38ba51b1e0dfc1c582c3068a0ff46c4849b0322196c38886cd084a36a43878cce8937142c96543fd868e0d2c0ea81a302fd035606a805d002e23446f440d581aa01641fe8dba88530d1c1a284dc87fb0fac1fe849d099e126c1bf80530716017c161850b00b2006400b800d0e921d3c1a3834b0852144c35987110a5a45048f086cd05c617a421281d502fd144e006862b14b2078430a86f50dde3eba214c74f071a16842d38a590d521bac35643fd86fe014c1c5805f07d60b0c01b80ab157e23ac25b935f284e005c24d85a707fa145435687070a7a187c76643fda6f23b0a1f5c0171749083632d8fae81ab005c06a8ba51cd9035602f8e5100b2370496e884313760a5400b80d50e1e3b4a06ac00d062e3a941778b6b096e06fc0ea87a917163842006c52f07160e241bf838d001a0c2c1f587d50146019406a8e2f1d12122444d8da7041a275c02f805d1ca20b0c6fb8167052a32e2106c3eb01aa1f5403c8ea481ab003418583eb0a5e1f540328349068a1c3406a820d113638ec02883fd1086264c15c949887fb1f5410680d5001a0c2c1f5852f00ca226c71d90b709f238742c280ad262606241a08e04841b00342c2830b07d614bc3ea8065068a0d2c10688eb157e02b495b8a2b015606246c38d93006e083e2c08114841b0034185852f01aa161438683eb0faa01941fe853f0a7614cc28a8e970a26137c0518389071a122c03c92eb13c2275c1778037015627cc421899313761b149e88319062e1d742148665095e22a437385030c1638ac0fb85b3041e08340be8bb491530d1c1a28c6d18ba32ac1f38351126e227648d88a88ccb0d1c1a286eb0dea31b462e8cb107ce28e2214c079129e12aa1fed1350fa9035644e87d5001a035497582490b0a4b7442189bb0e1a387c332831b08c23aaa06ac89d001a161496e8abf11d620ec89f88431042264c124870d06160fac29787d500ca03541c4837f068e0d14036889b1c3a05e4743852b019e06fc0f58e0505ce46ac1fe87bf085239ba44ec58525ba210c41094a29137028c45647d59bb2003417a800d07d62fd43ea889b113a2afc006830b07160e24184837f08fe31044d58ac69137226c8a1889d157e03546d78b671b8d26ae06a800d08c208340568dc28fab0034185838b07120c246248319062e0a3c56387d5001a0c2c1f580d507160e241848c2305ce0d241a28daf1c5e371c71986b10a2e203c4d58c4b006e1a441384ac787d6003456b84611c5e2b1c6e34ad787d600347698ddf158f145ca24853c94734bbc1a843eb8e223a5c7138a3907d62afc4758ad70a261acc5638b8e95af14f43128ecc947300343878ecc87d716141f58a3900192b1e06a8dbb001a389c1778ecd294e227455f83eb14730c2c05692dd0312391c16e8c008fab529c76646cd8a16196c36c4315a56a0c521f5c00d06160e241bf84771c4e03541c587d505c639dc22d8ac707d60c2451c86cd0da62e521f5c48b07120dfc23b898905c60d1c1a2807913ae016c51c8c5118c6278436b83eb24223a7c5ec4ac7801a389c22d80d5068e36cc0cd80ad157e23ac5778ac715ae318ca1083cf1d3a0dcc7034aef86160e2c1c4830917ee374a56bc4b1163603b2563c00d1c4e116c1a48347068a014485b8ac715de0fb459586d525111f560068e270faa0c2c1c4837f08ee303c61447d5801a389c185838906fe11dc22d8c288b0b03546dd442988fe10a229cc2dd0cba2b5a06accf301aa0034185852f0faa14e460882e10b0a36346c98da700ca1c346c2890d85ea3d2a2c2c00d01aa1f5429c8c1105c20c2c29785851c7639442598065187d161606a87d5001a14e460882e106fe0e2c18582c3071a0a542c28e1d1cfe130c60a8c77121a059a63bc34506962edc09e8de700aa06c40864585847a0a54185852f07160e24259806522e6) (ReplayFast.packedGroup 6 0x2934760817f22ae24440b3846d25a2468c5ea8e2321b619e40448f748cf3436c33c8c950e46439a64ac4b31e35300661c83ef184d248649090e68c7b44a43564245848a1de4a018c012766042425181050ede1dd439b88dd068a1ab419391290db602cc2248e7917ce18f2154c2a903f13006122876f1801311e11381670562455c52682d1037909161db836d02ae0912600c2b30d5a1aac1328b8fa4de0cca48acca7192a17d45ff47c3a1d63004873420384063d7448a8921032a1f0c81546738cba1ab2122d2a126b611141db89a3048a1ab413283328c7b1f5c87e863d21b61f0487d463d9a26345c3f98d1a89eb311c27a88050fda342227acd171016341a122c8dd12fa4d6c1db836d089211149508b8f1cf21e9c08089a3280616d42e38cc10c2a09141698332848b11241c983450fae424c27984f52526091432a863d0ce64432849c44508920e4c1a290930e012e3e1db897d13462e3c956c4e720bd4a861db82b313454a7e8198a89030a33fc94cc4f316513afe2238ebea52715a43de8750a5171e242248366a5132004891526f888a1e2c14483669d7f33fc0f94e79888e11b4a058a889c531cdc0ab836c9c47388c7a781931ead388e0ce8ebe9a5f1fac6974ceb86da1cf40724ce799c6339c3fa8cea99ff388c0bf4cfb850a0a2c93248dd888623749ad4ccb9b7a39e40cd8e2891bb0884113926f088623745d6848091bb13cc27c88dc9987110c1ef4cc19982330c67d85f51a11330e2f985f119fd33066618cc10bde332a17dc07705f62442937c3b708860db439c83dea4d701dc4884a4b875e292a12dc25b28d54996084943ca0c312c4830526180ae4c52698c1611a61496e0b09292a2b302848ac525382c201cc2629316a49b1aec28148dd89d623726e8c1c91ba149168a2922e907b011441e922ea487287497052398d660c0c8a3868111861c048a586d8a2ef14848bb52218a2e512498c481d8572207290ac6491abd45e6051852d22f1483e265850522cd47d620e87d6a3e700f404351d790c6224c0e34ae5879e15b411e8ae526051b26284851f235d17de358823d0d9217dc1664e61809639824eac7390e8a19a231dc033048e1d2c3a2863b13a944d60d8913491bb12041ef80db0bce23728d6c38f07020b0a8c5c50909aa4d521bdc5970a46055c31582990986462c1bd8feb0ba6160c339879d0ea248c42f094faa34b063458b883b26c1467e0e1818d23e64d828b4c44708f144f68f1913d19192cb62f18b2c932f18ac2f18996a2cb14142649354a2b30164717850d0a524562628c50718a1458e04e809900e249b28acc48925324972717c4ed1c5d44e61838910a26b143c17094189fc3264c9354793824207347f08792a1cb111c11281fa9af313cc27a87bc9aef35946bc8d771acd2146a108851245d41fe917885102f112ee02984bb00e6026a836c19720150a8628482a09acb1f646b24c518a3e31422f6c2a70bd940f638b9214a01b19849c24ac595262b12213c1af084d3fb6284942a889b036c2264ee7832e389a4adc05f12b50d563b3835492970114773489b9136252a7d7c06f292134f62958d3c86f30b4c1bc4e21801a388275cc0d51d710936023824c91bb029493042578096095a024c04911b93e363d985029eab1c8c1e54f4b90922afc96e4f138a3a18a49b24f11a3e24bfa4fcc0530cc60ae4251826d280627e2770c4c504153b7e28b8063258e4d62769c5f121d12ec63168bb09da3032c916916c9d3f06fc0e5861721d13a2603991509cfb058473bc4db28e939be1478061278139b62698a609ca300f414a808a9c770a549934e398a764afc9124e3391a21c644de8017172a38be35d925c9c5706ac8194e1d8966386e28b870d1c23512429d4e058e1a538a443cba500ea0c0c38c906f110d380e857806487fb234400b83fc9bff13648b34dfb943a0c226fbc675242237ce37d8a1d154137a626a91669bcf135c8a74acd80ba2b326a9c5051aa53736265858a9b83006c80646c3986a30e43618c329b4f054c0d6822e9b17006c01180989b13009400e80989aff111422882369afb35dc6bc8d699aee35f26b2cd691af235dc6b24d698fe61fec3f68d689afb201c6bf4d77901a1fdc6bb4d658fe61fac6b24d77900635f26afc04521ca12622c2c50f0b090c5617a831512b92b362648acc9aa713249da4acd8b022b3268ac5e720fd33ce2d085ce999f00ec7c64cb98c6e44aa655c2f5256131de2f180a50916512a631c5d728e5314e230904098a31c4c2a749b783524eda4a3c11b136e251a624c35124420a721aac3a301e60d5248cc7830c662462623cd151a221fd46814c3f987e311c6ad87fb1aed311e3fc88111ad530fe406880b0fe6357a093c125024e032261ec7eb18f930465a08ca68d6b1ad431e4c0da8462122600c70921d92fde8c4845101912fd602892430135181630286010a052f660d5921a958b149c5624bb18a125052096c565025a03925c7c05725b12d9e290854e9637018ca0d43119836304c1888c0c95df112422187bc95af2b5c00680d502722bbc5848b1b1b2600e441e8b09001a035409c8b1b01da364c28b874907122db417787190cea50e41ee86fc963712c47aa800c95df003406a81391612373a56bcad7001a035409c8dd915de03543848e5516123a2a577c0d50a2e)) (q (ReplayFast.packedGroup 6 0x9e414e4aab875e4d22466c3b7119a38649f692130fad23360a98105088e4a2c048847d044e08b41db815727660db402b876f016a09945f28bed119a2a8e40087ef1a31233637091228f27341c66485f31a35024e08284470122237404984fd0f25024e08284470122237404984eb0f271e4c0c140938122024c3c9c22708f9024e0488915020a111c0a9928b01261b865f28bd10be62fba049c09311ba0414223818302fe0edca05836d0ef21dbca0180e30bce0e4c1a293b3268a24fc97b815317ce2fac5f28bed10024402218cd0519c634240b4c791119a10f2049c8dd020a111c1db940b06da1de43b78753276624fc0b48153251602442d980930dc2097423e8447086207fc1168cc117d62f945f18bd117da2f4c40083af0f25024e46e8105088e05fc2d983b728160db43b7801b127e054c945809101262a8c0b34093876e502c1b6877902fe006c04980b505d23002551c447045a02d45f28bed05d2331a0a9c09102a62456116847c8f4746b435646798a1e1b620a9c09102a611f227ad0eb2112063c82d4477a23236e489042a380163bd20cec6212441054e0c48105088e0e4c0a9928b01222374a0183b7068a055c9d9836d0ef211dc0bf8183249e4bdc00d802309e613ac8e080b5054613d42a585b3040643a47c7819d204913d633c901f204a3e6c27a90288cf31e8ca76819d0cf11e8e7c78f931ef23e2c101861f0b66320a33cd0ed21d2439c27ac61f05ea311223bc1890cf24ecc3d184ad2426498402b80b50166139c2748259118600d4030826508ee13d4551891515563f1a551d31d20a52456132891520b6416482e89a38c3e488248ac26509d6139c0c990ed21d23a7c30f8bfe89eb3fc480f90251f36409c2ee85171fd111de85c9007032640ea151d0b9200e06747b8426589ce13ac30b4203922a080c60485ef17f9096e55190e8848743b4874861f21cd080e2f885f3193504161db80910209054e04883b7088a041623b8e2906cd02461db820304ca13d427784e90f461724048825b1576268c1c7810519f64eca082c9a304ee13d4101810504ca1e8c04885c909d213bc0a9830b076e092412182a324ca00d41b682630ea6332a4d1c4f5040602442e484e909de0c2ca018bd706560cb44d182491a25268e1db93b31346499439d824697af4a2c95684f495770c94191926f0d49258e11082fb888e07da048c4f509da139c048832526523332048c203020a024412482fb0b92054c185940317ad02469d9815715760edc4d18737199a080c04884f509ce1e9c4618962999b1114143836685f7080c27a8105076e0cb419382fb05663a4426784d50a211e8e1db810119d51c761108ebe89eb13d4195871d1c96492c3d1810502a6080c2e287a70b66055c9ad844919ae334c663c61519824a2466a478f8fd6342227ac7a328060edc38e946b1d46392c92581051e36054c10184b10f4e17142d9815726b6112422284f5198218543c78b6b22291e3e66086151f2a0224880471d85661e8c0ab871d2806054c0828249198e1e3c1858bd6998f1e8c08281530406500c1db85c919f2331c3b18d0d25223352663c10502a6080c2e485c51a0a16cc67e8ccd251634642f7940319f2039c67d844726ba331a67dc15726b533360ab8abb871e4d6a3d1c10502a60c2ca0183b7068a4ecc1b682490e6e1d4c3b78abb02ce11b496882af04ee1e8c665ccd51c82333255dc4db040504161328227020a06da132c8dd04ca04143d3940a84cb080c1db82651c451e8e124830b063e2f5a132c3b706da1de43b787390e6e24fc9d98153040623741a2822d08da088411382af25ee0f7460085b30656330427a912282a709940c4820311ba2aec3d186930f4e0bec0a98c01a81605fc76093b285f740cc05981092765054e1db88dd0f461e9c101871f04ca04dc54484ad08da054c3eb82fb18023dd217dc7d718020bea5c7c24304dd1e8e55d818911ba0edc3d1877928d619741b68663171e0e4c3d3935b281640cc6de8e85027238c25c7c3b715761e8c3bc836d28d60404132818911ba0edc1a28333088a0d9c0ab929e957709940c488dd076e0d1415993b31346042439b80b31cf244a23d1c2030f46172435247a3971e09960c482650f4640cc0ab93b28f47237418f832b04ca11b411087a302ae12b217dc4b115763c7417d803915863f1a3d1c18903064bdc27984fd15421c02132c18904062374a0183b7199613ac3d1818502024ecc0b3903304ca0b4c26b898f0a211e8e66584ed09d2139c19583271a7206241db8345151240cc9d9946b24964b3c3528cfb0f45332e0c48ccb15123c6e81991992765332e10183b71996388e26d81669997062446e83b7068a04048cc8e791996311c1b34d39814a028454481570cf3029405084ad9c46402c81f81911ee9091682990e7032a3e2a101c3b70cf20db40ad815711ba09141958325076e19e44d1897d206609241b6832d0616500c22b87230f4e4d6ca0584491a2616d42e386910d0a185430c8a4d095a2f546188bf3040634e2689cc0b184630dc6898c2c97af2f4c5f08bd717d6344e13c8f2f075e1d649b34c958f0e1e2c3544679848a1cdc3bc867902120cac08280b311ba1e9ca05815715122f52623d40b030a088494c8ebe8cf30cb4192832b11ba500c1db83452766311c3d386192066) (q (ReplayFast.packedGroup 6 0x1d6456e8626805b024c0488413082a0edc016939701660424778402d812208840b485350126055c01685a9082e104c1ff841508d64f6c1f28153039a09a661c871d186d07360ff899f20ba4bdc0c18aa10881054e0a988cd17d900b6049815727b6024411081ff02d214d4209841507fe105c1f28bd5005a31a46378c6717f2242c2f8899f20ba4bdc891402d805a2fc46028c0711ba0ebc3c8402d82d610ec13481cd005a3292134cc99005b1e940b583d5117a485c0168ca3194a30641d787550f2900b621d81cd182e325c64c83af100200b202bc16100ad054e5f08bd317da054c5f58bdb28124f7c5554101808a1b3c24c4057924e024447f836110ba024c209841507fe015c0808447089211141348023117509a602b826901321a042c6818309e613f43824101876e04040488415082623fc02b892706c20ffc2c68cff0046534a497c48d0912161a493c091082610545ea4101a822040423f48ff81260edc0ad8ef085031ef44924169812605a49ed815b012605a41db8261045a2ca415583b702d20d14048809304c208b4594846905020c8c34a928b0df923ce3f58c20917705fc2c6486d927621aa0b4c091082610540b48bd488ef1114192847e82d302442098417187205a429a8091082630da0b4c09108260ffc61381690122104c60587a50ebe02441f2847707aa22f490b886b875e1e5223bc09108260f944358477187521ae0488413076e21ac5f941698b7614d4048841307fe34a46a58d3b075e1e944368d4d0fd605a2436c5bb01220ffc2098d3b067e14d46a5877f07ca0edc94585af10d609dc6a48d1f08760f54090938682d316ec04883ff082634ec29a8d4b0eaa189c0b4895290d71124116860715460f744b18d1502cd2176049815b27b51e463aa87912811214e384907e904b41e48658f828b1b24d47ab8f4f03163d8229ac5c70126172434880910826105c2a88c39186230d429a8805223910f638587092199024e04985c10879073609085f1039a21b443588ff1176163439683d4854b0144152443d8122104c61b8c33082e30e404983ff07ca10f23efd14310a5015e02b80b2887b16ec21e471d900230c2371c04d016515c642e826488ef1d7c3d283af0fd64f82082d011032e41ca080c447088a0412049c6e30202024c048841307fe105c1f283b7045a30dc6158c33187230b43ab849308ee1fac3ff8c3b186a16bc8f38c2f065a155c6058571075e260c49e87948dc70404048841307fe105c1f28c37186630e421ecc3110022e3c9ef86e284070ac4504410181260244209841507fe0edc3c3876f0202080c0b3836f044211ac30c8367054e3b040bf843c8aef409ca02905a887b30ac6198c2717aa30b45f9849302d64112101c091082e024c2da87df08260ffc073810906c2128c6158c2f186630e46138c2d0f0a155c3ae833f0f4a124c2bb909b21f623cc321892e8203024c3b7809108260edc0ad8a1906dd024e2e480930b66171426d809108e60edc0b381010826105423483ff082e0f941a2843d072e311c101871d03ee14ac5034753871e11fa049c09107ca105c1ff84130b8a16cc049843da51630bc61c8c2718622f5c5c78c3b129a17bc21e4093876e0e3c049847e88ef30e461b8b8f0eba2b72049c4d50125080e6178c39184e30dc6168c3117e61e94400913327f6249a049c091082a104c2e285b317ce08840b08157076e1f7c258838f08ee024c2948203060a49aa049c3b70122105420987df096217142d98be7082e0e3c110815708ee05840ff8397104a080c2f586150c261ed42ef834501260d8ca46409386de1d4c61c8c37186220040494203871e12c41db813717fa080c1ee873906de0a9c33b82b7149a468a5fecf371f1e44648918fe300721c3c5f14477a72e3bcc05c836f09ce13ac28487390c260f7410190f908ee42c25f3c09109621f7c209841517ce424486a84cf22fa42f25f3cbe701220edc1b08e228177142405d4be789621f7c09b816102ae435c26a90d51e32401c866803b0e12133c85e80651f862f8e28b8e3897af20043f78d50888330e461b8c3b17e630c43f58440971f30e46138c370eaa5022551c44715464392594d1ad08fd0a961528b8e9547504423f4a1985722826526915090bb21743184a07872e2ca24cfcf93032240a2485cc71100231a246ecbff1002301a466cbe5105320045f5482580ee03223efc091082e104c38886da8f2712cc48344418f4217cc22087de87ab10ec1ea4791a7fa254a313c3ef2811024e3c8890b0c4d02460488093076e464a3c7ca19133e00d2370ca07141200d2218c4f1277505a690b93fe812702440498bd7127d054e5f0875917d5041603689108127024c466882902a60414223928b11ba500c1db8be725222ff45f1843119ca33146878cf71a1a34042f9882502d110c65f18bfd012623344148153020a111c94588dd28061b842188ce70f262a8c3c78d048863500c0a98093119a20a45f184310dc31d5c3b18cf88863500c46e928b020a111c0a98093119a20a45fe8be308622f6c3708beb02d22fba218ccf50ec61b8421847939a361e4c68381691a2d2f8e1db809117c52ff6048891482d31fd40b44be782a6024c466882917a92f8e3b7836d17af055c23e48258eb21d7c68b443d904a10f2414c22710512aee902829d875e) (ReplayFast.packedGroup 6 0x108c8f74427882a4fba0a7c02d077a053c8f3439f8ede2d5a1a5c76f07720dba099c13326710d2620b84788287047c2ab80f30b1e477c0a143478ebe1f4c455882b11f225542b9872d0f890cee15f93b084cf043c0898361037103b6076807100de5312076c09701320ab489340eb841e3a0c033c0eb00ce035475740eb8a3e13540338e6528b63b12033c0671cca1b2473280eb027636ea075ce97096203ac35e820f1cca1d3439f8349068a03b433482b304d6005c90f40ed81d639941a2936b1c8e192461940eb80ce04fc7dd820f0e9a1cfc35e80eb0cd2099c6dd820b1b42389c74b874f1bb2018c41e94391d8503ae74b80671cca04fc35f84ed1baa40f4033ceaf00ce399400681391b75019e73280eb1c8e399400684270d62082c4a788ad027e192411e80671b2212cc583889122e61c24177828f14aa0cda033c6491cca0034075820f0e9a1cfc35e8669129e082c09f823f096212cc0768d8700ce29d490f8de10342005c27680b4847f08f432486b122f639848ba88d907da51da033c347068a019a105c20b027e0f2c11f8926841708fc10543298ad6357a11fcb051cc9082e10592711d39082e006820b047e0cec732423f9b6e0ca4747420b801a082c9388e8e8417082c732820f1062135c1a582ef047d0d2ea1584ed0a3e04fc3a4838928e108fea1584ef229e147c1a58347071a50441c481fb027e2bdc0c38551014e3a5c5189117073e16340da823f1b910e7e053838d071207ec03984a9222e16bc2c681b5013a08fc14789cd1bb9082e1c68e6528220e240fd813f068e0d2c7108dc71c3e0ca403984c11b5e2bdc0c3820b1bfa15546f1433b89ae3fb46dd420f9cca083c2668241960a249a11fc1c917a1083e7328665027e083c282823f04822c24265890b1bca45ac99e8665027e14148b58dc911ba04fc7738e13015220ec8a1922f07a63932120cacd041d08fe6d0820f027e23747138e650cca083c19d8439073e090411f4439831206345df4241827e083c73284cb0a0a18742a484f709120cec1c5838d0a3601fc4eb805d06960d1c1c48665073e07ec27981871d8637646f7913d1c1908fe021823f027a2b346f7423f848208fa1cfc4cb0a0a0e7a1e9c51d156d0e7e28e813f156d0cee282813f11fd083e7328b09041e0cec9d58e3c86773994332820f1d5e2c24485800d01aa15d426e93ab1cca00340ff80d5027e0cec1a28d81047a02ac358884310762084804930305de10e41e783d3290239c474e84730e520cdc4c58487090a25fc147839f08c644dc4678647119115d61a3834b0aea0754279817f1186062417780af296e210a26ec0d50156210c410900905de4bac703420f9cca249c1078eaf09ba199409f834706962b5c485895b015220ec8a18da11bb23a5c4a6851716da06fc177818709fa2e524adc347069606240bf81bf1b4225367238dd91d864b74494d1451635083e73286651d5e24a40c48345069638340c88def00ba083a494ce650cca2b5c48580a910763a5ca1c8dd91d862c5c7064927801a3aba485c03900863632483c23d2a0515d61a3834b0ae923fe264916a8ccb19946dd86c91d5d237631784c90aa1225693b906124f119960068dbb00b2143421380eb0cc9208e069816f847a208c0a9881b10922254060816f260523366b28d7d1ad922ee11280c8917312f456348a1988a312c3fa8c4c8dcf16a424f462780c64f0229ac45d0631119e8ae88b912b911064da83b78fee26b2172c1af1de504fe38387190e221c5c37382e51d720edc29a84411cca04fc24888a108ce376209fc7070e321c4438b8eb90dce0b941db85350882189c09f88a1a87203b209fc38b071a04fa313c7190a6a39941c5838d0c4e04fc6e746278e221c5c75c870708cf145c708413f827e50e403f44418882119c45d85151142187c31348a19bbe22846d448bb9bb6369428b88a1a892520a313d2211bb1119e24183470696435c6e58d8f1cd6145c03184b30d62187c95392c51dbe318c70044418e920e241ee873f07160dfc1c68627027e018403f85250cea12e471b8a611ff224ac2d3942d058618fc3e683090e0a1abc362891f1252450c45088bb1cca00340ff846708820a549e28d8488834f142204467862e0c6c51d843508ba119c4048d2a9177435c72a8da910bb00f43c8c29525811c7614a86cf8a2e4f0227fc5150c3e14f427f85fa8c4f39646e78e8b13463a1a29ac00d0e221c5c38c806504d250dc73f42699de64644a188268876f1c5c75742e59d720b9475783b71b8636c46d68d830a2e018c9e2914311d214f430f8dbf287236ca1dbc3b721ae372c6c78e5d0a2e28ac01c886f157e12c44758ff90a7a165c30f8ec2876f0edc6cb80390be2374a220cdcf12b637221dbc535076e234403086270d9e145428b84408d9f28ac41d91431775189e6c2851705ea25746558849000a508a29ac0450a6a36142f8c517195514d602284b3120e538c28a8441a872376a1dbcdcf1b26145c01c8caa85cb50dc74b4269835e0b920e6cc5f07ce31c20b8c60f08aa04c41ee87470b4105a6468801709723fe427686bb093e12842af8b2682a7224c11e8f5f02170054084c1712605024e03192ec8123182455040578e462802016c0910826105402b83b7005a059c08581690a6a0ffc20b8c2d17aa30e46138c3704d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a74533830d1842341c663848f091a1a1434d8b77166a1e0c68985c10eda27648de811b010a2be421bc33f160d10d668d89031842201c247848d18ce2af452385b90b5a10d45ac8b690f0a34a45c686990ed629cc2e391bd074e09e418689e31606081419f83e9086e232a694cc21100e31ac2498d1f8b862cfa68dc9031a33170c4c885b918d6265424986911341345e22a912e9a2731ac6108d07169e1a442498b749a1f31ac34c869d1a1b2e342498b5895ab2b5407a8b4e965f2d6407a8ade9633331c5978b2b0fde2c62684d3f50229341e6838ba310222e0a683c80710122dea1a5c34b276e0e7a680c77519352ece27c8031030a33440c04bab9756200c3fb8bb299ff1e243d5813f12493126a2f87e884e700cc00f8c4904e533f634e82709207240c6104cfb804e13c437791888cd3123c244876b0cd133e624784890cd21a64a3f4cf78ed246e24b9c78909f200cc01384f10062184c09a91d3073644a44b94cf58eda24ba5bfcc21003e00c40868115045a17045bf4ceb883625da674c41722fd339e27d84f11437111450d4ce589aa0f4a671c1a5034e11ec9eb84431c493386274801f016908060b582012061335e195897699ab13a400f8c2d016e334e195847c99a3181c3f44ccd803e00c408685bb0229332e7808a529177009c27888ba99931dcc2c34c4b98962d12663ccc717661ff45c14cc790121fc45c34903900626b23abc01f004e46ea325c7570c66240c3254cc587624b6a5d5cbaf0fe22eaa660d0bd05ea3f32655c3832325326e3c487ab1249325e27d84f119072f9c1dd84770e0931c65a18b450fd62d22624c69904d52bbe27d84f9077e2bbc23d4b9f989226a25bfcb9f16fe2e0c3ff8b7a973f2e7c5d1880b17552e7e4028801173d31be59a8b45100a2cfa635c489091643ba633cc670ff6201c5d94c67974e1fc45d14c638e3e26a2626c7fb1369312e04289e8989326b43ff89b0988f475c4244c458066007c01380311335301e27c8c06986713a400f80b7016a49f49ea4c2f89d2007c05b4c2d89d2007c05b8419016925f627d84e905ae25f2439d2d110e5308e0b084db262d30862459110983314ac05185e12499305e12c826300691cc61c28730981333841f383f319d1301e0188181081a061a0d1c1a3180b076497b4bd783a6037a547ca8f17ae066c0cc8f4e980330d4605830f18452ff692289b28a3b14742a8854f0b6238525fcc4b91ff1121e1e0848697e703cc59e4bf18f5610748524be787760cb48f34be1882e0ecc19291fc951f2a3c7b04bdb87020e0c1bf8387070a46725ebcbd720da3dd25ebca8f1eb52f463038630977f111c22288c297771d643ca4437823610dc8e54b8f888a0c8c23f48cf8646233a57fc11f24311b5636a8afe97170eec193847896db3fc40c88f5696af49440674b3d87464fc2594c0f124011d963b2824f18912c261d9841308f10a2637d82890e012c1e21a8279074e490256ec6b30e221bea56bc5d50b9a1e646ab4ac7826e2a9a164c45b03364612002c2f519561ac40028001059244ec4ae4ac580964af2561c04b291d2ade26b862f0e2e1542555c3b1128d2a8e8868b8b202d29d63c68e5e8a9713cc275854a94c3210c96e448784fe121a52ac51728a928c66b78d711006356250cd30725b9282628a861f128b02ac4a293189403496c2bbc1db28ad06460c885771df249c482547d585ea461a35bc78d0f16129a2bbc1910aee414c0cb90310c131c5c7dd45778aee029c07384ad0c120b5c0c88e0f1c1a1f540c88041032e40c405380e7095a15dc304904b0d6e12cc5008fa10a2e2f8c0789300940312cc50c46b785ae383438386b7208a12cc0448a4915891ade16b8e0f1c1a1ada3eac6b7208918260c8904b0322065c818903b140218247d08a090fa92806387905c8fab06443ea879320891f560c887d50aed18262bb81910c1241143eac3fd2095182602084b30c1115de0c880a701ce01042bb8a01208a28c4258904b0faa40ec2f893931f411f56055883b2286383c70694371c661f547d04a318322029c073857714621c2482e4a31832201040cb90311432538c7d04a1990de412c504c51526f64162500c52f0966380c8578fa11c0a40ea4e6c385070207ea3e9c0f50fa5267e0d893b693170ecc1dd827092fb1b7c3e487cb1249258e259803f2545256e3ba836c8ddb06a416a86ec92ab111c0fd494f91ae23b446d883911a6450c668494d8bc60602411c0471045080e15882031b120274135877912f9249e38c82bf162203b2485c5050e4623fa47cc073098e026a46ed3a523e51826304930f01e22b0a304c0630a2e00fc25994248ac7158c30485e8919f0eec13f82c291934c6c64648ad8cc6133c30c4175991a072c2ee80d302ea2122071c0e329a922ae28e85df0a0522464488d190ffa3412448c7f7101e3422443cbf703ed20c601f8b3d264919ee03e867b09551f162c5867528591d3e26c874d8a12459a396c52d110d1ca68c88c6b1de5191e28f87210a0e45dc91c916a8aeb1f243a842cb860617b4296871905662e944618337002e00941654573a31201d4199906f055d0fd65e98be906262f721a3c3f501ea0d1a27bc4491541137623d93d70886060a266c36100b6519a260c4512059121e228949687730ee43b781172495118e2f086108873) (ReplayFast.packedGroup 6 0x1a1457783e512e209cc5cb8277a3ce0cac54a4273874602143b2827904f62ae20b5c1cb2061053e274801f006216e42e3810f0696163208bc29f07aa045c2dc814f041205ac3a4862b1695082608f89b482d711cc23583e5045600c42dc822d09f208940c083bf0f0e009c2d68135073609dc1f1898702d62c244bb416b8062007c08784f9030205ac51989c913fe2ca4567416b8062007c08784e9016a13e40c0820916da05ac4b64209867e28344f889b9142210ec1d1811b17e61e14451414f845600c400f822d021e13a405a84f9044a060430e84ad07fd045e1ea811f09f21234278848b022e0e441c48449088e110c14d846b170e2c2c52786170ede16845758b7307da3b4a08bc11707aa0efc08f8c2109d211e40a78749027e09cc5a58ce5041210641f74209827e1cfc1a2801f153a24bc1dc8a1f165e37ba0a7c11707aa0efc23c801f00620c9c0a7841916123424616841907aa33d4018840109f2061434883e5022e31ac019801f004e0df435e841513fe1e3c5018a0d0ec21e9424987c70dc2254c2e4820917e626e220ac48b202e06447c1437d8d2200cc00f8cfd05cd053e1ea814f044e10540d68a81138233d454580f30916405a0a7c11f07aa045c1be878709f613e4245842f0ede1a7434d89250eae1ef40a78a53150e270421ac0851e510df60188aa518920df21f7cc211522201454d43b9900a285456a901f0e1e401a193cc210066007c0138031044326a4402899a822f0f541df811f18d6308400f802709160c2c236847300ce08841398117185e338493e8327044e08749e5809507de31bc2d88972822f08841ea84fb09d213c408b831f0dfe19fc36c83d50442045c2398b050869045e110847307aa0efc08b83b8886b31ac61084fb09e2122c18f86ff27960fbc3458c6e84e72e9c4028b86822f13ec27486df07aa31ac6108033091609cc3b782b3160a49fc08b869718de0fbe4fe946321cd0ee6635830b00ce11cc23683d5077e047c27c803124962a9422783b9044e08740c383ef0b4e25ca1f7c01f00622a621dcc473023e08841ea924b154a113c5bf83ee844331ac185806708e611b41ea83bf0f0e047c27c8033003e009c018869106560c94196826f185e0ee41108435043a2a94342844f051a061c1cd81350b4e2a6221ac01f006247a41f7844f15490fbe27c8031030a0fba110c3d50d2211cc019832b065a0ee46178221044e0f5427c801f0062060411885c1022a0fbe25689f6853f0a7c4c643d5853e263461089ad1002047c019801f004e00c44cd8c2110020ffc0c484f900620894116818112da26d44b283d506fa261a1eacc210ffe26a419f87a507de10ec1ea88bd105e1ba437789a504fa25ea1ffcc45045625a21d6c44307660ffc23c437d88920f8a08fc11f136230843f589ac867b0ecc22183ff08f50a6e27d84f90726110c140411f8fb230841be811f053616e419e8433075a2b9c63585ad0b86171c5b78b4513d2124c1d18b930d320e9c53b44338b720d1421943ad98421fb408f829b0b720cf46358adf0b5a170c2e38b69167e278c68683a30d3229cc1d3c08502850cf65ae87ed16b10a6e14d87ed0fde2dea14dcba30ff22e0a08fc69b0d22047c5c987d918d613e400f802709e2122c5a2849316ba0e9c34e85c10b4e2e0c53b809b18962dbc30885ef1e55047e348813f06fa1f6461087ef023e2dd42dc84330b8e1a4456c85c3167216e45a9801f004e00c424589dd022603cc34e809b14d60214776411f8d3630843f787d90f0213e400f802709e2122c14d833d074e2d3c2e085a713b21a745b186110d0a299c04d811f16ee02141d6827b126e3654795891d0fb622da1d3c13f06fa1f642dc84330b8e16e456783a7049e10d21d3c5b90d220e9c21ac69d14c50e9e4e98033003e009c245828f010a09c404d8f0a867b2cd42dc8b30853730843f7813f06fa0efc3ec8c6b0ad6124c59a86850d3a2cec52f843315960a6c2d68b328537093c1d0827b18421fbc6358493166a1d743d08557067a20ac44783a706a20a6c4e783e506162452219c78709f613e400f80310b8e1dbc49287bd08860ffc946810f073d0cf63198781123a1cd4a00833d067e2abc5658af1064a0ffc8fe43a798d6124c415885f17e62bfc54383e503fe334a1bec7d9053e31ac6108b2b16321fb42dc8b2516261a442e18b1d09262c3a14fcc6b1842115c14f87d90fe22c645d58c670b8616e43488b4516ba124c5c9429f9362308414f837d198e1bbc683437d853e240c63585b906fa0e9c2e186ef11950e9e1be8c21100e31ac6868d1e86fb3084403848f091a1a643b5867f0b8e1a446338b5914e6278c5cc85ad237a0e9c3c1827b16d22c0c2ab811f067e10cc1be89010b1d0a7e4818c21100e31ac21a829f0b7228fc21b8c670b861a4446544379842201c63584fb09e216b46688d170f3e171c2e184370cfe1a4437f4437886e2cfc52f8b3116722ccc57886e90ebe155c19f8919167510de68686e9148e124c55a8a6b171227745b2843715f9291e5588a6316aa274c5a68af3086f0c343c18085023e10da51fc5c30d3a343c59f48cb96922e5c2498b60853f30844048d0715661a746108d0714ce0e9c13c830d0d0a1a4434d8b7716ea2cd468985c1125a276448e888f053d10d64818c21101210d46838ab3147e)) (q (ReplayFast.packedGroup 6 0x26d419284f106460cb4195830b18d6019c08b827b0ee6326c1108c21003e04842478033091a00c43fa89ad0f0e1a442e085a725f21d442318e4b199604344b2827d130225a40779002864b08844ce432386460884610833d13390c8e1858c6b00ce045c13d8773193626d2110c027132a048408b84fb09d2122424687730b0e333420b8e4b21c61f5a090c117003e00c420e822106a2308419191f5024230cc192928d26b611ec08983bf17e226d44d687f318c50c8e191899c86a3088446a8116864b107427c8443088e3892191c3250646088408b841d04f606e43b9892f09f2308467187f5077e26b219ec7f913510c9608b841d004e26d43d590a513290c8e1108117083a13a400f80b704f61dcc66a8325064626d2192d1cf08f90c8e4d487f9184109ee01389948443088408b841d0312009c4ca83ff135230843fc90a50f5626d2110c117083a47fc4bb4121822e107411591f5186606f2013c221022e123c019801f091a009c0188c2104f61e243d584490242266c19289a90646202c3a8876913590c9608b87ab0f12123c246813f0dd21d444d287710ed21dd44d089ad130224dc73992328243045c13d914b12da180c4cc812108924b842f587ab0f120884247848d06461d443b48a4b13590c8e635811706fe019c1858ceb08f109ee6358c210ad613ec27889b50646267413d89a90fe626b42e182730cfe1bea13dc56b064626741108281135a0c9433e89a5067a09ec49d91c30cdd0c962b58323133a31ac4d08273064a25ec1a894010d0e26921a8c56b050226b408b91c312760d444bb89650656106c48a43258ad60a044d682210eb20a3c08b8325088a2f84200898107de25941aa91f912110a061408c6a864731ac61087f50ff226b44d486910d3609ca13ec3d507c508864b88117044204fc344869d192e30844d6832304fa326a191c9b508621fd44e188bb133908864b8856b09f613c419182210df50c8e67383230776045c27d802709e24b84635847f2592270c37f86830d1e09ca191c4fb09e20cb419186ff04431a0c347822084fb045c3ba87710d121b4437783e5083a106c54b8a8114fa27dc54a83a504fa0e9c44e892c87ab17ac2f783d513311006116915e87df25c44c0824f13410f8e2f9896c84b717d412d43d5891a122c1e8c1310b4108261c68208877307fc51e43af8eb24d8a1d3c7670fa50e8624688aa869311241a442018ff608021cec65523a90df621291fe86a30ec45dd434b8cc62ab219fc21d084d0cf63ac886a864f147c96f429f80aa4ba214dc3050bd903a6292867a811b0634046408390fe03a2000c00101050a3653c8fb284ef01dc1e84209870a167a103c4d313f108063838d688317062c430414f840e2c7a08bc9b11842053c08b8033003e009c01889ad1002266a08fc1850b19045e13b85c5023e26d410481bf051a0a7c08b8cd708fa0a6c9ea8401180e25944c3820112d10a6e0a78a9f053e045c1468cd70dde479c1d98be7073a1d5414f811708fa0f9413b828d0d0e1a4c3ca8a95127624f48e191db053629bca008a5685373c0449b835115b5082613b828d0a8e0a7c08b829b0412335c5d993d517a228b214dc11f136a0a7c14681170e32479c67d882712d909de13b814f135909de61082770ffe26a2146cc21029e2e7a13bc14f053e045c08f8c6b027e09dc1dd832d17ce1a245c7847f175e2e6c560844708860a6c3bf875504fa293c585869511961dec57583a5128e0cf213bc14f053e045c13b8209051a25c214ec7390b0d0a364c8867d08921e2409f8033004e0a741de85af08ee0a341cd8125135a1d542dd8327234e21b2193c99912da24e44ca429d8cfa26b43aa83af053a09e419391e708fa0ecc4b28795127a476c1f2898112ee2cf420c80ef12d10c9e185920712c90a763aa829d06160c944e28ab904f6481a14ec3af0eaa479c23e83b307ca1bbc55489c50f2a24f453e91db08322cf407789fa84ef04fc0a7829f022e047c6358c2104ee2ebc4658b9718e229ec3aa829d08ee2b0413c832715d61dec2dd829b13da11fc1859206864f093c193833d8b7627b2193ccc5010a2aea14ecb97175e29ec1de83b313da2bac6628085049e250c354888b0dd60a745604277864e0a7c08b814f08fa0f9413b83b3135a25c44d08e5313010c9e66b829e844309cc635414f98d608842dc814f05031a442e18272829f08842dc829f077e1e1c08b811f18d6053c577847b07121124492876b0b86232a0a7c2210b8608842dc829f023e31ac0a784331916232c5b08aeb0d3216b42e38a7b16e627b41d083a6829f045c14f8221077e479c3c38c6b0616019c4be82810b720c9c18f827304420a7c22481170ed633e49468bb3029e25a2193c7870616019c4be8333059e19a413942818b7231ac34c827393422644249899484433084019801f004e00c411082730d362642139c29f077e12c413983270d2204fc3c3829f022e047c63584fb09f2232c575876d067a0a02193c29f022e09de66b91e684e712c414f83bf022e1a4408f8c6b04e615ac2498277119509ce258829f077e045c348811f18d609cc2e088cb23ce0cac5454273853e0efc08b811f064e09cc4f691e706562702193c4b10d2204fc3c38c6b091e1ce43b688cb15ae2d2a139c29f077e045c23b8691027e1e1c08f869d124a) (q (ReplayFast.packedGroup 6 0x1c023b7c719061603ac15f805314f2249a3b6c303076e46da3b5d0d70ecb1c24685476383ca53023b0c441094244ac00e84fa8eb31c3c3ac475fa1ae1d76384861f14a91d663128a548eaf2ba42ab475589d6177c59388768e7f44ac56b47358c3e42fa395c8c5109d190e3218fe48e3f068481946f38fce1c02372c1a11de51b8e38490fc8dc31c3c79d46df81a60f3c11e86b5103e138c9cf46d5869e011c1e7848d245a175c24086b5189e01841b892c90e7a1ce42f4425fa3221344698825f12551b460d790e08d8f0b94a2646c5809a143c93981b701691a6e34d91208d6b064c069823d079e206c4328a448d37187c892417783820f3c0c781768d2f52bc95246878fa21956294865486db1c641b64207a32e0ba4103467d85ba4bca33dc4f918e919be26d91628cd31c3c88146558bc21aec21c464380ca43ea0f9c399072607cc51246338d1a2874574461785ea14d2302c6210ab113e627c90d708be42e2301c7f1196117ce0ad80db034e27aa085c6b11126042c45a45ef93aa1b522f6c5991f5d17265748ebc83530b540d486e28b8b188491b45b183523bca2cfc303076d163e294932b139515ce09e8dd08abb1034198455780364aba278c529088213c2281c2d9016d13ee33886b489f3116c60744f18a524ca48b8843889d30bbca5340278d6614a414c92a90dfe1f8c3f386710ca21d443cc802686db1ab4269866327161db415f90710f3a17048178bf5149a0b3c1b644e186020ccc19b846905d5007e00f8c168983007c60c4493803e1b92095c01f0255123e00f84c08507007c1414133803e04ca091c01f0245123600f91788917007c9144489803e1812242c01f216d11de00f86f288d7007c4eb4441803e1eb221fc01f247d10ee00f8ff48873007c2814035803e00d221bd12b0fca1ef2219c70d10dd10c6158805129a623d476a80251a8a2932217c2dd2701109e38a82d7057e3b5477d833302a20bf220ed3991d950b1e461807508aa07da0bdc2f5079e17740e5920b1092218c44982c702f5106600984e1110a094a20ac04d034a036c0ad91cd139a47a2200c15b053d0b1e00782c687ff0b5405b417382e64c0a1f8c01f2342143c8bc817d24350f863dd83e087df0af444642cb8cc60b2a1f1d24315b90f565938b7c876f1e2ca7b40b7974a005c29687190e5a02dc2769328875f16345ea424b831205d2045c03d11d623a4476869f106a125c24a808b0496333a1d5c19302e90ea622492e0874f499c5ab435585a628e41bc871f05660d541819022874b0b44181852d0ae50a5e384908a85233eac42c411b803e0164717850d01420c0c296836b0a0500560318517007a4e8c5f1853b25ca0a4414b88eb11d222bc44991430182046c21f8819047a1ac498186c70d8a1e943ae86431226121400a855d1ebd0dbe39e85e886d7143402c84cf24ba24ac3da923c85f3175419585d285ef018c28b88e911da450c41a80c301824c9491282f905ee046c51a43558a5a1c443598a3906061c043d58d4123dd0d460cf940a868b1dec1da836e867b10849f6432d814a179c507432b8eee29c2084c6b1047a45ec46c88d3104222c40848816825f1484a214125803e036c02a8ed7030211340fd89cd024a04bc904836b021903fe3f887f7196503ee86184b31e29000e07f800301f50c964e68ec703f50a2ea058ee90bce330a130c3b504c251aa142c01f050a0a2c01a4323803e114c1414281803e2a847c683dc84fb12f49af427ba82242ea139c1c92665088634186fa82431da43e64117a20e12cc79540f594ca439a073c1a921c100ce259910480633cb42599108804f2ba4356401f804e048468c801f132a009c09f81170ee6326c13d84411841007e2b58c6b003e048401885c7006609ca018c01f024200c42d680e7006615ac13d8c6b1842268446584930fee2d0a073c121022e123424587ab14d900ce13d8c21076e009c08b8771044100c600f856b004e048414085d0803f09ec09085c30b56171400f83a90756279a00fc117003e00c43b889a0806309ec0138c2100621fdc3498b908063009c09f811719361a4c5cb401f804e045c018801f01ea03cc4dc837d1381007e01880e70c7e009c08b8033003e09f457189e70eea03c4511837d0846256c1b883b504dd09f613d8c210fee0c8c610827b0fee09f2191c027027e045c4e48d0113d909f608b80f1136a25a44c087ab087100c6013813f022e00c44d6832304fa326a191cc2104f61fdc4da4205884247fa018c9ad0ec609ec01381170f2a24f48ed8983280e0fc41d78a1106fa2a32013cc210242009c08b801f00620c944c689a913020c8c406914b135a25b42dc87690b8e265464d896502260e24079820525c218ac6f14325822e0d143ba8c9b06473084013898d189a26a212dc7ab0e550486610802704b62634090899c84b7045c3b4825b133909f63ba898084f7009c4c6425b804e263408b88110ffa26a4110ccff1369048640789ac804f0884191827b076611e4110811704f60ecc1a489b5127e0c8c0138995024225a4274801f016a13e424684f109160e44223844d1ff625b42d0825b133109ee13d8117004e26543b9812104f90c8e13d8117004e26543b98121082e09f6244801f091a00c44ed858684f7045c1108ceb08f90886185811718d6019c13d87731936) (ReplayFast.packedGroup 6 0x1af406a86b31d3643bc83a82d70039009e938910524e2428435e80d5004e05dc97d830501ca14b4947804d07e2143c03680a30d661c449948ebd0b92382c01a4221a1be375c8254177a4e205da0dbc6250acd064644380c882ef009c0db90791f0605dc0c892dd108626ec99b86bd01aa1bfc106c4e9222105de01381b720f23e0c0bb92dd107644fc886904b25022bb480b41b782ee009c29686b323f629740df81b70e2215dc551904a836f009c35e80d51b6a3aa20bbc02702ee07ac5b892870d7a03547c192dd108620840f5852d0bc6289411e81b682ef49c4013817703223e0c96e8abf11d644340bc81d58e1e44420dbc2ef1b321d5a0c8d411218905de01381d51c11009e938802681fb145c0e486210bf5039e0398ee0804f44147eb80fd261a009c83c86bd01aa145c0bb80e7211e428c0e48621049a450c474853d0e1e429a073c0270d7a035407e80e702ef143c05087110d6614a421d93290872177c41382e10442056c0db921a81cf03f4013907902ee0b84073863103a207d41068d2082ef093c01380fd261a443483c817721be229c0c84177a1be41e40c8819902ee405c11e82f5109210544498d98832318840e4889f032221c2127c0fd261a4312126c2f5266508360e081c9209905168d2903881fb42847eb802701fa05140219079218a1d648884191a28605de862910d05ea09ca0a2c51720f23db417a8f890c4a1c3c51340fd89b61af406a8711057e29e4213802720f23e0c07e819b21bd03f602180ab10821c944218821057e136c83c871121be03f4888823d0c4a117c8df8219037e072409b910d0aae178c4178df9030d039e02680e6823b0bd40e493d281fb20ec89f88431042412c0bb90de804f009c287930d009a16145ec86d124a6465c611925b00c20a3c07e908f1f6247dc84a90a70a2e117418a40fda1de4414862848301fa04747e284fb1f3d047628b93c30e1e43b427d905081fb3e6480e806b8a2e1c3c9e140699f9242ec86c904302f643c2013d271220a42848cb8b051f0643bc02286bd01aa1c4426d86171fae3a6c862911125ba1c3c421883b14aa26ec8a1861d0c3e443403481ad0bda009c177933314a20c62034ce9b0d7a0354022870f14aa187c886820d2096187496e883f10aa20ec89f9143108626ec74c806b090607fc04090170322034c319810101f203f4126811d049e0e8c034831b230e0a440a246338a52058426d87110d6615ac2e685d50b3218cc92d46179f0643bc911884313763f5c86f90c522221c3c30b485f837612b44b3446d8a2a145c7ec4335860211b419a45ed83ba17b242cc2ef0e09200616e947a8dbf1b5c22091ee8b9301b402785c88aef013c051852d00da2974994846b0aee274231ed26904e113ee02386de841b136c400409b89b6026a00ec6b30e2a1b3432d84cf003a20ac0e981d7225218f4395820c803b1acc366865b0a16491c24e84cf037a128400d801d244e13ec2f3932b2255213e38a830303d620be29485e32552113ca0f482b8cb6142c24e84cf0942006c00e84fb0ee644ac3d894d48e77188c8d845ff8a5a4ca48db45c988d61722110c0a10d66143c29484390e224ca432a84db0ca21cec33c85ff0d0e42943cc85d0806b1c443598439006a1ebc3da82210db1209e32a86512281207e4058cf08e771c4435986550ca21cec36c418b88c2062a043c03d010d05ae0e4816a89ef13cc27b870083df1c44359852d265207bc1cd879d02ba197413a835b0cfa4d321afc58306be044a40dc0db033e47a240cc1e31281205e02780a300da11aca43806d293e07bc5744087852a25748a4808710951bfe036948709b614b438886b30dfe4aa406786770c0e499c307926d288d1d8e03682b900a20a6ca2c475789b60c1c182926d0ec61d5a208c5e3129a061c0de8411081a1b6a400c48b0c560764400475781be1d5c0c340878106021a39dc7d1214a1cec56b48018a521c4427582651282184c37c87e30b222ba432886a70d5a1cae33b94b88d8b061c5eb81d715d2496a072c3f10d8a0134368850f01ca123231dc72b12b9159e230831924be085214ec747053900d62f4863b0ace00d23edc7e701231eac048860d0fb6096c85285ce8fb710947fe433d867a1b6206ec0dd01b617a23e9c0db034e0452244c48905011f1e4b789a70626262234bc0a501b600d232bcdfb0dfd0dbe220836f0fa105f602d811320ee1a5a072c52d014601b497d8a43009a486c182817d036e47ec0ed863b006a159c072453985ba4502167c0a501b60c2c107805f059e0d8429c8ad10cae4bd2141c28316ad1ef60ab929c8dc31b8478c47ad86c206b4990476b957e23ac3b547a58af2127a1b6c2b10cc6134c1b6457da4064e3a103c6630572225c10345399a2a15f41ba4363912233b21abc2b900a2136c0b0902f161a01c4238835710e5026e15c87110ce62e0432e8c9500a20b7429c842f149a3b0436e83630f92026c3a885b50b8215a23b7c7e50e09118e7db85a722561f8c231472f899e1dba0a7c2d30e2a1acc0a782b10e6e1d0499494cb0fa21cba3d0c62b0fc644c23cfc95b0f2b006c9a741d583aa4c22278c4552271006632d850b099e128400e8019093a15fc35984fb09e21b323c7c7f319151e169688ad68f071d9487e42ab8a560aac15e83a68edb1c643b647818fc6)))) (q (q (ReplayFast.packedGroup 6 0x48c494a839a8c07328c5098c5687db30e461283ed184d17fe63c8c6d07d232ba285c50b18c917b6227836e8b9331e43018cae8b572f745f587f717dd0f861f085ab101a1fec65a45ab995a1fdc6584585995e32b44018c788b0731a463a83e9194915de052885e8adf0c743db83db0512393a2b1c28900561c02285cc8907d231ca1fac3f50a1642e229bc44f27ce1202289ca310a2635d44068d5c8a27201c40287ff1ab5142e6048cd919be0fa466d430d97ba0c345e940ff98b603fc61e8c7a8a0708c48b4823889d3307c4798c1c895312bc2d584aa893b28ec6978d2a893711541404495990e1fac645445f8b060442228c05b014a036c7538922885307a489c44278f1a1cca20ac0db039e06121fec63118610fc639a90d687cf32143fd8c8a87c331e463d87f318fd0ee636c86db09de007a1b7c28906121c020e6c96b039a0fa41f98c4e8663115422887008637168c2db84a8843b087419c42d9839e0602155cc3f1ae635bc3fb8d5885231c5418091ed255108066b288cd1aee08043ff8d6a83a31c5418081d0850f188478241d1a5521124198402783a2422a00cc027220a006429286750e221acc50e932905220284287921105560c6c03c82868557028428792110bc60f9a148c30b01d60072013c0272142006415582e10d7a035428780a124220a441dc42ab804e0aac85041d58f760f7a013c6bd01aa00640ea82e1004e0a4628786b3014214a421c85df0e224ca44134027804e0b641488f2885b300640ea82e10a1e00f4148910d2222145430f849b228243bc31f896085230f9c00c41d58556009c79481d50556006414890c51fae0b64877921d0962505a16cc4b3282d0a4615581d5007a006428782d922b618fc7eb856f21de12cc4a7849683ab0aac0138f290032463400c850f091a075424583e105561af406a8503004e437c1b78295209643bc4b183cf0c7e4504388911108ba1c3c60d82911aa90dbe00c82ab0d7a035428190c483ab07548c6801883ab0aac0138f2903aa0aac35e80d50032140c287848d0a5a1acc38890c5052a0dbc82590ef221a1814241907912361b5480b436f8a1e028486c89630c7e0dbc33c41d58556009c79482ab003214dc83c86bd01aa140c86f90c5052a116c877910d096618840ea8a28850f028428792110a4a1acc8ec8711050d0f9e050850f24220ee629286b30e2219d46f9431d889e4f9c1ef41e383c61f9c30a42d780fa195a000c88310aa0002155c711063a0b5c15580190142143c90885250d664764143c67506360a1c32b431d80320284287921105ae01e418dc5250cea2b7425787b50ac50b5e38882d685c701540d2940c85af006429286b30142143c90885e31bed0aae00c80a10a4a1acc38a850f05b2484469b8441241909ce22a92e0803309cc00c90a8852346b45c5427384e600648824273a86e1c4429286b30cea28748ec82ab04e600646db87110a4a1acc33a8a1d26520072139d43704e6006401382910e2214943598675143a4764155c30900fa4a0a148d1d905de0ff415584b105223c844838fca85570c2c07587110a4a1acc33a8a1d2652487c9918fa9246109ce00c87110a4a1acc33a91d905de009ca1b827325ba20ec8a182d705560a5479842d79e2e3f0403180c30a3250e486742ab85c6195c13f8c0a84e7006487387110a4a1acc33a8a1d15ba4ca48ec8027061603ac22782730986487c355879d246109ce15e831d119e3a446128c2707ce30a20bbc1c903361cea00cc02700323c3c00c90a11ece05dc1398fb4832b50e48504177a74e00660138019032a05dc29291d90cea0bbca1c8f370a2a0aac258939309563b8c0308f4b01850aaea1c8f370a2a0ff4791804305221b844374291a36602220bbc195003205dc139d1d905de093a0bbc0190522065400c84b304e605dc7e1824d238d0a46a1b83fd1f9909ce8d98832849f4714214424d80c24a0a106c60f095d065600c80271db600f40bb8f4300c6476438883fd05de3de499f84b31092212c34f8d2682ef50dc00c4035972a19d494184c300690076941807b003900d61809323003b48c4894879d1355006601380190a5a3e0c0218f29003a431414a92dd108620ec41f89bb1106235c01a90ef0966125492a8a210ad604dc005806104a20d340799017022205dc83c820d231105de0c4852d231206b40cf82ef044100d67c18019266e14b405186bd01aa00d40ca910c806b4b7455f88eb008600d430f9110806b145428586bd01aa1acc4ab853d09621c1c366865b0ec2127200ed3370a5a1af406a86b30e2a0c0c8a38701003a12cc0bb910d25721f9c83c91110c4a19dc15583a7006a437c42783b91e12412c4ac884309be208447b417789661c5435e80d50d6614544ac86210bfe41e200ec6b30a5a1c541818701014643bc8f0801d221a1834461401d8e2a4cdc35e80d50d6617fc24d907905ae004400e904a806b0b5c9bb40198d7a035401386b3006a3e0c96e883b107e450c89f88351e523f5c74d85171c762e1425884b3037e1c4487786cd249200644159017221a478c8254035804e3e0c01a81771e524314886824d106643ba126c7150d7a035400c41958e2200620bbc1770a2a010c3598f291fae431482590ef00c6072c91581950a26437a01ac03502ef43144198f2881cb18ac3c24035a18a) (ReplayFast.packedGroup 6 0x245c23c91fd0722111c37e85a10d16496c4358c8517f630546458c81188617d418790c683cf1acc16e87c923062d2c3ac409b829e007c00c865d232a1c443b086b3085e4e0436c84e709d61d6450d81e680d301a4996809a83cf113c48b8b0908f22e2c23e8b4b0f2a0e141de86ad0e8e12c42d081bb0962437c88890ef0c16173ca1d87b68377187411581850375053e00c82d30cba271c00f83791472105c1488ce9029e20ca07dc39701f5007e00f81d18a6600620ddc147023201a20a3c46d220e14647ea41198136488c4ac883b220e3f548248245162d026e0dd8f72803f006432e8711003e0ae417980190cba1acc38886bd0ec220a400f809b028e096c36c84eb089e465408c82b9259e014426d879d03ce05840e887e71619079e15c881d037a2a3c1cf83f483a31e743cc84db089e0ae40288b8102c22fd42ab8b0d073e1b143f280690ea215ec087818921be06ec911883b039b44348258b171fad051e0a380190d7a1d84414801f01361da432e82b900a2136c6c4809d103a18f20ddcf851e82200c7b6414780321af43b08829003e026c15c80510cba1c4435986d909ce2b743458d89013a09c40ad839e8257088441d41198d7a1d84414801f0032197415c82d3149a0a9438892cf00a2271c0e89458803f079c00f8761003220cc2948119222204ac3f18711028e161485286bd10521acc99487e704ea0a9c32b868f03761b5c01085990912172a0ddcc29186a203461b412b8e222b7434683e08233007c29481e700321d8438882490d6604ac3f387e3028e113c888858500421f448f7943f0dae122408c8602828f1f8c38886b30a524ca400c8b810d7a1d84414825b089e051c3cc8950828f0e7c0e690de82571d84388812b07c24442095c01f0a521c4495486b30512079c00c88330cba0dbc015812b0db21da434381470f8e435a095c52909d609942d6875682331b84399934681f70e4c18483b6803f03ec3b0883303ce437c00f871122220464147856282330f843f487ab23de4d1c9708453218a1174095831081f71d8400f87110b0a444200fc0190cba1acc38887611066079c07d801f054e1a3432b84e70db20974350825b21be1bf4381886b0a7d007e00c8761232a20cc0f380fb1702197438886bd10521e643ce801f023104ae1878c40803f096c3e891110f5e1ec4010801f020718c436d865a803f437c88887870376016c0ab821f0772444400f85c310d60f9c639401f84b2140c11b810302560ebc00f838f00fd087e9a393510b7208d20ddc39f0f2a4d1c0dd8185030e087c11ad10b10221fe463f41bb895a06ec71a41198f3a00643b0883303ce03ec32e87110d7a20a435986d909ce444411a90df023218c436d858282331acc388879d0cba1b642738235039a0e7c27787990f0e2e0435e8157050a04641dcc19f08290a1635986d909ce0e441c7833100fe08bc08183b882331e7411a81cd073e055c12c82630bfe09241b783dd0e8e04cc1d78237045e16e42e181030d4e142c00f828500fe04642058807178210d4609440b995232643278c90875f04ac0fe42358bda14dc1c8856e81f7006432e87110ec24e048c1825b15ba1a2c3468c29185630d4605831301f5079e388801905ba2e0432e86bd0ec220a48c185750d664ca436e9195106608d42c882990eae16f420582a704ea038421181e7036a0eba0f3c1e70821108e31592d103ba08da205c6b30e22197416e91830dba16443ab8299085e46541368ec10d5a1a94211840b22a619dc0c285b70b7e0c2411c8c010b1a1b3486b45bd8d661c4400c865d05ba460c41985bd0c4f0a9c34686568b7b1acc38880190cba0b748c186dd17021af43b088290aea08d42c88757053210bc8ca883304da3b04211840b22a606142e085bd0b720dbc35382390dea16346008bdf01f703ec85d42358ec220cc11a828f2222158e8828f29218a3f5c236870f05ea189a11ac2350e22006432e82dd23061b74359842f232a09b4760867d0d5a108c20581850ac64eb438a42358e220064217865d05ba460c1f1868d04690f8e38886b307c508d638880190cba0b748c186dd0d6610bc8ca826d1d8219f4211840b030a158c11a87158c621b6c38a456384e6158a11ac22f0b8e08d2419c0190ec2465488290ef1e5220cc7c1486ba20a518c87741038f2a040c1cf48618af6474242fca590dea207a427d2e108aa114c5b8482f8fd2112c37e482b8c3e4432414c0d51d1d209e0f08edc903f18ac89848058b2a04d2401c17b1ea51ffe3ca93208f7730dc61c87eb187515962b281328f6f3e1430f8f80892b125464447858456089c2e94133826616823b0c76128721c4429286b30cea0f8a3b0c7110d66006432e83790a4a19d4a1b8657054e53ca3acca1b06dd1c562c68be48dc331d4651880d1941131603984c523691b6e38a86d10dc244622bac6b326521b6c3e585748eaf0cc43f3861a8b0b16143ab8807101a32ca3abcc7b0ffe31f239ac3bb1001180e3018ca1195a203c63c46038c061cce408880b18f51c56013911c8dff2a0c5a08c11101e32d2370c62321011b565f68be510122f72368c6250c3e421a366c6cd0da234444078cee8da3204440f46cd9a0a340c4068cec8d5720a45f64679a1a6187c866465b98ea32843fd8ca68c67202c3fc8cb48c2f06d420194d48c0b)) (q (ReplayFast.packedGroup 6 0xe5e3eb8d150f990a46664877329f101a6148801900d2435a1cac38f1fad01a60348df5223a01a48fd92871f123f741c7c51700090a1e025828686cb0d9422f406980d20de209aca9302690e2e7338e6305ee3f0a1bcc01f21ad0dbe25b81ad1cf601740ab858113de139c25185d5004619fc255423982ae06b411c435d89662c521aac52d00f219d45b584af0dfa11547c34349a88228aa1a3ca931d010ade0028fc885574db441d87e0818305ac06042a5889a19b494e4293857223e2143c64929524a5a0a4cbad089a05240fd426d8d5e4a9a07ec38d071601fc235408f88ce247c00594b0803f449400f90fd223a1c348918065011e03f41368ee31fae12cca78426d8e1a09b42618c8509660a1c910426da0f2188415b40fd81fa050e9388fd681fb1b6c910408f811e019488e8e7d1fce387479d408f80ca447404780fd1e1e38747da40fd973a3cea047c065223a448c1368291011e49c4850408f810249c4324804b0e1a41e47eb862102f241fc0e4808f11d623a4478800b09c622bc43e869f11c621e4129825501fa1b2c94b829302860d1c1094291a4a64442099c5d50ba6157c099426da22249c41369123052201941528edb1c3a3d0a152c70d0a2a01143c9836912890a4600f90fc84db448c136801f00ca43da00fd12505560a94148911d2246143443b863f0a2a0d242698e370af2143486e88771cda0164050870d1de6058469881af29fe107434c81330f0a43b43eb801e8693477483c42b7a4423f5a152d11d05220aaca18870d1e524284267803d052a0a9449542ab85220aac363911d2246145425c8027285e24aa155d04705210a9e3108f60854b18fc96042919f26447489191110a2a50dc0028fe6851706b44f7426d9fbe096e28c825a84cf42a41a7901e84b73e2c0028fde808f011c8f9422d89da195a112c5190009087e01782a483df131c74441e7a4e2431a0eec06308cd076e2bc834b097219d42928bf901d21adc2d389ab05860dfc5078169061d0756324915c83a3133c06b94311256406485181bb8c7e00ec3c8414f8f161e1c3514001807a00020a3ca3723e24d8209aca0113c100061a785dd0d6a0f3c0c98a4510d20004432412b852a4f0a08cc9291455039661f82ab01ca203c3fe8d7a81cb0aac61f8d670fea358a070c4c3084e1812056c593094d02460ea8481014a10e200fccaf18f20fcc62e401980321d8435e8829003e0d54070809120f213e423e86b30e2201a408c829b232a07bc0de8a8f17b902460a386b30ec21af44148069003e028c3888019170204d436b852d2652038426090a50916123436f8119232a0a6c32e862b25a203940488add25521a3c1779351095a3e0c09580ac828f007c03486b30e22046400c852d0ec21af441493290cba1b6427581e1053614b45c0862b051a026c37c87510f360e6c13a835d26ae217a09ac01f00d200643b086bd105203843598711023214b4994865d27021b740f0852d0c560a3437c91ef04ea09b2070c6b30e22007c03481190ec21af4414852d2652006414d8e0b01c1046629683070de5038632e839b04ea200204dc591054d01a638886b3003e14b404d8a1b00320d5432e80e108f20eec1d983bf26ae462415b80e10e221acc00f852d0136286c00c876106aa11f423c83b30cba0eec1df935722220324112806881c31d8435e88290032197404d801f06aa1c44359852d14362e04994829b05ba10bc39a8575082e11fc1cd89af25ea038496888048137026c00f87610d7a20a438886b30a5a4ca400c8119109e4aa418387628233026c00f876102324444427871107c1046604d801f0a5a0f8c00c876101461c4429987690d16046412d87d110d6110488886d71a86351c3fd8d3e8233026c00f852d07c61a343b086bd10521c44359932900320a6c5c0865d05220b742ba880109d63b04526811907360cc489c41198b2a15a42e0813503b61b6c1fe409b8032007c388842f0d661d8435e882906aa44442c2852d26521e7418886db20f218c433d401f83a2007a034c0690c6632b43fa8cb080d3329c65187f31941007e38886b300d214a4994801f143600648ca8761029e1af44148b810cba1d643f1809b122e11f423c83bb07660ef4339826d0232429436b93510a5215dc31587db087104663ca84b121de3e0c996856b0efa0fea04dc7110d6614a49948a1b1702197414882dd085e1cd42ba84eb04ce11fc13692f504ea167407081dd0c2608b409a406980321c4403482b9043e136c3394069803e026c1d487610e224444435806913861bf4346868f190a1e3c64340698ec20064388821f0cba1a948ca814f003e026c0f390ef222221ac23e840501f6051c35e88290d661d6427991830dee01a41c0844703760464145879f030d06ee30e8679105623ec45040698f9e32ac23e840516124b4423c8795070a06ec2d085cf0ad61dcc03489230b0d0cae4708536862314b4768430f89e637ca179c4fd09ed0b4e2f087548517067c14542a78a56209a152c01b0ac90a4632e8538851b17843d042858f1a0caa138c4b3106108861c582208413148c104415f890a057a133c3b30691020e02d8266808f011c041420380a2080a124c77f15550916261828c846b18a428e41438746050a110c395140d087e00f814f00321c4432e809b03ce11f43e78761077e) (q (ReplayFast.packedGroup 6 0x68e7da9063206e425c28b80630303063c0e08c472585058601e803b2001004600881a301f350dc8774011834614bc00c82bb221e03ac0b081a305760044886876d20f2188428a803901f2405c0cb94850e12444207cc4cf0a2a160492c80cfa1420bb496e401180224cdc3b683030a5a07ac48785e31222008c0c082cf037a0f640674011a66e1db483c83030a5a00e4412904b1752004441f8841221a215439282cf202e04f406980f90ad60c0c296871906de4444488862524f50b3e02e8719068a38bc3c041a382c203ac0d190ef0a5e006487d85250e3219d426180ad0d6e007450e86af14161e64351863f0dc64aea0d1c16101d6068c1528fd71d3641e41ea8ba914824b744d9882521be4284167901687ab145c2978019221e0bb655f88eb0eca44420d1c2a51fae018c28b852f0032443c01c8a2b1086264c410871922221c243ae8a55221a187417690a122ba46ac11e863f0f822024981907121be0f2480b847303462c8c411904a82c30f540b083d51e7e03ac7bb85250a5e00647be82450cea50e42618f51094e3dec7bf85dd0b12072c38484fe87cf0aec7c143d581d60eb21e6c7091f110eb61528f8286af0f3c4c2435182d62c6a013c6d1004d0a9e1538f8e8637517c1ab422f833e055c7748351046208bc27983ad1b3e044400b831a875316241d443b98a5e1c1c38483788753450c47180c30bf20bbca5a43a39a66199c196409187be1ee4048439f951e06f45f6438f896e1e921abc5e306e6113c40f40cf86061c641db811b099e14b40678357002e00942bc912b1c5e0f521b7c3b7099e008c00b91531c5e128c38087e3164d0d5e18183b70a5a033c0118017093e128c71784eb0cbe194c4338187108a060430b86830ab90d1614c8b2720e10bb6294871905662e04456858f08c50b4e1478a2e857303ac152c525096e1adc38c867502d2287400e4293896e38dc495850d01423fac32a8cb884bf00647ed4245a872091212dc52700f2166c2cb8190848b149411c824389861ada11cc7190cea1494941801d00460c044178a1d0dfa13f49b7420da506005c059420989da14a415987190cea29244de8b112652082417e42078e3219d410686fc82c350dc7bb415f85661c6412240ed854a2112020c041040e4312021c395221d010610382390086465c07682e5008247ec0af910e80d3155c08640418086134c0768041027e058403482b9205e198c92c8c95149a4d5c43b83570842101c27584ed170210da034c0410e0e010c07682e5040e3c9c11c8f8308da01a211cc207220903762f480dd0ac2043a076c0ed040f010c0298041040e1312076c0ed2189081e344869513ea139ca3240ed8086014c02084d101da1314344869513ea139c5a840ed81da01040218f8309a224ac34a8d3081db010c8cb80a7040e010c8cb8041220a1c1c1e6806900a604fc26881610c5629d4169881901d904d63e090d48087010c93890c480a3522453040438086531c02192530082153402180511f9a145c383813480a30064028413585ea308c737925a80a301447eb406b94fe3f1a028c0410e0e443c73e890d2141010e020813f00a2010c09a90ee8087010c0284069a22242844158a1880a315340288fcd0a2e3de400c800521f5014602892711f050146022854d003249c47eb85f1221d010e00c806480830064021804121a9010e034806b00a2010c020889b1fca014c262828f250e0d143878517073d010e887804180a2010412f805100860104862816100a60a4a021c0511e4e0584021804100a60a4c0afc3951f05010e0288f271fbe4414943825a8083014436380510472226c034815f00824a1c33c8f710e1242440218a551f8508e602090c482bf4334020d271008101ce28b85151e8901067c180511e4e058403580690e16057c11c90a100e612ec943804121ba16041b784e7131e1a0c2544041a16240040208a0884733c9c0b0870b0086282411c84bb250e0a3c3ea8fe284733c9c1ca415f85da1f0484b8043048501ae0288eeb22090146035805124a64312035c38f00a201a403593970472494c0af406b80d208e4028806b24a643ba0afc70f0fae32bc3e090de80d71964387925300d6496c1478ac31f6101ae92d828f18460184035405182be014493890c880a3057c1d1816100a20a4c86243a382be0e8c7b5908d0086396c11c80690e1239941d48ea91f790ea652a83f1250e42ea1d1c15f074649c47b643a38cb208e4034815f074649c47df43a3808a1c2452a861f03ce4a1c862439f8a7a23bc4dd93be82bf057c1c7d271221d0d1630f912082bf0d140af8f78856f01044a2415f84720d140348161056e0e3c028829302bd0e3e9388fc9213247ec0218a0921e10ade93882b682bf3a040af8fc8856f145c05e82b6868b49c47c192710cb23f5c1c7823885db0bb43eb8d4e8487437c7e392870486295211cd0cd223643d41d1839f035e4e5c11c816100d21c2c92d828f07522f245f480ef01e231741a28c8e87532b0c7ff42398cb205841d1804d00d2466c0d584eb01660e7c1d48c23004601bc087810d0826101c11c8da71dae18ac2dc81fd08aa08021d4c04d035602cc0b084210836044408682390b6e37021d1c3a31fbe019487a43a3a236441494380bd04b7096c88c439f80d21c2c873845d0f8231e461a88b3195d) (ReplayFast.packedGroup 6 0x1844298f3a83470054049815f1e0a065479b8f29049a21420cac0152929057e0b78093002a057c794943906d24882059c5250cea4a0c26180b31ff105be08580151e71024e00a810b0a5e024c18580651dc5024e00a809302de03ac0ca83ff1dc5065600a81951e51005600a81a300c6145c08584b3035e007c99d41af802a068c259810b1c3652920d1c01503462e74386810b0a5e0c2c032803f096606bc7eb8fb51fc61454219853b17863d0c476863f250620d40e282db1ce9071647588af00d646aa0d7c10b0a5e0054185806511f9068e085852f0346005200fc30b0a5e1c1c387801e83470c2c2488642832b005476d80eb00220054049815f287250dc7828da31e6e3b8c8d282391df1057e0af80151e51060638c8ba082e7145c0b9415f82de024c0af82d5035e08320b9c5151dc905be0b78093002a03ac1228f2882df05bc04980151df23c741e78f05031e14bc0ca8ee30a2e070400c8f390302002c0048172832b4eac794418f9e3a3c140c78ef882df005478e815f0216024c00a8011092214bc075816f032a1c7c6d18f391e1e08fc11c886a832b120c79b8ef91e7214542ee83cf0d6213944738189113240cc166823d1e1d05be0af816f03420764602894d003602d4227862b04c905be00884910a5e05bca1c886a82df005408580110126057c79c8ef90a520f3c11f8f0f05a21c641958c2682bf042c049801500223b6c09c8f388093072c02440b380c20ea2049c0151e3100d602a80a1034a4f1c05984eb0249005601a809321a614547338e63002200fc259852f0216019486a8fc3077214ec00a838a821714bc00c41098a46090c1bd4093823600d601a852f0126006415c40e197ee27840fb838501c1024e1038035002203ac08493ab16f212cc241910d01261ac40ef81e920f2412ca49942082132de40f88093974a01d4012801701960c0c9d58b79266e0e6c049903305a20abc135833f065d024e25990a1047e1c641f790de811703ac0af40358a5e006410380110966120c07580351fae3f940458fe30a2a09147d08fe70bba1c2430f9450811723f401ac4b301d6018c01a808b0216145c2978019007e12cc0499089221e409c09e927725a6404c82d861d02dd024e01f84b306ba0714a1c8e951d320bdc6b09110811700d4297801901d604240499121204e022c859871f049640ca045c52f0032018c259848301161a6c9a5409380c600fc2598093032a0b449cb894f092e18fc38c8a4926d6256c361419589064284358824505c9024e28b803f00c612cc324917b04e2024c5e188d311ae0d5414781370e0e450c476818903422c445c2933f269607340df82ef0c3a08dc1db847524624a0a084c52f0032529401f84b301d604240ca82d1126240cc4a784970c7e13ac294871905664b3c524821d06660ce417e822b0df1042603185170a5e006401f84b3090619248bd8bc3129e0d5438482d50342417481484fb0f8500d603184b301d6042401a810b82160d140d1885102be44320d1c063068a03ac0af90788217145c01f84b30a5e0064031832d0c92071414b8bc2806b0154031852f003212cc8cd8e2b03564e7427384eb09da0d540858ec9221e1c6401a410b890645ec85087190cea1ac437d82e5089e498a084c52f003252940d180eb06ae015408482d106ba0acc08594392095042e0318517007e12cc241927510921a7c24b863f04de08ec085435da87241e2084c1a306ae12cc08482d503620d740e2820d21410d768be90628347145c01f84b325aa06fc4238b85026e2124955829e821304240d181c58a2e12cc324917b0126234c46b914311da0712084c0630a2e00fc259848320c6042481843578a5e006471581ab06aa0d5c764837b221d0d5e259917b214239241bd43558a2e00fc25988d70d3e23b472b835c868b418c42890b0865b422442891208497092c82d42e5a1624a9c81b42078022081c259852f0032022485782b9a756443a103c0eb0572081c181876d1f0601e438c867506aa2e5437e84290cd5081e29683031f0601e41038b6a85730a4c29780190022120c0758f431f063e447c780630d624a9c1228f56852750e47c1416f837e2cb2008c0111e3205bc00890bc82df05bc00882bb218905be0b780111f860a4c297801921aa0ee486990c51cd2016428680a101d62fe40b48589071e497459b8739065a175c81d81cb09fe435a149d0c51cd203ac149416f80223f0c08d816e8413149446884b917f205a433a86631702496403d85a30b4e16a489586a904ea35fc3b7416fa1a614bc00c90d51ee200e43af411ba8724312008c0111e46004415c8f288023004410490ef0a5e006488780eb02de3f5c1818719076e046a0b7d29b01d6405c74d80630a2e1c640b79079027a225482586ed22b2437c88681990b8905be01d80630a1a028437282e52322412c86f82d101a6064c1e790a1119205bc88689850a521954470831c841314bc00c82b921f6004407582b90411054e0a988488413082483993ab1f9a145c3c188e9228649d4122904484130d1480893ab1f9a145c122871927563f340318525208a034c1ab909b05a224c481982090312232487c4357a08a208c4ba82d521b60cac1ab4345a7563f340318517233638ac84d823d137a0bbc60680c2859f01642868525096e0e3c49586b70745))))) (q (q (q (ReplayFast.packedGroup 6 0x504410582930142013402382b112620b4427384eb012a39dca69843102a20594011802500e206a413581f3005a0cbc24783230ae1025649884e705a240cc158804d01424e7438f8e2b0406033c69680950452285a067c2b1004a293413586610d2615f2023c0cf0526002c02682bf09b60264030833b160a41e42419411214219240258fd70a2e011c86f81a901aa054c82540478016013419d88f5202e428426d80111daa04dc1f2834f083a3e9462c85ef008e317a06ac5172586412a04ac4eb17b60c2c1058095029a08a4113821b065e0994309812d0645033e00582930187013419d80b3802243ba047c01100164a1c8774043960a002a00fcf7303323d3200acf770023002c008889b002a02ca008c015003e14bc008825e802b002c938852f00160054020800d011e029c021806d09a63a6c06190a124b21d8c40e902f2272521c2788429088e17042dd91110db620940da83628187002c021852f002a0104047907901861c3474d852d00da4b744218841157e26ec39288eb02f2443440b9017032e536c2b39110811f14bc0058015008200347c180430a5a4a3c065806d1d363372021cfd7003f0044297801f002214bc05e808f0032010c061c0152189023e0088f830186005404790c5033a4432061c00b002a14bc020800d02bd023e297800b002a01047044053800a41aa00ac011002a02ca00fc019221d00560059271001650447eb800b06da002c9388015003e145c0679078803f0054005852f0482006400f919109a2035c7f9892b0e5215fc2bc84d100a60afc38c94531daa194c53c807100de059493687511c5e0bf46d587e507b60cdc4598d78808f1f04888401f801614bc12083ac802b1cbc00540119dd6002e00a800b1e46002c79480110a2a002c79b80110a2e002c4998ee28023002c79480150022011c00f800b286e00147714047808e002c794404780160aeca1c8edb001605cc00f801500221c3402384b7125618fc01e404780163b8a01ec2f5011e4572013c56b02f9002e013800b1f06002c06184cf007a009c0238073002a004400f86750a4a23445fc93230d6e018407c866306964964276942d0b4e1a8c354813f04ea082406a87e5054e320c653870526322d0417788e9137e3d2207cc00b01862344030803d004e011c03980150022007c38680f902563d9a07cc00b004e3d0c023c02700160f9c061400b808e002c01e80f902c20054008801f134643f20b0c01521f103e600a8fcc808f002c01e80150022007c386804708da133ca18892b0c7e217400a8011003e1c340ee8fb0808f12e471b892b0cbe411c28680590016028401e80150022007c386830b0cea149446880ad0d6e01840ed813f141e38bc1b582ef01f2011c30f8fe70e3a42d2023c0150022002c25c86750a4a23440308bf90a1a38dc185892b0cbe028401e81db0d6e016409f8e2f015a283c2eb942d0d2a411c2d38653050a1ebc3da836b05de03e428a801f263223a40238fb51fce0a5424e40f9803e0054008870d21621c747f1400b8016005407c400b807a0054008801f0e1a0c2c35e84cf2862035c495863f05761b1c83c81d102f223ac476887d106a05848509017052a094c09e800b23e500f6a1c803c82bf3a6c8ac403d804e00f47c140d5915a2e04895403d802a004400f830b0d7a00f413490ee807b0054008801f0e1a0034877850d22b2133ca189247125638fc0dd8dea804f029c00a8011007a007c0138394807b00f405380270072444400a8011003e2824886403d807a2e0405380c300be133c33184a109da41c430c80150022007c01c80ab108626ec0138e9722224cdc895828d20f214c4705829b0a56029c1778b7123124cd40f581f124ce00940da893504ea262c186403d814e0054008801f0186009c01e9079007202ac42189bb0e1a44448508461279d00f614681e10c56532401e82ef14b2005c03b8e9724ba0354275881925a103560128017099e38bc39f865316f900f638687a92141009e00f8015002228ac42189bb01861c3425c80d52872009c331834b24b2139c27686b7073a234433a8bf900f6169c35186a9027e0a3c13a912b062e1f9442c4027945620fc41a883b2286210c4dd80390e1a057c52a8027007a42c450490b482bf00e47f18a091fcd00f614a93cf08ae00f2085c0851769035615d80c3802a43bc00a8011003e50dc0618f3f28723dec4d18f7e8187007c00a8011007250dca1c85f11f9e28247e9403d807a145c0318b8511ba295200fc01f0167042c887404782d202ca00fc10b1e72057c00f80590a1a02840858195002a004406a830b097224ac71b86530cbe0e3c2928bf901d21adc2d3828502d2283c220836b0f6a0c2422280ff2249007e00a815f003e035429784b90696496433184e70d6e2fe4a1c86750b4e16a42d182090db6068c651401f82160054008830b032a057c1738975008e50e400f82f500c6145c06186cf10920a5455f8a2b1ed1011e7a38fb914560a544bc883f0c7e20d48388f9d11a2018402341a3993a2f1c64f83b10c95065603c88d102bd05be87c90db02f641120afc01521f6057c8ca8015002250dc0858f7d1fa20bd4127415f802a0044a1b810b213a3f4417a829500c619a436740938e121d9447588af22b9005600a816f0126057c78281951e6e3ca40d184b1243e) (ReplayFast.packedGroup 6 0x26ac8d6830905021bf2023d2711db500b6045927103ba05f40b0802d01f2011ca1c82b9121903e6016821d043605f40ee94390472065407c8519009107e612182528117022c0fc92711e7250e478c82251e6d0c36317822c83f3022c18692711db63ce40fc85090c5e4e0a0fcc4bd0a1207e42cb862907a63fac38386e90c2a3c647828f3b037e314a0fccf191e0a3cec79b81c903f10c36938809281170c2c04542db8032147c1f142b98e0e1c2c1bc4141835600fc16d814111b620e491282b9264906863e081a88173068418580eb0e320b542398335067202e427384eb09da4e6c994912885471cbc020407380e605e2120c6b105ea0a8a0c9c5051b9905b639e94f88287132c28f85050e2e152433a824081a714640a1816d1919004e1e785dd0a32034c0c9879709ca21a4009947685af1cf480242a7897e03a433a8717207a4584351422d8e2e4e0c276851f0cea0b5c9ec407d8e2e147c33a93d90d7e01f4116416d82da212213dc6b30032141c052851f0872179c13d826f01b6069418e830c818b1464137914311c603142fe82ef0fb20a9a186d1cd06620c9217cc0a5159206e450242a38a32177415192a685ef063408d42b188c21c2c63c402b80564fcc0c341f988c21c2c82041598a3e12fc3e2412b832a05cc44a812a80e708fc00a4071936e13e2037c1f90e360ac428f84d922a251d46ff807100de056403941f98e36136415f874309c207e2013c35b004d0bb693880b285cb06fc0e081c91df24b5479b42438382090a169c0671b250b368f283710ef61292091c0a502461a5a001c7df0005093e9cb820683df093c0f742b9826e0b4a11cd439047103b60d380ec824b069409240c18a320302120c4b504810ade27e830e8137177c04d42a784964aa2110c3830441093612692e2843f17949be40298052087a14bc64700310a4e1bb8018851b09342464285864e006213dc24d091509d6628801884e3453c00c426f8e260062135c4cf0e7d09a653a82f8824b0294092401d8e320072133c52b074d097e22087cc8247048c03f4007800e1062129c16b0339093e0ee813902f9093628380188497147c00c4243839204aa120c51b095650b400b937e847707240e08f588017002c13340f5801603d2115c00b124108a60058e44844f002c532421d8016366a10dc00b1b3908360058eba8413002c75942078016439a101c00b1d6907de0058eb083e7002c75641ef80163b620efc00b1d6d07760058f3483b7002c85641d9801644220eac00b223d07460059084839b002c86841c5801643320ddc00b1f1506de005911a835f002c75741a9801644720d1c00b223106760059082832b002c799417d80163c820bcc00b21e905ce005902082d3002c80f416180163bba0afc00b219d054e0059068829b002c840414380163fba09ac00b20ad04b600590348257002c82a411b8016414a07cc00b1ded039e005904881ab002c80a40cf8016427a061c00b1f0102ce0059104812b002c749409380163cc2026c00b1e05011e0058f168087002c855402d80163c3200ac00b215100460058f6e801b3f7c005c52f0032002c938910f001a002c2978659005a050a006c02d002a002c021804700da01340499283001614bc1858041103a00441a3806d001a1c3480789b3157e23ac0bc90f1290e1d8a049c00b002a00b4021804700da4a0c0268011002a010c0168047068e002c036870d21324b744218841157e26ec39288eb02f243c42958817201e065c0db90f2809b14bc00580430616010483c8015005a011c0369282808f14bc005830b008200447e48fa7250e039c7e780471f2e188415b4043808649c40054043805a0044005827b1f9100b600a8517000a002c9388015005a002c2978041002242ec83385170ed6488a016c015016604e483c851705da488a00ac00b24e20054005852f016619647eb4015801614bc00a8041005a010c04a819d001649c48864043801649c400a90c4803f42e409a90d6802b005400f800b009a0ceca088fd6803f002c00a804d0676007c81981890126010c83c862129a63b54030940e812700b400a800b009a0cec886401f805a002c00a804d06760c2c10582bf003e010c83c862109b63b540a88165013204dc0308071246e41fc0c487072436139c039c4ed1b55007e00f848300165044026833b08da0c2c10582bf21463a8438c84db11ea19bc04c8d8b20320c0403083371046111c22182f3030e413200fc0c300150056005852f002a196400f92711e81007e297800b003e010401683b900e6024c0f78f6d20f205e483f81c911e2018443c902f158e3e22049c02d002a007c297800b008201cc1dc809502f2035404988ea812b38240054093915e0752039c00b24e23e1200fc00b0a5e005432c8095019e01cc7a1800b003e49c46da83cd0e320724310800b0616082c15f907f02f20184478902f10f204dc0a88165042e0bf422b9478803f002c93883cd03921884005907f02f20184478885b205e21e409b821324e2007a039c00b24e20054005852f0cb2025406a8649005a01cc0498f8881ab002c9388f64819f00b47c740958016010c70440498bba012200ac00b24e20052047c17b2061011e00885150a2e3f3a016c02d011e14bc0059287023601947eb922100164a1c297804129b900b6005852f0616)) (q (ReplayFast.packedGroup 6 0x18ca1a88491096218c34f8835006602e42b681348173018c3648207286a212434f884b106a00cc4498863039203d40e3811a80670c2c03386c900aa069406d82450065012e0028081017a02e483280350a12267c07c91132246434c858870b121900d600280bd009600d40fc40b9800a06c402a8081017a0724832804b0a121c5c05d899f01f603e405c910f0906412c12090c48173028402a80fd0362036c68a81250bca0adc33b86710c721d440919208809700d40fa8194806700cc4f240119ec2008402580b9018a081c409801081733e3c05c8a89286a21240e48f911eea475c7ab404b9ec23e3c02580c70041031638b80c4818f50d4424851909063e44a5e8f56809702f400280690376012c38b81751f2103160a88f9080d3069c3ee84fd108a11340fd866d073204c41b288611415012e0dd871b0a3e4ca405e8005034e1f7411c8f828043001405e80c7003209bc28f80210d9244d4150808f0096006428f8005017a023c13782a1226a063c79b80190142001489a86c90d660064283851f0872175c27c84d500d1023e89a805505c60b7c13d404b9e0e3bf40478efe8043031c76d8f610032135c28f945b000a02f47b8802108fa13e402581f504762a240dc8cbe8097006428f826f0d66141c26b945b09f211f417c8439056e175c0ad804f265202f402581891f1e01a6142861d0392031457a404b8bce036c3ee9209039e1f4431b86d880433e3c05e81f30476006426b82850c3a147c137815b009e141c3598f571f261774062887110f651f40c48021049a1b6416e863f1ece08f4562804b04aa0a3c1a68068804300843e480dd087107ce0ad804f0032147c359826f2652141c05280db034e4a7421c8359241204343ee82b7039e18dc19e8292821f19c40e740c783ee043c3a78f050e9e3ce408e874f000a07cc2418f371df2177406341f38d923c6208ec005017a00d2063cf3705ca1464063410f84163b6c7b08f911f1e1464087823b09063d5c0f98f70821f3e447c78005021e3dc47ba845b0a3204743858f92821f036c0ad804f253a069c087856b1ee20a1c7b3420b83ee3b6c185806700de00120fbc2ed012507ce2ee80c78d620bd47b18ef51092031a0bdc17b0235065631886db17fd04163648018800b001405fc64d003100b628493f8800b00b4002808b02f100b60168005202100b6002802d0c1205e2028c3ab040d00b60168051000a00ec08280a9011320ec8a190f9286a41ca028c02d000a05e426a8f791fda42f487c907300a243f2002c00501160222002c005204e02240168005032a02fc0f9927f017a0c3488741f380c644845fe9088832b182426a8fed224243548448051224902fe0028f90811300140db40539d7202241228030807b1c6c2a8402b89aa1c5c9a9872b0d4d0016015808b000900ae0028013a87202ca002c02b204a004c28c802b007a0014803403d9bde04e47fb91a5202e09147f84013802600ac01680631be237b47a784d51fda401c814870b007900ae0098717005a014c015803f017a135405f90d3015621048868725061a421c09e81970aa2448c30e8ad2817f3b0c0318139210e26cc886883b048a450c89f872720b1014e01580130e2e147c7c78509239100ae01680130a3200ac0318bfd227a02fc0298005017a0c3486240bf861604e40339031048a41e2015c02d0056004a038ca0b0cc21a8a015c0bf0c121c5c24184d500e205d401581950a121c5c28f854900c6020405e867501d21adc7fc80f9015a195c2d68b810d5e1aec35192a70cc238343a8402b89aa1c5c28f85090a9214640318195250603a401186750e2e147c05e8fe916be175c1e48187005650a20cad07900a244420bac1511ec101c626a87170a3e020405e8f7120d6142409e943503921524424884d0c3a218c39290c52502085c07c8071207502fe93f84d51fda02e47ab858d02e902e61858067048a3e0a009c1690026065409c80738346146400281c4802705a400981a280931ac417a91ab123e450c8c080bf16b606fca704013805a004c18582b900c607dc0f981a9007b1464241824116be3fa431d803d0bb6176422e84590c8a190445f4013832a019c0e2820b00e606ec08d80490026093a039c1bb0e3e02e4039820684171c6425880b30a4a19d435b8245003a02b450e8a0b0f321a8c33080498a32046c0248014832b068c0168195029a01440d4419580ce02040ca84b1016607142928675264602b435b8719003a0e0450e863102ce1aec35c8a0b0f3209a43514195807e15cc0a64051827a0724a1a9235154d00b6028802d1e5105962848de881171c5c1e54051805a43bc016901700a200b40458ab720f1022e016816500a2022c88789b3108626ec8628195222105f6886817d2221065617a8530811702f4044871b09621544a1584ed0a3e022a0b2c02d00a21d3c7c14151817a3dc47c78f9303921c2c2308c0318f21cc44aa408b8616082c15f8ed502ca05442e3946d1b55014601680b2808f068c940811a805b49c479192711e72011c938802d0116252c0ca821b1e1e014478c421b8c7e0a9a0cad27106160b4c02381390a4a00b404584bd0d6e3c3c96e883b22864f64a1c823900c2030479b417d839251f2023c047011600b493880bd01f312f47f680e90a12028429287170cea3fe4a1c93830b5a) (q (ReplayFast.packedGroup 6 0xa940594035a50e02ca00fc50509923c4a00ec20922b1000e002920f029a068c001801f000a072401a803d05ee007201ec58100ba036c01e818904520454103809306c250d47a58014807b072400ec519003900d6001803505ee046c58b883b262500d6002801f21ba13ac2c0898f09a2056c001805d017a036c2f981490226062413091a900c2463c917401f829a068c00182ed003e01a40b0401f839214640cb801d8446024a001c00500064a6c0dd400383ee06ec0a680050102000c09583511092218c02381688007001405985b1040e001425b8e370ad605a40d781a3027a066416794350016000a002c0bd006a0014008801e800b05e400f9439003e00d400280bd002312f4317803d0459001600c81b7006a001402580190022007400f805303460d2408d4053845e06fc0eb81d314560464421883b03be057c10189932286114415c8b850086137c942401d8022012c03180810032120c01a801f0a4a02f4185813901d608340ea87190cea014c00e813504da2872025c019006a007c00880a7000a012c020809280972d1c0f74035803e50e4008803500960152034d1c5286900d601a801f00d202f403e4069806a007c002830b00ce013638d8525097a1adc9ec86751ff200740118017015a0c0450e89bd14164e0c0ac87990b5e1a8c3bc8112806b00d400f9439009a02f40fa81f90329013600f84c3003200440538005003e144429286b701d201342f1859718ee3fac9bc86f1002e01ec30d81ed035e0a6406d843f073648ec1af404d8022012c0268207029a011411480af1076450c0d194350125013600f85250d6e006400880a7017a00140258511014a01fc03484390bae01bc026819d00c6146411c8fe902a501be008801f2506068c030883c809749c400f4049833638b200fc01f0e2e02ca00fc0bf0166022c00f40378296057491d82fd1c2d00c63ce867f07ed007e05984d5009218bc2c584eb000a00c40cf8341003d00c601b801121be4434155904a803f1354317858b09da13ac0ab851f006251bc00f855a8093004401b90ef008a02ac420872521be4444886817720f100de05984d50a3e004400280bd0092055c31781ad0b1613ac276804b071a0e243a480eb153a0d040fe803704660f7422b870105de02ac42189bb06323a943858eaa809743bc0598049000a2adc008806f0096488c41d91431e5a413c64691128097001400880b3009601240d68ab702ae02f404492231086220c86290a11e5214044a4829504ad022602284d50c5e162c2768a5b02ae06b428f805b06c2530c3d6856b005e04cc911883f11ae126431f86270ffd01be26a862f0b1613b427581570a3e036ca3080311f46007e00f87e9051101260258011000a012487780bd00fe01bc044407f834e1f72024c005002202cc02590ef0a3e02f403f80490113488c41d9143221a0d44794407f8a3e02f4024806fa0f2029c03f922310821c94037407f828a079a037c82502f9012e059800524fe012c04f801100ab3c8c0448a2a809702cc1858011014e0014033806f24fe3ca4911883b221a450ca1a9078809301a499480db00d234540d3804907ba1bec144867124760d9416c8751139a51742bd821e80930f5c198817e807f06241944031833e4e6a00fc4d514ea0e6c3ce901b1601004600880050062007c31793bd017a08b47c14031802249fc00fc011003e00c40dd4035803206da018c00502ae27cc08480b2803f004400f81bb02f200d40188207038a05ec0d14031806a120c0028041003200fc0ea81cd03ba04d428c8063191a4a9c42586af106a00c40ed82951ca20764258852501d219d400c81cd017a0bd49e087070cad00c600c81dd02ae1eb40a08023250600c201fc035090607140d18241023500d600c81b7006a081c00281ab0082001406d80190126018c0e281a30572146431d8b5f07d2012201ac00500aa055c6cf834d053e15ac02080190f7a00d40ea81cd03ba076c28c8295007e08f44af916f04a100d60e282870029007e0bc8019000a004405e81bb1c5601549ce8207003e00860db81a10236008400a401f80aa4e740ab81ab233613ac715830b01d6206c2ad844d27360e1c1c1815507be007c3a282470d2e091403f4011817e00d404580350096004405c811d017605bc85e40bba0e600140d8850926e6267c05d90ff1e4a430484e851900c60a549dc831481770014284899f017a43e4660909b1a6a4aca05cc0111ef1012e00880350d923de201ac17900230044019c08b0025008632483cf0bed007e20085b70551004605f80210022007c01980350a1213542c5861d210e40c4031851902d61774060884d120a17ec2c48ff920f100ce0198081000a02f402580350fae02e2025c6c9029900ce0408005017a047401a8509133e03e483d903100c6146406085dd10920ad483e401f802200840408005017a012c01980350a1213542c5847d09f21f5c30e801f21d202e40fa912120b2448c0e087c11a4902e628484d50b161c5c02a81a50fba02ec05c812502ba171c2dd85e526560adc2f38a690cee19c43a89291247640343d1401f8fae13e423e871700aa018c24180bd039250d44268725042e085409b8189017602e40fa84f51a4a348c00f86c10e164a9c82e40b980aa036c3ee812524124cac08782b680671b240d186c9040e) (ReplayFast.packedGroup 6 0x135402b800311121f5c0338521008200bc3178723004a44a400e935b002500961c387870f120094767401d80061c8c025802f0a42010401d88890fae01240338221073644a43ce801d2866275416b87790eee0f741e385d10b424bac18f83df0f760fb4876401d800600bc0338521008244a4110839b009618fc31786c90092504402c801d21fa43b48458f930336011c6af802703790076001804b0c7e00ac36488890fae00743e093ab21bd0076001802f00ce14840208221073618bc015941100b20e7c06d835b10ea4c842d1818904fa3e0c00e8ba88097000c01785210082000c033852104421c8c0a7875a8093242c001404797be01160858bd28077000c29081eb0606230a015c0030a423cf439180032756000c01d80670a420104444802f04422e9418183b70046230c1cd9129235e135401581810f3a0fbc27584ed0c7e48f43d3844f02e217440c2856b031243ec6af8f90807700ec0014041800601d40f280c8807f170c1f0402f8006148417f81e91185004e0018303005d00465e48bc106262eda006c0a3000701040068acd008e135400192230e9a01ca001c003001a00440304003800601fc009807300a6013403d8041001a2b34023807100a2051c02a4013809a00340338012800701340068067000601cc009c74f00d20182001c07110860284043800d09aa0104566804700a2000c01f864900960dd4009929c807f013403d80a1010e01040068acd008e0114080856b06ea522c0254003809a01ec05080870112012402a80030e1600fa024c053009a01ec031845b0112028404388410e4a210c47288c7137600340208acd008e191402a80030c461c2c29a80490e76205410c82c904f20922026c041001a019c026806080830104038c08b001901a600684bd0a1203a428f86b70e2e19d47fc80f90b1602b432b85ad00e1010604d804100d201440238061014a01f400640a5a4e2016400684bd1fda49fc122807300aa014c03f8623027a467a050c64d0019026e006814300c10106020800c80b34b9c02c408f8a4203242a9830515f500c61578338803f48ec00f402588f60802002c005004a18d40064025800a021c0128031008e04e4006862d045a0182018c00522ca0032012c005001a01cc38b8bb0800b02843158031011e00943f181e1299200c4964809b000900960f094c900624b2489882650bc2177c0528005800a0092018d2b9006200640554031806213ac052c62d0e2e2d9a018d2c9002e008c0f08d3d014a02bc31680cd00620c6c033831102c608c411b94b308e22a62057c28d257202aa052c62b051a4ae40f0852b0c26169405280ab80ca05e2052c1e1019a504a050c067035d001603a80170046078431594c90a56058c05081af0009028631587e703c609942d986e6804b009400b8b271c5e2df4135409f8886100c048408f8a42354a037c1f115c1019e020813f0795010609f84d500823eec1388ec506fe0c2c1c4847f027e389c1588ecc8083147c09f87490712083c732806700de0c0c26a916707ba417a01dc50511fd00be38d8336805b114c1404009803204bc0178063020a465403d802d013e023c02c804b00760022017c8a900a60b84149826f049a1f24359824b0a1e02849948019005e0e840208650805f02bc055808f027a0b84149826f049a092c00c82db0d0200bc05240af84de0b8412687cb052622a4125850f01421acc21c9329087637140e7863705b502ae04f8058814b014403d8055031601fa004c295069e002204fcde70031023e00c863500a2023c016c05304de092c0168018811f01a489a806300321b2403d81ff011e09d403f861d0ab1002600493cc812b1dcc12f409395260252035d43701a9002609e88811106215c41b80f7001247ca001c00300d502260018e42810f000c7f2407f80063e8203dc0031f8501ce0018f4280df000c6e7406980063e6a031c0031f8d01860018fd680b3000c771405580063f9a029c0031f5901460018fe28097000c7da404780063f32020c0031bb100fe4ef86ca801b000c006403d8046005c0864035997a1fac65d40318a422a12017c7212621007e086803f0225004e07685bb0a95001e20683730369001605182828007001400180070c5e064a003c019036e004c0d1802f000e081c00f82ab023500be0d1803d0396001400180350516008c06c802f0b0206b41a9805d02ae102400f8019017a133c923907111a2139c27680290ba21e1c348867f006228741bc83af087a300a01ec01f023500d600f800700060014151803d006a046a01ec17301a6058201ac0070aaa068a00ecfe11085001e01a80070376028400280590006010405e943901fa0072003c035000a06ec2869247000a143402c80030032133ca1884a10c7e01040b481a3038a024c00a85190572018c14a8007010d00d60028665000600f431587190b1e00d201ec0050cca0a9426780030546007c01e80d7018500f60dd811b02d2068c0498059273a014200fc003003e265c059401f803206dc01e8073003d00f601e8004806b45640dd401f8376001437280038096000c1ae80190006007ca1c81d8803f00d40238093003e28ac42189bb05ea14c40d4401f803e071201ac0350005011e023804b800645940024047800a000c0dd8209035e456200fc003000a007c01ec30b041e)))) (q (q (ReplayFast.packedGroup 6 0xda031c0630dd6022a04ec04100ba0e6a047c025006a015203fc07f090e0162040c08102cd00de040803680b3023c02c407f80fe016204dc09d00b102661608058812f0ab402c409582b60162034c4d900b1013e0278058806b00d402c4007800e06f2004c7bf0011019606d8068804f009c0324093804e1842048c0250a9d023e01a809680ff00d404c404b889200e61dd8042804300e401093d9009501a601180d901110196300860700d200c2030c4bf00c10066059801900ca01fc0bc408d885a10ac1b0800a8007023c001408b9172000a003c007000502260c88002810f09f4001407f8576000a000c0010e610036006849280fb2efc001407b801a123a03cc001105901de093800280eb2fdc00140739c16000a038d391000501be13b800280cb000c000806480db50dc001406b95f6000a034c00d08ed018e975800280c34e4c001405f80024f5202ec0cb0005015e46f800280ab4624001405383d2000a028c0770005013603a8002809700040e24049860e000a022c00108f9010e000847e8077000417440398002431201bc001058500d603680028063230c001402d8192000a015c5530005009e2958002804b1484001402180f2000a00fcbc118e60214609401d801a025200ac00300ee09fc2a9401380020e0c3a9400f801a000c24d802d1185002e00082e680131fb401a40018006009c00182f10016004c00580190002002c0db40018006002c00e8025000250dc0674001800600040c6941100b200e4054883b227e00841a18f1f001e070c94088410e4a210c441800b002a05e4001805d0b020024a0880590002002c01c90710c7e09541a6801e804b000c000818d2822016401c80a9107644fc0109281001601aa010c00b0012068a00ec0090016068c001941100b200040c680390152210439280090016070c0158003001600740bc805f2822016400080390386063405488410e4a20ec89f8843104200242c081c7040e0d8400fc6db01190076001941100b2000401c8f1f01a20634054883b227e4a040e1800b02d2000c02d80010126504402c8039015220ec89f884310420c0c18580eb0e320acc14d81c7040e0d84a7494790c7e11a400f40158006000409d941100b200e405488410e4a210c441830b0c92485412a91370ece021401d82110c461192009c0130235002e0018f550e4614848d784ed0006148418180150041002638c80031eaa007418580eb06060a5c2958001014e004ca0880591c1601bc1108ba504ce008c3968181057a0fbc9ad83b304560bac01b935702f218fc6af91eb0ad6011443a81b28003000493f80010012009400583cb1f1d00be001825b04f900860108002804b000c0008521002617ac012807913c20644098827c804b002c7c1402186061c0200ac0030a42004c163855280171b2400040098e46000638c8009061603ac0dd802f00020824001893109ce0884168906f22da0e1423a80248003004c08d8003001206ec0178031273a081c002941100b2008416282cd03460054005816912fe0002010c009037605e40178031273a081c009802080630fac001402f800600bc00980310a4e088418580eb00f20382017c003003a0c2c07583a50006010c018801d061603ac0098049026a07440ed852d16f22e94065823d005e01d41cd906f06620b543578207079e4e842b640498006010c018801d061603ac009852d16f22e94065802f00ea0e6c83782d5040e41e40738ae5019d010e0018031003a0c2c075801328220754024852d06062de45d283a5019600bc03a804307360bec8378455066e0b5437e8683040e1a3c4958179022e08fa024d3ab000500c60db80030a56088400e830b01d601bc705839b06060e941f7820700262de40df81a90f82089c0c0845700620f3c08d403187f2230489f91812606071c11e812c805f0e1492b4009801206ea015c6db02d245540a64027861603ac3b6401380060c2c075876d0006004c0f58b788027000c018802b00261b6c318830b01d614b400c83030e320edc01782f3004e1bf4380867709da01241c0846f07661f5c10380910c150126001830b01d62bec1cd84690886389426e402780060034185801301d60c0c38c83b70a5a00645a58449004e0a042378511006f000c1818719076e1cb416582ea8063000c006802b0616004c07580090a5a0c0c38c83b7174a02dc065802f177e0bcc011801705aa22cc1b3820700621fa414080b1030900c6001852d0db618c438084ed016a027c305402b8e32000ca1b80130352004c00e80370db618c418580eb003200ac072851302da4b843d5803107221dcc679402b8006007418580eb0f3201243f4802b07ba00c40f4874b01c500ae3f4879d003a179c01591d3004f000c3d9830b01d614b459087e50cee009a024c013020500de00183030e32000c0099411009200dc00186db0c62144c072827325c21eac4888391070200643e6801702ce1f5c3b987750fa5012600981a8806f000c2e094110b6a087c1e2801d061603ac296802f02ce1e6450580310e021f9401b403b9e22084a018c0030ea2282c3388b20805f000c1c2839103ca2d5a015c00303ca037a013c00315f62d5a012c00312620b44273906f006100762cf80028027000c0338521008200bc110801d004a0e6c894846f0025009699b8002803b) (ReplayFast.packedGroup 5 0x104033839b00a2000a015cc61179e03cc649402980961e7400c8025000e006c3c380050022003401f809f00ce003c283805d0092002c04e839b036a0134014802b005a098c12c807a80971e743c3809f000e006403380250b1a012c024809c80970064012809f000e1634020801b0f0e004403380590b8e170c0258035013601d404b404b80320094006803f013e001c2c6804103121e7400d87870022019c0258015006e01ac1cd842b089600c2025c02100320094003801b002201642d680870b86171c00f846120f1011e05380a8805310ac3f4804e80370efc05140058022003404f800700320094314800500ae16340568be501460efc3554011801a00fc04f80070032106c21280110c52015c2c68bdd17ca1ff44078bef17d6029467b4011807e0034210840f084a106c04f80070032483c0128079015613ac28380950522006c0148e3507c2163409080410306014c02384d50021011e00a83c31c9d004600c85510b8e008400f801108c23fdc07880a080530064012807909d6141c04a801b241e0a442a285430dfe1a740148077078a0202014c0470b9a012c01486850115006e00c8067004a00d40478069005a01d403f801b0096061471a85ab1d1a1a7404d40ab9bd2006201fc007001a00640128045015602448ff87d70c52141c03c803f229902ae00c8025015602bc284918b001d02be0558007008a003400c8025151e06f4056800f0a0e00ea056c0190c521b52055c007008a027c54781bd009d02a62e48c1f062631f2053c5c9100e1fb463f4091a3fe1f5c283809080e71084212807300ce1e2405287ab0f9a01743f387730ee20e6c00581110782133204ac7370e821f32024c455009200c203cd3dd04e600c202cc05918fe31f43f78c7480b3016465b8809194d01663f887fd1949013e5f78bdd0fe22fb2025c189023d009e04a804f00b1003600c800d1876012c61487fb0ffa1fdc61a8c31186e1a742e38547004d012e0068c3b000e006401280a300720ef41df8027186e1fcc3fa8c350a8e30c2006c019004a012c006800e8097001c00c802500f230d42a180a71852012c05183bd004d029e00c8079186a15146188507101e202405340798032141c03c8c29101a201c053cc3719ee30e203cc0070032009403c804b01460ef461b80271016150461840279772302c615808501350036012802701220034377860d00610296283802704e9001e3048018800b00140034043870e0e4c021409987ca008401c80a3077e104c20d8bb717962ef45e682950641025e04b80990735028e03e8042807301f401c40a198aa03bc5e2409f82ca006201bc3b504ba)) (q (ReplayFast.packedGroup 4 0x1e00c800500020034019878700ce0094032800f0a0e0174024923b07ba00ec0058d15010616e42d38551114a1a44377806f00a9001600c8001001a019c01280050f12001c0088065001e141c02e804924760f7401d800b0e8e34541b0802f2642017c2c285450dde174c1e88030802300143c48001001a006403380250c520294008801d00be01f40098413247600f42e9860f005900760008019000a029400880710c5215440068007004a44b4046801d0c1e174c08385ca803b1bbc018401180760032003c02500f218a40398090800b0064000800d004a001400386ff07c218a41be82050da61514032801d022a002602d800a800f106c022400580320004001800d00ce009424a80ff00fa01140098043007248ec00f84e8800701a40134001800a00440038019241e00940018009001e01241ee8747053a00042c2854300c615140944001804a000405183bd004612f42a08cf28047174403685a08013000c00880070032009407f80a300720ef4274802309aa125438b8085179a00245e7402380d2026a00fc08501322f3a001c011001a00fc04f8007003200943c3801b0f3a012c0148059009e171c2e185b9081a107c0da800300a601d40118035030e008457b869d003e11847fb802b0fe2324468e8bcc80070064012809f036a) (q (ReplayFast.packedGroup 2 0x1400d80070016019400180770b8e170402c85510ed20df410286d3072e045400b80888007000400c8025000a006c003800b00ca0034007914d0aa2141c2dc80030012044a001c0190002000c010800d27d2011c00a8036801f1c5c00c400b8002003400c8629046a01642a5837d040a024c2d385b50221) (ReplayFast.packedGroup 0 0x81a90002018488840018032182400c84d5013e0064000800d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34718 : (runProg 6 (evenMask 217) (s34718,get4 s34718 0) p34718).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h35 h38 h46 h52 h55 h72 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34718 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3276,(R (R Z7209 u46 46) u110 110),(R u1 Z3 1)⟩,⟨Z778,Z4142,Z778,Z778⟩,⟨Z1528,(R (R Z4778 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2411,Z6246,Z2411,Z2411⟩⟩,⟨⟨Z141,Z3493,(R (R Z7462 u46 46) u110 110),Z141⟩,⟨(R u91 Z971 91),(R Z4320 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u128 128),(R (R Z4860 u8 8) u72 72),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2676 116),(R Z6536 u35 35),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z488,Z3722,(R Z7762 u128 128),Z488⟩,⟨(R u119 Z1183 119),Z4498,(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨(R u101 Z1903 101),Z5172,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u119 Z2856 119),(R Z6784 u35 35),(R u119 Z2856 119),(R u119 Z2856 119)⟩⟩,⟨⟨Z666,(R (R Z4000 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1379 91),Z4666,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2158 108),(R Z5919 u35 35),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7001 u35 35),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3326,Z7267,(R u65 Z24 65)⟩,⟨Z809,Z4178,Z809,Z809⟩,⟨Z1544,(R (R Z4798 u8 8) u72 72),Z1544,Z1544⟩,⟨Z2444,Z6318,Z2444,Z2444⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3551,(R (R (R Z7533 u35 35) u46 46) u110 110),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1015 u52 52),(R Z4362 u22 22),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1761,(R (R Z4885 u8 8) u72 72),Z1761,Z1761⟩,⟨(R u116 Z2693 116),(R Z6584 u35 35),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u27 Z531 27),Z3811,(R (R Z7834 u46 46) u110 110),(R u27 Z531 27)⟩,⟨Z1231,Z4538,Z1231,Z1231⟩,⟨(R u101 Z1988 101),(R Z5215 u22 22),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2901,Z6840,Z2901,Z2901⟩⟩,⟨⟨Z699,(R (R Z4028 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1396 27),Z4714,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2222,(R (R Z6006 u46 46) u110 110),Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R (R Z7062 u46 46) u110 110),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3376,Z7348,(R u1 Z40 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4230,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1572 27),(R (R Z4815 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,Z6370,Z2547,Z2547⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3598,Z7649,(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1035 116),Z4420,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1851,Z5065,Z1851,Z1851⟩,⟨Z2755,(R (R Z6653 u46 46) u110 110),Z2755,Z2755⟩⟩,⟨⟨(R Z588 u44 44),Z3861,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4578,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2048,(R Z5465 u22 22),Z2048,Z2048⟩,⟨(R u121 Z2935 121),(R Z6892 u35 35),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z726,(R Z4064 u22 22),Z726,Z726⟩,⟨(R u91 Z1428 91),(R (R Z4740 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2265 108),Z6090,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3173,Z7110,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z88,Z3441,Z7403,Z88⟩,⟨Z924,Z4278,Z924,Z924⟩,⟨Z1626,(R (R Z4837 u8 8) u72 72),Z1626,Z1626⟩,⟨(R u116 Z2582 116),Z6464,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3665,(R Z7700 u35 35),(R u65 Z447 65)⟩,⟨Z1141,Z4458,Z1141,Z1141⟩,⟨(R u37 Z1883 37),Z5127,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2804,(R Z6739 u35 35),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z3974 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1350,Z4620,Z1350,Z1350⟩,⟨(R u121 Z2096 121),Z5742,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2953 57),(R (R Z6940 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z759,Z4106,Z759,Z759⟩,⟨(R Z1498 u85 85),(R (R Z4759 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2316 101),(R Z6168 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3237 u55 55),(R Z7151 u128 128),(R Z3237 u55 55),(R Z3237 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3280,(R Z7239 u35 35),(R u1 Z9 1)⟩,⟨Z789,Z4152,Z789,Z789⟩,⟨Z1532,(R (R Z4783 u8 8) u72 72),Z1532,Z1532⟩,⟨Z2420,Z6262,Z2420,Z2420⟩⟩,⟨⟨(R Z163 u8 8),Z3509,(R (R Z7476 u46 46) u110 110),(R Z163 u8 8)⟩,⟨(R u91 Z980 91),(R Z4334 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4866 u8 8) u72 72),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2680 116),Z6558,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z499,Z3758,(R Z7773 u35 35),Z499⟩,⟨(R Z1195 u85 85),Z4510,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1935 101),Z5177,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2873,Z6790,Z2873,Z2873⟩⟩,⟨⟨Z671,(R (R Z4006 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1383 91),Z4676,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2170,Z5966,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7008 u35 35) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R (R (R Z7282 u46 46) u110 110) u128 128),(R u65 Z28 65)⟩,⟨Z816,Z4190,Z816,Z816⟩,⟨Z1548,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1548,Z1548⟩,⟨(R u108 Z2466 108),(R (R Z6328 u46 46) u110 110),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3568,(R (R Z7540 u46 46) u110 110),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1021,Z4372,Z1021,Z1021⟩,⟨Z1813,(R (R Z4892 u8 8) u72 72),Z1813,Z1813⟩,⟨(R u116 Z2697 116),(R Z6592 u35 35),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3817,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1240,Z4546,Z1240,Z1240⟩,⟨(R u119 (R u101 Z1998 101) 119),(R Z5318 u22 22),(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,⟨(R u57 Z2918 57),(R (R (R Z6850 u35 35) u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z705,(R (R Z4036 u8 8) u72 72),Z705,Z705⟩,⟨(R u27 Z1400 27),Z4722,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),(R Z6026 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z3123 57),(R Z7073 u35 35),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R Z7362 u35 35),(R u1 Z44 1)⟩,⟨Z883,Z4242,Z883,Z883⟩,⟨(R u91 Z1586 91),(R (R Z4822 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2560,(R (R Z6380 u46 46) u110 110),Z2560,Z2560⟩⟩,⟨⟨(R Z348 u72 72),Z3613,(R Z7657 u35 35),(R Z348 u72 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4430,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u108 Z1855 108),Z5071,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6664 u46 46) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z593,Z3866,Z593,Z593⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4588,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2058,(R Z5473 u22 22),Z2058,Z2058⟩,⟨(R u121 Z2941 121),(R Z6900 u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z733,Z4072,Z733,Z733⟩,⟨Z1447,(R (R Z4747 u8 8) u72 72),Z1447,Z1447⟩,⟨(R u108 Z2269 108),Z6114,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3193,(R Z7128 u35 35),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3447,Z7426,(R u1 Z100 1)⟩,⟨Z929,Z4290,Z929,Z929⟩,⟨Z1634,(R (R Z4842 u8 8) u72 72),Z1634,Z1634⟩,⟨Z2592,(R (R Z6472 u46 46) u110 110),Z2592,Z2592⟩⟩,⟨⟨Z462,Z3689,(R (R Z7718 u46 46) u110 110),Z462⟩,⟨(R Z1145 u85 85),Z4466,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1890 101),Z5136,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u119 Z2837 119),Z6748,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z618,(R (R Z3980 u8 8) u72 72),Z618,Z618⟩,⟨Z1354,Z4636,Z1354,Z1354⟩,⟨Z2112,Z5750,Z2112,Z2112⟩,⟨(R u121 Z2973 121),Z6956,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,Z4116,Z764,Z764⟩,⟨Z1504,(R (R Z4764 u8 8) u72 72),Z1504,Z1504⟩,⟨(R Z2325 u110 110),(R Z6198 u35 35),(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3260 u128 128),Z7173,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3284,(R (R Z7251 u46 46) u110 110),(R u1 Z16 1)⟩,⟨(R Z798 u8 8),Z4160,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1536,(R (R Z4787 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2429,Z6282,Z2429,Z2429⟩⟩,⟨⟨Z176,Z3517,(R (R Z7506 u46 46) u110 110),Z176⟩,⟨Z992,(R Z4344 u22 22),Z992,Z992⟩,⟨Z1712,(R (R Z4874 u8 8) u72 72),Z1712,Z1712⟩,⟨(R u116 Z2684 116),(R Z6571 u35 35),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z508,Z3775,(R (R (R (R Z7786 u35 35) u46 46) u110 110) u128 128),Z508⟩,⟨Z1210,Z4518,Z1210,Z1210⟩,⟨(R Z1957 u110 110),Z5187,(R Z1957 u110 110),(R Z1957 u110 110)⟩,⟨(R u119 (R u116 Z2886 116) 119),Z6801,(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨Z676,(R (R Z4012 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1388 91),Z4684,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2197 108),Z5986,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7024 u46 46) u110 110),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R (R Z7301 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R Z825 u72 72),Z4202,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1553,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1553,Z1553⟩,⟨(R (R Z2485 u110 110) u128 128),Z6339,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩⟩,⟨⟨Z293,Z3574,(R (R Z7552 u46 46) u110 110),Z293⟩,⟨Z1027,Z4388,Z1027,Z1027⟩,⟨Z1818,(R (R Z4900 u8 8) u72 72),Z1818,Z1818⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6607 u46 46) u110 110),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u91 Z557 91),Z3835,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1249,Z4556,Z1249,Z1249⟩,⟨Z2016,Z5415,Z2016,Z2016⟩,⟨(R u57 Z2926 57),(R (R Z6857 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z714,(R (R Z4044 u8 8) u72 72),Z714,Z714⟩,⟨(R u27 Z1404 27),Z4730,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2257 108),Z6054,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z3138 121),(R Z7086 u35 35),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,(R (R Z7369 u35 35) u128 128),(R u65 Z64 65)⟩,⟨(R Z904 u22 22),(R Z4254 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1596 91),(R (R Z4827 u8 8) u72 72),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2568 116),Z6390,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z406,Z3620,Z7664,Z406⟩,⟨Z1133,Z4438,Z1133,Z1133⟩,⟨(R u108 Z1859 108),(R Z5092 u22 22),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2792,Z6678,Z2792,Z2792⟩⟩,⟨⟨(R u108 Z600 108),Z3875,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1329,Z4598,Z1329,Z1329⟩,⟨(R Z2062 u72 72),(R Z5507 u22 22),(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨(R u121 Z2945 121),Z6922,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z750,Z4086,Z750,Z750⟩,⟨Z1457,(R (R Z4751 u8 8) u72 72),Z1457,Z1457⟩,⟨(R u108 Z2273 108),(R Z6133 u35 35),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7134,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3469,Z7439,(R u65 Z117 65)⟩,⟨Z933,Z4298,Z933,Z933⟩,⟨Z1644,(R (R Z4847 u8 8) u72 72),Z1644,Z1644⟩,⟨(R u119 (R u116 Z2621 116) 119),(R Z6498 u35 35),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩⟩,⟨⟨Z472,Z3696,(R Z7736 u35 35),Z472⟩,⟨(R u21 Z1149 21),Z4476,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1894 101),Z5145,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u119 Z2843 119),Z6759,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z637,(R (R Z3988 u8 8) u72 72),Z637,Z637⟩,⟨Z1358,Z4646,Z1358,Z1358⟩,⟨(R (R Z2138 u44 44) u46 46),Z5848,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z6976 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4124,Z770,Z770⟩,⟨Z1512,(R (R Z4768 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2389,(R (R Z6211 u46 46) u110 110),Z2389,Z2389⟩,⟨Z3268,(R (R Z7182 u46 46) u110 110),Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7260 u35 35),(R u65 Z20 65)⟩,⟨(R Z803 u8 8),Z4168,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1540,(R (R Z4792 u8 8) u72 72),Z1540,Z1540⟩,⟨Z2433,Z6305,Z2433,Z2433⟩⟩,⟨⟨(R Z190 u72 72),Z3525,(R Z7522 u35 35),(R Z190 u72 72)⟩,⟨Z1006,(R Z4354 u22 22),Z1006,Z1006⟩,⟨(R Z1737 u38 38),(R (R Z4881 u8 8) u72 72),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2688 116),(R (R (R Z6579 u35 35) u46 46) u110 110),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨Z512,Z3786,(R (R Z7803 u46 46) u110 110),Z512⟩,⟨(R (R Z1225 u8 8) u22 22),Z4528,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u37 Z1973 37),Z5191,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u119 (R u116 Z2892 116) 119),(R (R Z6823 u46 46) u110 110),(R u119 (R u116 Z2892 116) 119),(R u119 (R u116 Z2892 116) 119)⟩⟩,⟨⟨Z683,(R (R Z4020 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1392 91),Z4696,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2203 108),(R Z5996 u35 35),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R Z7044 u35 35),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3359,(R Z7334 u35 35),(R u1 Z36 1)⟩,⟨(R Z829 u72 72),Z4214,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1564 27),(R (R (R Z4811 u8 8) u22 22) u72 72),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2529 121),Z6358,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z297 u72 72),Z3589,(R (R Z7637 u46 46) u110 110),(R Z297 u72 72)⟩,⟨(R u116 Z1031 116),Z4404,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1847 116),(R Z4937 u22 22),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z6618,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z567,Z3854,Z567,Z567⟩,⟨(R Z1253 u72 72),Z4568,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5444 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2931 121),(R (R Z6871 u46 46) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z721 u110 110),Z4052,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1424 91),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2261 108),Z6072,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z3149 121),Z7092,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,(R (R Z7383 u46 46) u110 110),(R u65 Z68 65)⟩,⟨Z914,Z4262,Z914,Z914⟩,⟨Z1615,(R (R Z4832 u8 8) u72 72),Z1615,Z1615⟩,⟨(R u116 Z2578 116),Z6454,(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R Z7688 u35 35),(R u65 Z434 65)⟩,⟨Z1137,Z4448,Z1137,Z1137⟩,⟨(R u116 Z1863 116),Z5115,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2800,Z6723,Z2800,Z2800⟩⟩,⟨⟨Z605,Z3881,Z605,Z605⟩,⟨Z1345,Z4608,Z1345,Z1345⟩,⟨(R u57 Z2070 57),Z5734,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2949 57),Z6927,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,⟨Z1483,(R (R Z4755 u8 8) u72 72),Z1483,Z1483⟩,⟨(R u37 Z2287 37),(R (R Z6146 u46 46) u110 110),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3211,(R Z7140 u35 35),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3475,(R (R (R Z7455 u35 35) u46 46) u110 110),(R u65 Z127 65)⟩,⟨(R u27 Z941 27),Z4310,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1654 u128 128),(R (R Z4855 u8 8) u72 72),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2630 116),(R (R Z6512 u46 46) u110 110),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z481,Z3713,(R (R Z7754 u46 46) u110 110),Z481⟩,⟨(R u21 Z1162 21),Z4488,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1898 101),Z5162,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u119 Z2852 119),(R (R Z6773 u46 46) u110 110),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z3994 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1369 27),Z4658,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2145 108),Z5869,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2981 121),(R (R Z6995 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z774,Z4134,Z774,Z774⟩,⟨(R Z1524 u22 22),(R (R Z4772 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2403,Z6223,Z2403,Z2403⟩,⟨Z3272,Z7204,Z3272,Z3272⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3277,Z7210,(R u1 Z5 1)⟩,⟨Z781,Z4144,Z781,Z781⟩,⟨Z1529,(R (R Z4780 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2414,Z6250,Z2414,Z2414⟩⟩,⟨⟨Z149,Z3495,Z7463,Z149⟩,⟨(R u91 Z973 91),(R Z4322 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z4861 u8 8) u72 72),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2677 116),(R (R Z6546 u46 46) u110 110),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z491,Z3750,(R Z7767 u128 128),Z491⟩,⟨(R u119 Z1184 119),Z4500,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u101 Z1904 101),Z5174,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u119 Z2857 119),Z6785,(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨Z668,(R (R Z4002 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1380 91),Z4668,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2159 108),Z5954,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7003 u35 35) u46 46) u110 110),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,Z7269,(R u65 Z25 65)⟩,⟨Z810,Z4180,Z810,Z810⟩,⟨Z1545,(R (R (R Z4799 u8 8) u22 22) u72 72),Z1545,Z1545⟩,⟨Z2445,Z6320,Z2445,Z2445⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3563,(R Z7534 u35 35),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1016,(R Z4366 u22 22),Z1016,Z1016⟩,⟨Z1762,(R (R Z4886 u8 8) u72 72),Z1762,Z1762⟩,⟨(R u116 Z2694 116),(R Z6589 u35 35),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u91 Z541 91),Z3813,(R (R (R Z7836 u46 46) u110 110) u128 128),(R u91 Z541 91)⟩,⟨Z1232,Z4539,Z1232,Z1232⟩,⟨(R u101 Z1995 101),Z5264,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u116 Z2904 116),(R (R Z6842 u46 46) u110 110),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z700,(R (R Z4030 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1397 27),Z4716,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2250 108),(R (R Z6008 u46 46) u110 110),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z3111 57),Z7068,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R Z7353 u35 35),(R u1 Z41 1)⟩,⟨(R u65 Z859 65),Z4234,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),(R (R Z4816 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2548,Z6372,Z2548,Z2548⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3599,(R Z7652 u35 35),(R (R Z323 u5 5) u8 8)⟩,⟨Z1036,Z4422,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5066,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2764,(R (R Z6654 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨(R Z589 u44 44),Z3862,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4580,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2049,(R Z5469 u22 22),Z2049,Z2049⟩,⟨(R u121 Z2936 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z728,Z4066,Z728,Z728⟩,⟨(R u91 Z1429 91),(R (R Z4741 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2266 108),(R Z6098 u128 128),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3179 u46 46),(R (R Z7112 u46 46) u110 110),(R Z3179 u46 46),(R Z3179 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3443,(R (R Z7405 u46 46) u110 110),(R u1 Z89 1)⟩,⟨Z926,Z4280,Z926,Z926⟩,⟨Z1627,(R (R Z4838 u8 8) u72 72),Z1627,Z1627⟩,⟨(R u116 Z2583 116),(R (R Z6469 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3666,(R Z7702 u35 35),(R u65 Z450 65)⟩,⟨(R Z1142 u85 85),Z4460,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1885 37),Z5131,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2805,(R (R Z6742 u46 46) u110 110),Z2805,Z2805⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z3975 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1351,Z4624,Z1351,Z1351⟩,⟨(R u121 Z2102 121),Z5747,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2954 57),Z6948,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z760,Z4108,Z760,Z760⟩,⟨(R Z1499 u85 85),(R (R Z4760 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2317 101),Z6174,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u119 Z3251 119),(R (R Z7158 u46 46) u110 110),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3281,(R (R Z7242 u46 46) u110 110),(R u1 Z10 1)⟩,⟨Z790,Z4154,Z790,Z790⟩,⟨Z1533,(R (R (R Z4784 u8 8) u22 22) u72 72),Z1533,Z1533⟩,⟨Z2421,(R (R Z6269 u46 46) u110 110),Z2421,Z2421⟩⟩,⟨⟨(R Z164 u8 8),Z3512,(R (R (R Z7478 u46 46) u110 110) u128 128),(R Z164 u8 8)⟩,⟨(R u91 Z982 91),(R Z4336 u22 22),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4867 u8 8) u72 72),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2681 116),(R Z6566 u128 128),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z501,Z3760,(R (R Z7775 u35 35) u128 128),Z501⟩,⟨Z1201,Z4512,Z1201,Z1201⟩,⟨(R u101 Z1937 101),Z5179,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2874,(R Z6797 u35 35),Z2874,Z2874⟩⟩,⟨⟨Z672,(R (R Z4007 u8 8) u72 72),Z672,Z672⟩,⟨(R u91 Z1384 91),Z4678,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2191 u35 35) u44 44),Z5970,(R (R Z2191 u35 35) u44 44),(R (R Z2191 u35 35) u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7010 u46 46) u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,Z7297,(R u65 Z29 65)⟩,⟨Z819,(R Z4194 u22 22),Z819,Z819⟩,⟨Z1549,(R (R (R Z4803 u8 8) u22 22) u72 72),Z1549,Z1549⟩,⟨(R u108 Z2468 108),Z6330,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3569,Z7541,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1022 116),Z4374,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1814,(R (R Z4894 u8 8) u72 72),Z1814,Z1814⟩,⟨(R u116 Z2698 116),(R (R Z6598 u35 35) u128 128),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3823,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1242,Z4548,Z1242,Z1242⟩,⟨(R u101 Z1999 101),Z5400,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2921 57),(R Z6851 u35 35),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z708,(R (R Z4038 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1401 27),Z4724,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2254 108),(R Z6028 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z3132 121),Z7074,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R (R (R Z7364 u35 35) u46 46) u110 110),(R u1 Z45 1)⟩,⟨Z887,Z4246,Z887,Z887⟩,⟨(R u91 Z1590 91),(R (R Z4823 u8 8) u72 72),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2562 u52 52),Z6381,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R Z349 u72 72),Z3614,(R (R Z7659 u35 35) u128 128),(R Z349 u72 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4432,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u116 Z1856 116),Z5072,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6669 u46 46) u110 110) u128 128),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u108 Z595 108),Z3868,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4590,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2059 u72 72),(R Z5478 u22 22),(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨(R u121 Z2942 121),Z6907,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z739,Z4074,Z739,Z739⟩,⟨(R u21 Z1449 21),(R (R Z4748 u8 8) u72 72),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2270 108),Z6122,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3202,Z7129,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3462,(R (R Z7428 u46 46) u110 110),(R Z113 u35 35)⟩,⟨Z930,Z4292,Z930,Z930⟩,⟨Z1635,(R (R Z4843 u8 8) u72 72),Z1635,Z1635⟩,⟨(R (R Z2616 u52 52) u55 55),Z6474,(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨Z463,Z3690,(R (R Z7720 u46 46) u110 110),Z463⟩,⟨(R Z1146 u85 85),Z4468,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1891 101),Z5137,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u119 Z2839 119),Z6749,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨Z621,(R (R Z3982 u8 8) u72 72),Z621,Z621⟩,⟨Z1355,Z4638,Z1355,Z1355⟩,⟨Z2117,Z5751,Z2117,Z2117⟩,⟨(R u121 Z2974 121),Z6972,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4118,Z765,Z765⟩,⟨Z1506,(R (R Z4765 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2382,(R Z6200 u35 35),Z2382,Z2382⟩,⟨Z3265,Z7178,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3288,Z7252,(R u1 Z17 1)⟩,⟨(R Z799 u8 8),Z4162,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1537,(R (R Z4788 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2430,Z6294,Z2430,Z2430⟩⟩,⟨⟨Z187,Z3519,Z7507,Z187⟩,⟨Z1000,(R Z4346 u22 22),Z1000,Z1000⟩,⟨Z1726,(R (R Z4875 u8 8) u72 72),Z1726,Z1726⟩,⟨(R u116 Z2685 116),(R Z6572 u35 35),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z509,Z3776,(R Z7788 u35 35),Z509⟩,⟨Z1219,Z4520,Z1219,Z1219⟩,⟨Z1958,Z5188,Z1958,Z1958⟩,⟨(R u119 Z2888 119),(R Z6805 u128 128),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨Z677,(R (R Z4014 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1389 91),Z4688,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2198 108),Z5990,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R Z3074 u52 52),(R (R (R Z7026 u46 46) u110 110) u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7309,(R u65 Z33 65)⟩,⟨Z826,Z4204,Z826,Z826⟩,⟨(R u27 Z1554 27),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2490 57),(R Z6346 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z294 u72 72),Z3575,(R (R Z7554 u46 46) u110 110),(R Z294 u72 72)⟩,⟨(R u116 Z1028 116),Z4396,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1831,(R (R Z4901 u8 8) u72 72),Z1831,Z1831⟩,⟨(R u119 (R u101 Z2729 101) 119),(R (R Z6608 u46 46) u110 110),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨(R u91 Z558 91),Z3837,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1250 u72 72),Z4560,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2019,Z5417,Z2019,Z2019⟩,⟨(R u57 Z2927 57),Z6858,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z718,(R (R Z4046 u8 8) u72 72),Z718,Z718⟩,⟨(R u91 Z1421 91),Z4732,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2258 108),(R Z6066 u35 35),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z3142 121),Z7087,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,(R (R Z7371 u46 46) u110 110),(R u65 Z65 65)⟩,⟨(R Z906 u22 22),(R Z4256 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1597 91),(R (R Z4828 u8 8) u72 72),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2570 116),(R Z6397 u128 128),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3632,(R (R Z7673 u46 46) u110 110),(R u1 Z411 1)⟩,⟨Z1134,Z4442,Z1134,Z1134⟩,⟨(R u116 Z1860 116),(R Z5095 u22 22),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2794,(R Z6706 u128 128),Z2794,Z2794⟩⟩,⟨⟨Z602,Z3876,Z602,Z602⟩,⟨Z1330,Z4600,Z1330,Z1330⟩,⟨(R Z2063 u72 72),Z5592,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2946,(R Z6923 u35 35),Z2946,Z2946⟩⟩,⟨⟨Z751,Z4088,Z751,Z751⟩,⟨(R u21 Z1467 21),(R (R Z4752 u8 8) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u108 Z2274 108),(R Z6134 u35 35),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z7136 u128 128),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3470,(R (R Z7447 u46 46) u110 110),(R u65 Z118 65)⟩,⟨Z934,Z4300,Z934,Z934⟩,⟨Z1646,(R (R Z4849 u8 8) u72 72),Z1646,Z1646⟩,⟨(R u116 Z2623 116),(R Z6500 u35 35),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z475,Z3707,(R (R Z7740 u35 35) u128 128),Z475⟩,⟨(R u21 Z1150 21),Z4480,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1895 101),Z5146,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u119 Z2847 119),Z6764,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z3990 u8 8) u22 22) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1362 27),Z4648,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2140 u44 44) u46 46),Z5849,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u121 Z2978 121),(R Z6983 u35 35),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z771,Z4126,Z771,Z771⟩,⟨Z1513,(R (R (R Z4769 u8 8) u22 22) u72 72),Z1513,Z1513⟩,⟨Z2392,Z6214,Z2392,Z2392⟩,⟨Z3269,Z7192,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R Z7262 u35 35),(R u65 Z21 65)⟩,⟨Z804,Z4170,Z804,Z804⟩,⟨Z1541,(R (R Z4795 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2434,Z6306,Z2434,Z2434⟩⟩,⟨⟨Z191,Z3545,(R (R Z7525 u46 46) u110 110),Z191⟩,⟨(R Z1011 u52 52),(R Z4356 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1758,(R (R Z4882 u8 8) u72 72),Z1758,Z1758⟩,⟨(R u116 Z2690 116),(R (R (R Z6580 u35 35) u46 46) u110 110),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R u27 Z518 27),Z3789,(R (R Z7805 u46 46) u110 110),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4530,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1985 101),Z5192,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u119 Z2895 119),(R Z6830 u35 35),(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨Z685,(R (R Z4022 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1393 91),Z4708,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2205 108),Z5998,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u116 Z3093 116),(R (R Z7047 u46 46) u110 110),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,(R (R Z7337 u46 46) u110 110),(R u1 Z37 1)⟩,⟨Z830,Z4218,Z830,Z830⟩,⟨(R u27 Z1565 27),(R (R (R Z4812 u8 8) u22 22) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2532 121),Z6362,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨Z298,Z3591,(R Z7643 u35 35),Z298⟩,⟨Z1032,Z4406,Z1032,Z1032⟩,⟨Z1848,Z5051,Z1848,Z1848⟩,⟨(R u119 (R u101 Z2740 101) 119),Z6620,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z570,Z3858,Z570,Z570⟩,⟨Z1254,Z4572,Z1254,Z1254⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z5445 u22 22),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R u121 Z2932 121),(R (R (R Z6873 u46 46) u110 110) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z722 u110 110),Z4054,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1425 91),(R (R Z4737 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2262 108),(R (R Z6078 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3150 121),(R Z7094 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3433,(R (R Z7385 u46 46) u110 110),(R u65 Z69 65)⟩,⟨Z918,Z4266,Z918,Z918⟩,⟨Z1620,(R (R Z4833 u8 8) u72 72),Z1620,Z1620⟩,⟨(R u116 Z2579 116),Z6456,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3641,(R (R Z7691 u46 46) u110 110),(R u65 Z437 65)⟩,⟨Z1138,Z4452,Z1138,Z1138⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5116,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2801,(R (R Z6725 u46 46) u110 110),Z2801,Z2801⟩⟩,⟨⟨(R u108 Z606 108),Z3883,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1347,Z4610,Z1347,Z1347⟩,⟨(R u57 Z2074 57),Z5735,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2950 57),Z6935,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z755,Z4098,Z755,Z755⟩,⟨Z1489,(R (R Z4756 u8 8) u72 72),Z1489,Z1489⟩,⟨(R u37 Z2290 37),Z6150,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3221,(R Z7142 u35 35),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3488,(R Z7456 u35 35),(R u65 Z129 65)⟩,⟨(R u27 Z945 27),Z4312,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1655 u128 128),(R (R Z4856 u8 8) u72 72),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u119 Z2639 119),Z6513,(R u119 Z2639 119),(R u119 Z2639 119)⟩⟩,⟨⟨Z482,Z3716,(R (R Z7756 u46 46) u110 110),Z482⟩,⟨Z1180,Z4490,Z1180,Z1180⟩,⟨(R u101 Z1899 101),Z5165,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u119 Z2853 119),Z6779,(R u119 Z2853 119),(R u119 Z2853 119)⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z3996 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1376 27),Z4660,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2147 108),Z5870,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2982 121),Z6996,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z775,Z4136,Z775,Z775⟩,⟨(R Z1525 u22 22),(R (R Z4774 u8 8) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2404,Z6224,Z2404,Z2404⟩,⟨Z3273,Z7205,Z3273,Z3273⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3278,Z7228,(R u1 Z6 1)⟩,⟨Z783,Z4146,Z783,Z783⟩,⟨Z1530,(R (R Z4781 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2416,Z6254,Z2416,Z2416⟩⟩,⟨⟨Z161,Z3496,Z7465,Z161⟩,⟨(R u91 Z977 91),(R Z4326 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z4864 u8 8) u72 72),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2678 116),(R (R Z6548 u46 46) u110 110),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z497,Z3754,(R (R (R Z7770 u35 35) u46 46) u110 110),Z497⟩,⟨(R u119 Z1193 119),Z4502,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u101 Z1932 101),Z5175,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u119 Z2858 119),(R (R Z6787 u46 46) u110 110),(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z669,(R (R Z4003 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1381 91),Z4670,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2163,Z5958,Z2163,Z2163⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7004 u35 35),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,(R (R Z7278 u46 46) u110 110),(R u65 Z26 65)⟩,⟨Z813,Z4182,Z813,Z813⟩,⟨Z1546,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1546,Z1546⟩,⟨Z2455,(R (R Z6325 u46 46) u110 110),Z2455,Z2455⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3564,(R Z7536 u35 35),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1018,(R Z4368 u22 22),Z1018,Z1018⟩,⟨Z1763,(R (R Z4887 u8 8) u72 72),Z1763,Z1763⟩,⟨(R u116 Z2695 116),(R Z6590 u35 35),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u91 Z544 91),Z3814,(R (R (R Z7841 u46 46) u110 110) u128 128),(R u91 Z544 91)⟩,⟨Z1236,Z4540,Z1236,Z1236⟩,⟨(R u119 (R u101 Z1996 101) 119),Z5266,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,⟨(R u57 Z2914 57),Z6845,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z702,(R (R Z4032 u8 8) u72 72),Z702,Z702⟩,⟨(R u27 Z1398 27),Z4718,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2251 108),Z6010,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z3112 57),Z7071,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R (R Z7356 u46 46) u110 110),(R u1 Z42 1)⟩,⟨(R u65 Z866 65),Z4238,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),(R (R Z4819 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2558,(R (R Z6377 u46 46) u110 110),Z2558,Z2558⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3602,(R (R (R Z7654 u35 35) u46 46) u110 110),(R (R Z324 u5 5) u8 8)⟩,⟨(R u21 Z1053 21),Z4426,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z1853 108),Z5067,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6662 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z590 u44 44),Z3863,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4584,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2051,(R Z5471 u22 22),Z2051,Z2051⟩,⟨(R u121 Z2939 121),Z6896,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z729,Z4068,Z729,Z729⟩,⟨(R u91 Z1430 91),(R (R Z4742 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2267 108),Z6102,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3181 u46 46),(R Z7119 u35 35),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3445,(R Z7410 u128 128),(R u1 Z90 1)⟩,⟨Z927,Z4286,Z927,Z927⟩,⟨Z1628,(R (R Z4839 u8 8) u72 72),Z1628,Z1628⟩,⟨Z2586,(R (R Z6470 u46 46) u110 110),Z2586,Z2586⟩⟩,⟨⟨Z455,Z3668,(R (R Z7704 u35 35) u128 128),Z455⟩,⟨(R Z1143 u85 85),Z4462,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5132,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u119 Z2834 119),Z6743,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z3976 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1352,Z4628,Z1352,Z1352⟩,⟨(R u121 Z2106 121),Z5748,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2955 57),(R Z6950 u35 35),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4110,Z761,Z761⟩,⟨Z1500,(R (R Z4761 u8 8) u72 72),Z1500,Z1500⟩,⟨(R u101 Z2320 101),Z6178,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u119 Z3252 119),(R (R Z7160 u46 46) u110 110),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3282,Z7243,(R u1 Z11 1)⟩,⟨Z793,Z4156,Z793,Z793⟩,⟨Z1534,(R (R Z4785 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2424,(R (R Z6270 u46 46) u110 110),Z2424,Z2424⟩⟩,⟨⟨(R Z166 u8 8),Z3514,Z7502,(R Z166 u8 8)⟩,⟨Z985,(R Z4340 u22 22),Z985,Z985⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4869 u8 8) u72 72),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2682 116),(R Z6569 u35 35),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨Z506,Z3762,(R (R (R Z7782 u35 35) u46 46) u110 110),Z506⟩,⟨Z1206,Z4514,Z1206,Z1206⟩,⟨(R u101 Z1938 101),Z5180,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2875,Z6798,Z2875,Z2875⟩⟩,⟨⟨Z673,(R (R Z4008 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1385 91),Z4680,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2193 u44 44),Z5974,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7013,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,(R Z7298 u35 35),(R u65 Z30 65)⟩,⟨Z822,(R Z4196 u22 22),Z822,Z822⟩,⟨Z1550,(R (R (R Z4804 u8 8) u22 22) u72 72),Z1550,Z1550⟩,⟨Z2470,Z6337,Z2470,Z2470⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3570,Z7543,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u116 Z1025 116),Z4378,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1815,(R (R Z4898 u8 8) u72 72),Z1815,Z1815⟩,⟨(R u116 Z2699 116),(R (R Z6605 u46 46) u110 110),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3830,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1245,Z4550,Z1245,Z1245⟩,⟨(R u119 (R u101 Z2000 101) 119),Z5401,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,⟨(R u57 Z2924 57),(R Z6853 u35 35),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z709,(R (R Z4040 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1402 27),Z4726,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2255 108),Z6030,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z3136 121),(R (R Z7076 u46 46) u110 110),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,(R Z7365 u35 35),(R u65 Z62 65)⟩,⟨Z892,Z4250,Z892,Z892⟩,⟨(R u91 Z1591 91),(R (R Z4825 u8 8) u72 72),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2563 u52 52),Z6382,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R Z350 u72 72),Z3615,(R (R Z7661 u46 46) u110 110),(R Z350 u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4434,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1857,(R Z5073 u22 22),Z1857,Z1857⟩,⟨Z2788,(R (R (R Z6670 u46 46) u110 110) u128 128),Z2788,Z2788⟩⟩,⟨⟨Z596,Z3873,Z596,Z596⟩,⟨Z1307,Z4592,Z1307,Z1307⟩,⟨(R Z2060 u72 72),(R Z5480 u22 22),(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨(R u121 Z2943 121),(R Z6908 u35 35),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z747,Z4078,Z747,Z747⟩,⟨Z1450,(R (R Z4749 u8 8) u72 72),Z1450,Z1450⟩,⟨(R u108 Z2271 108),Z6126,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R (R Z3205 u110 110) u128 128),(R (R Z7131 u46 46) u110 110),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R Z7435 u35 35),(R u65 Z115 65)⟩,⟨Z931,Z4294,Z931,Z931⟩,⟨Z1640,(R (R Z4845 u8 8) u72 72),Z1640,Z1640⟩,⟨(R (R Z2618 u35 35) u52 52),Z6482,(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩⟩,⟨⟨Z469,Z3691,(R (R (R Z7722 u46 46) u110 110) u128 128),Z469⟩,⟨Z1147,Z4470,Z1147,Z1147⟩,⟨(R u101 Z1892 101),Z5141,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u119 Z2840 119),(R Z6755 u35 35),(R u119 Z2840 119),(R u119 Z2840 119)⟩⟩,⟨⟨Z628,(R (R Z3984 u8 8) u72 72),Z628,Z628⟩,⟨Z1356,Z4642,Z1356,Z1356⟩,⟨Z2126,Z5752,Z2126,Z2126⟩,⟨(R u121 Z2975 121),(R Z6973 u35 35),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4120,Z766,Z766⟩,⟨Z1507,(R (R Z4766 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2386,(R (R Z6209 u46 46) u110 110),Z2386,Z2386⟩,⟨Z3266,(R Z7179 u35 35),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3290,(R Z7257 u35 35),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z801 u8 8),Z4164,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1538,(R (R Z4789 u8 8) u72 72),Z1538,Z1538⟩,⟨Z2431,Z6296,Z2431,Z2431⟩⟩,⟨⟨(R Z188 u72 72),Z3521,(R Z7513 u35 35),(R Z188 u72 72)⟩,⟨Z1001,(R Z4348 u22 22),Z1001,Z1001⟩,⟨(R Z1734 u38 38),(R (R Z4876 u8 8) u72 72),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2686 116),(R (R (R Z6577 u35 35) u46 46) u110 110),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z510,Z3780,(R (R Z7790 u35 35) u128 128),Z510⟩,⟨(R (R Z1222 u8 8) u22 22),Z4522,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u37 Z1960 37),Z5189,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2889 119),(R Z6820 u35 35),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨Z679,(R (R Z4016 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1390 91),Z4690,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2200 108),(R Z5993 u35 35),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7030 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7312,(R u65 Z34 65)⟩,⟨(R Z827 u72 72),Z4206,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1558 27),(R (R (R Z4809 u8 8) u22 22) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2493 57),(R Z6348 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R Z295 u72 72),Z3578,(R (R (R Z7556 u46 46) u110 110) u128 128),(R Z295 u72 72)⟩,⟨Z1029,Z4400,Z1029,Z1029⟩,⟨Z1845,(R (R Z4902 u8 8) u72 72),Z1845,Z1845⟩,⟨(R u101 Z2732 101),Z6610,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z560,Z3840,Z560,Z560⟩,⟨(R Z1251 u72 72),Z4564,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2028,(R Z5437 u22 22),Z2028,Z2028⟩,⟨(R u57 Z2929 57),Z6860,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4048 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u91 Z1422 91),(R (R Z4733 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2259 108),(R Z6068 u35 35),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z3143 121),(R (R Z7089 u46 46) u110 110),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3415,Z7372,(R u65 Z66 65)⟩,⟨(R Z908 u22 22),Z4258,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1598 91),(R (R Z4829 u8 8) u72 72),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2571 116),(R Z6398 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3633,(R (R Z7675 u46 46) u110 110),(R u1 Z417 1)⟩,⟨Z1135,Z4444,Z1135,Z1135⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5099 u22 22),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2797,Z6714,Z2797,Z2797⟩⟩,⟨⟨Z603,Z3879,Z603,Z603⟩,⟨Z1331,Z4604,Z1331,Z1331⟩,⟨Z2064,Z5659,Z2064,Z2064⟩,⟨(R u57 Z2947 57),Z6924,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z752,Z4090,Z752,Z752⟩,⟨Z1470,(R (R (R Z4753 u8 8) u22 22) u72 72),Z1470,Z1470⟩,⟨(R u108 Z2275 108),(R Z6135 u35 35),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3209 u110 110),(R Z7137 u35 35),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3472,Z7448,(R u65 Z125 65)⟩,⟨Z935,Z4306,Z935,Z935⟩,⟨Z1649,(R (R Z4852 u8 8) u72 72),Z1649,Z1649⟩,⟨(R u119 (R u116 Z2626 116) 119),(R (R Z6509 u46 46) u110 110),(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩⟩,⟨⟨Z478,Z3708,(R (R Z7742 u46 46) u110 110),Z478⟩,⟨(R u21 Z1151 21),Z4482,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1896 101),Z5158,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u119 Z2850 119),(R Z6770 u35 35),(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨(R Z640 u5 5),(R (R (R Z3991 u8 8) u22 22) u72 72),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1367 27),Z4652,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2141 u44 44),Z5850,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z6986 u46 46) u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z772,(R Z4130 u22 22),Z772,Z772⟩,⟨Z1519,(R (R Z4770 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2401,Z6221,Z2401,Z2401⟩,⟨Z3270,(R Z7193 u35 35),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R (R Z7264 u35 35) u128 128),(R u65 Z22 65)⟩,⟨Z806,Z4174,Z806,Z806⟩,⟨Z1542,(R (R Z4796 u8 8) u72 72),Z1542,Z1542⟩,⟨Z2435,Z6310,Z2435,Z2435⟩⟩,⟨⟨(R Z192 u72 72),Z3546,Z7528,(R Z192 u72 72)⟩,⟨(R Z1013 u52 52),(R Z4358 u22 22),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1759,(R (R Z4883 u8 8) u72 72),Z1759,Z1759⟩,⟨(R u116 Z2691 116),(R Z6582 u35 35),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u27 Z520 27),Z3792,(R (R (R Z7807 u46 46) u110 110) u128 128),(R u27 Z520 27)⟩,⟨Z1228,Z4532,Z1228,Z1228⟩,⟨(R u101 Z1986 101),(R Z5210 u22 22),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u116 Z2897 116),(R (R Z6833 u46 46) u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z688,(R (R Z4024 u8 8) u72 72),Z688,Z688⟩,⟨Z1394,Z4710,Z1394,Z1394⟩,⟨Z2209,Z6000,Z2209,Z2209⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7050,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3373,(R Z7344 u35 35),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4222,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1566 27),(R (R Z4813 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2537,(R Z6366 u35 35),Z2537,Z2537⟩⟩,⟨⟨Z300,Z3593,(R (R Z7646 u46 46) u110 110),Z300⟩,⟨(R u116 Z1033 116),Z4408,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1849 108),Z5052,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2753,(R Z6626 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z576,Z3859,Z576,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4574,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5450 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z6875,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z723 u110 110),Z4058,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1426 91),(R (R Z4738 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2263 108),(R (R Z6080 u46 46) u110 110),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3155,Z7108,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R (R (R Z7387 u46 46) u110 110) u128 128),(R u65 Z70 65)⟩,⟨Z920,Z4270,Z920,Z920⟩,⟨Z1621,(R (R Z4834 u8 8) u72 72),Z1621,Z1621⟩,⟨(R u116 Z2580 116),(R Z6458 u35 35),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3661,(R Z7697 u35 35),(R u65 Z441 65)⟩,⟨Z1139,Z4454,Z1139,Z1139⟩,⟨(R u37 Z1879 37),Z5123,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2802,Z6731,Z2802,Z2802⟩⟩,⟨⟨(R u108 Z607 108),Z3888,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1348,Z4616,Z1348,Z1348⟩,⟨(R u57 Z2083 57),Z5736,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2951 57),(R Z6937 u35 35),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z757,Z4100,Z757,Z757⟩,⟨(R Z1494 u85 85),(R (R Z4757 u8 8) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2291 37),Z6158,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3233 u55 55),(R (R Z7144 u35 35) u128 128),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3489,(R Z7458 u35 35),(R u65 Z130 65)⟩,⟨(R u27 Z954 27),(R Z4316 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1656 u128 128),(R (R Z4857 u8 8) u72 72),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2674 116),Z6522,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z484,Z3718,(R (R (R Z7758 u46 46) u110 110) u128 128),Z484⟩,⟨(R u119 Z1181 119),Z4492,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u101 Z1901 101),Z5169,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u119 Z2854 119),Z6781,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z648,(R (R Z3998 u8 8) u72 72),Z648,Z648⟩,⟨(R u27 Z1377 27),Z4662,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2152,Z5871,Z2152,Z2152⟩,⟨Z2998,Z6998,Z2998,Z2998⟩⟩,⟨⟨Z776,Z4138,Z776,Z776⟩,⟨(R Z1526 u22 22),(R (R Z4776 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2406,Z6234,Z2406,Z2406⟩,⟨Z3274,(R Z7206 u35 35),Z3274,Z3274⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3279,(R (R Z7232 u46 46) u110 110),(R u1 Z7 1)⟩,⟨Z784,Z4150,Z784,Z784⟩,⟨Z1531,(R (R Z4782 u8 8) u72 72),Z1531,Z1531⟩,⟨Z2418,(R Z6258 u35 35),Z2418,Z2418⟩⟩,⟨⟨(R Z162 u8 8),Z3508,(R (R Z7474 u46 46) u110 110),(R Z162 u8 8)⟩,⟨(R u91 Z979 91),(R Z4332 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4865 u8 8) u72 72),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u116 Z2679 116),Z6550,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z498,Z3756,(R Z7771 u35 35),Z498⟩,⟨(R u119 Z1194 119),Z4506,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u101 Z1934 101),Z5176,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2859,Z6788,Z2859,Z2859⟩⟩,⟨⟨Z670,(R (R Z4004 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1382 91),Z4672,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2168 u110 110),Z5962,(R Z2168 u110 110),(R Z2168 u110 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7006 u35 35),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3333,(R (R Z7280 u46 46) u110 110),(R u65 Z27 65)⟩,⟨Z815,Z4186,Z815,Z815⟩,⟨Z1547,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1547,Z1547⟩,⟨(R (R Z2458 u44 44) u46 46),(R (R Z6326 u46 46) u110 110),(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩⟩,⟨⟨Z247,Z3566,(R (R Z7538 u35 35) u128 128),Z247⟩,⟨(R u116 Z1019 116),Z4370,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1812,(R (R Z4888 u8 8) u72 72),Z1812,Z1812⟩,⟨(R u116 Z2696 116),(R Z6591 u35 35),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R u91 Z546 91),Z3816,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1238,Z4542,Z1238,Z1238⟩,⟨(R u101 Z1997 101),(R Z5317 u22 22),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2917 57),(R Z6848 u35 35),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z703,(R (R Z4034 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1399 27),Z4720,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2252 108),Z6018,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z3118 57),Z7072,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7357,(R u1 Z43 1)⟩,⟨(R Z878 u85 85),Z4240,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),(R (R Z4820 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2559,(R (R Z6378 u46 46) u110 110),Z2559,Z2559⟩⟩,⟨⟨(R Z326 u5 5),Z3603,(R Z7655 u35 35),(R Z326 u5 5)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4428,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 Z1854 116),Z5070,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6663 u46 46) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z591 u44 44),Z3864,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4586,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2054,(R Z5472 u22 22),Z2054,Z2054⟩,⟨(R u121 Z2940 121),Z6898,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z732,Z4070,Z732,Z732⟩,⟨Z1446,(R (R Z4744 u8 8) u72 72),Z1446,Z1446⟩,⟨(R u108 Z2268 108),Z6110,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R Z3183 u46 46),(R (R Z7122 u46 46) u110 110),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3446,(R Z7425 u35 35),(R u1 Z99 1)⟩,⟨Z928,Z4288,Z928,Z928⟩,⟨Z1629,(R (R Z4841 u8 8) u72 72),Z1629,Z1629⟩,⟨Z2587,(R (R Z6471 u46 46) u110 110),Z2587,Z2587⟩⟩,⟨⟨Z459,Z3670,(R (R Z7706 u46 46) u110 110),Z459⟩,⟨(R Z1144 u85 85),Z4464,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1889 101),Z5135,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u119 Z2836 119),(R Z6747 u128 128),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z612,(R (R Z3978 u8 8) u72 72),Z612,Z612⟩,⟨Z1353,Z4634,Z1353,Z1353⟩,⟨(R u121 Z2109 121),Z5749,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2956 57),(R (R Z6953 u46 46) u110 110),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z763,Z4112,Z763,Z763⟩,⟨Z1501,(R (R Z4762 u8 8) u72 72),Z1501,Z1501⟩,⟨(R u101 Z2322 101),Z6194,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u119 Z3257 119),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3283,(R Z7248 u35 35),(R u1 Z15 1)⟩,⟨Z796,Z4158,Z796,Z796⟩,⟨Z1535,(R (R Z4786 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2427,(R (R Z6272 u46 46) u110 110),Z2427,Z2427⟩⟩,⟨⟨(R Z167 u8 8),Z3515,(R Z7503 u35 35),(R Z167 u8 8)⟩,⟨Z989,(R Z4342 u22 22),Z989,Z989⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z4872 u8 8) u72 72),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2683 116),(R Z6570 u35 35),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z507,Z3763,(R (R (R Z7784 u35 35) u46 46) u110 110),Z507⟩,⟨Z1208,Z4516,Z1208,Z1208⟩,⟨(R u101 Z1941 101),Z5182,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2879,(R (R Z6800 u46 46) u110 110),Z2879,Z2879⟩⟩,⟨⟨Z674,(R (R Z4010 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1387 91),Z4682,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2194 u35 35) u44 44),Z5982,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z3052,(R (R Z7022 u46 46) u110 110),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3345,Z7299,(R u65 Z31 65)⟩,⟨(R Z824 u72 72),Z4198,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1551,(R (R (R Z4805 u8 8) u22 22) u72 72),Z1551,Z1551⟩,⟨(R u108 Z2479 108),Z6338,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3572,(R Z7545 u128 128),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1026,Z4384,Z1026,Z1026⟩,⟨Z1817,(R (R Z4899 u8 8) u72 72),Z1817,Z1817⟩,⟨Z2700,(R (R Z6606 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R u91 Z555 91),Z3833,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u72 72),Z4552,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2011,Z5402,Z2011,Z2011⟩,⟨(R u57 Z2925 57),(R (R Z6855 u35 35) u128 128),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z711,(R (R Z4042 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1403 27),Z4728,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2256 108),Z6042,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z3137 121),(R Z7081 u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R Z7367 u35 35),(R u65 Z63 65)⟩,⟨Z898,Z4252,Z898,Z898⟩,⟨(R u91 Z1592 91),(R (R Z4826 u8 8) u72 72),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u52 52),Z6384,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z352,Z3616,Z7662,Z352⟩,⟨Z1132,Z4436,Z1132,Z1132⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5084,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2790,(R (R (R Z6672 u46 46) u110 110) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u108 Z598 108),Z3874,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1324,Z4596,Z1324,Z1324⟩,⟨(R Z2061 u72 72),(R Z5504 u22 22),(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨(R u121 Z2944 121),(R (R Z6911 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,⟨(R u21 Z1455 21),(R (R Z4750 u8 8) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u108 Z2272 108),Z6130,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3206 u128 128),Z7132,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R (R Z7438 u46 46) u110 110),(R u65 Z116 65)⟩,⟨Z932,Z4296,Z932,Z932⟩,⟨Z1643,(R (R Z4846 u8 8) u72 72),Z1643,Z1643⟩,⟨(R (R (R Z2619 u35 35) u52 52) u55 55),Z6494,(R (R (R Z2619 u35 35) u52 52) u55 55),(R (R (R Z2619 u35 35) u52 52) u55 55)⟩⟩,⟨⟨Z471,Z3694,(R (R (R Z7735 u35 35) u46 46) u110 110),Z471⟩,⟨Z1148,Z4472,Z1148,Z1148⟩,⟨(R u101 Z1893 101),Z5144,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u119 Z2841 119),Z6756,(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨Z634,(R (R Z3986 u8 8) u72 72),Z634,Z634⟩,⟨Z1357,Z4644,Z1357,Z1357⟩,⟨Z2137,Z5847,Z2137,Z2137⟩,⟨(R u121 Z2976 121),Z6974,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4122,Z768,Z768⟩,⟨Z1510,(R (R Z4767 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2388,(R (R Z6210 u46 46) u110 110),Z2388,Z2388⟩,⟨Z3267,Z7180,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R (R (R Z7259 u35 35) u46 46) u110 110),(R u65 Z19 65)⟩,⟨(R Z802 u8 8),Z4166,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1539,(R (R Z4791 u8 8) u72 72),Z1539,Z1539⟩,⟨Z2432,Z6301,Z2432,Z2432⟩⟩,⟨⟨(R Z189 u72 72),Z3524,(R (R Z7516 u46 46) u110 110),(R Z189 u72 72)⟩,⟨Z1003,(R Z4352 u22 22),Z1003,Z1003⟩,⟨(R Z1735 u38 38),(R (R Z4880 u8 8) u72 72),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2687 116),(R (R (R Z6578 u35 35) u46 46) u110 110),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨Z511,Z3784,(R (R Z7795 u35 35) u128 128),Z511⟩,⟨(R (R Z1224 u8 8) u22 22),Z4526,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u37 Z1962 37),Z5190,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u119 (R u116 Z2891 116) 119),Z6821,(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨Z682,(R (R Z4018 u8 8) u72 72),Z682,Z682⟩,⟨(R u91 Z1391 91),Z4692,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2201 108),(R Z5994 u35 35),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7043,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨Z35,Z3357,(R (R Z7314 u46 46) u110 110),Z35⟩,⟨(R Z828 u72 72),Z4210,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1559 27),(R (R (R Z4810 u8 8) u22 22) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z6357,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z296 u72 72),Z3579,(R Z7634 u35 35),(R Z296 u72 72)⟩,⟨(R u116 Z1030 116),Z4402,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1846 108),(R (R Z4903 u8 8) u72 72),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u101 Z2734 101),Z6612,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z565,Z3841,Z565,Z565⟩,⟨(R Z1252 u72 72),Z4566,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2032 u38 38),(R Z5439 u22 22),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R u121 Z2930 121),(R (R Z6869 u46 46) u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z720 u110 110),Z4050,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1423 91),(R (R Z4735 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2260 108),Z6070,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z3144 121),Z7090,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3417,Z7374,(R u65 Z67 65)⟩,⟨(R Z909 u22 22),Z4260,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1606,(R (R Z4831 u8 8) u72 72),Z1606,Z1606⟩,⟨Z2577,(R Z6399 u128 128),Z2577,Z2577⟩⟩,⟨⟨(R u1 Z424 1),Z3635,(R (R (R Z7677 u46 46) u110 110) u128 128),(R u1 Z424 1)⟩,⟨Z1136,Z4446,Z1136,Z1136⟩,⟨(R u108 Z1862 108),(R Z5100 u22 22),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2799,(R Z6722 u35 35),Z2799,Z2799⟩⟩,⟨⟨(R u108 Z604 108),Z3880,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1344,Z4606,Z1344,Z1344⟩,⟨(R u57 Z2067 57),Z5710,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),(R (R Z6926 u46 46) u110 110),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z753,Z4094,Z753,Z753⟩,⟨Z1476,(R (R Z4754 u8 8) u72 72),Z1476,Z1476⟩,⟨Z2276,(R (R Z6145 u46 46) u110 110),Z2276,Z2276⟩,⟨(R (R Z3210 u110 110) u128 128),(R (R (R Z7139 u35 35) u46 46) u110 110),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3473,(R Z7453 u35 35),(R u65 Z126 65)⟩,⟨Z936,Z4308,Z936,Z936⟩,⟨Z1653,(R (R Z4853 u8 8) u72 72),Z1653,Z1653⟩,⟨(R u119 (R u116 Z2627 116) 119),(R (R Z6510 u46 46) u110 110),(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩⟩,⟨⟨Z480,Z3712,(R Z7747 u128 128),Z480⟩,⟨(R u21 Z1160 21),Z4486,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1897 101),Z5159,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u119 Z2851 119),Z6771,(R u119 Z2851 119),(R u119 Z2851 119)⟩⟩,⟨⟨(R Z642 u5 5),(R (R (R Z3992 u8 8) u22 22) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1368 27),Z4656,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2143 u44 44) u46 46),Z5851,(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u121 Z2980 121),(R Z6992 u35 35),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z773,(R Z4132 u22 22),Z773,Z773⟩,⟨(R Z1521 u22 22),(R (R Z4771 u8 8) u72 72),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2402,Z6222,Z2402,Z2402⟩,⟨Z3271,(R (R Z7196 u46 46) u110 110),Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7266 u46 46) u110 110),(R u65 Z23 65)⟩,⟨Z807,Z4176,Z807,Z807⟩,⟨Z1543,(R (R Z4797 u8 8) u72 72),Z1543,Z1543⟩,⟨Z2443,(R Z6314 u35 35),Z2443,Z2443⟩⟩,⟨⟨(R Z193 u72 72),Z3550,(R Z7531 u35 35),(R Z193 u72 72)⟩,⟨(R Z1014 u52 52),(R Z4360 u22 22),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1760,(R (R Z4884 u8 8) u72 72),Z1760,Z1760⟩,⟨(R u116 Z2692 116),(R Z6583 u35 35),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R u27 Z522 27),Z3810,Z7809,(R u27 Z522 27)⟩,⟨Z1229,Z4534,Z1229,Z1229⟩,⟨(R u119 (R u101 Z1987 101) 119),(R Z5213 u22 22),(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,⟨(R u116 Z2898 116),(R Z6839 u35 35),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z698,(R (R Z4026 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1395 27),Z4712,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2214,(R (R Z6005 u46 46) u110 110),Z2214,Z2214⟩,⟨Z3105,(R Z7059 u35 35),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3375,(R (R Z7347 u46 46) u110 110),(R u1 Z39 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4228,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1570 27),(R (R Z4814 u8 8) u72 72),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2541,(R Z6368 u35 35),Z2541,Z2541⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3596,Z7647,(R (R Z321 u5 5) u8 8)⟩,⟨(R u116 Z1034 116),Z4410,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1850 116),Z5062,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2754,(R Z6628 u128 128),Z2754,Z2754⟩⟩,⟨⟨Z579,Z3860,Z579,Z579⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4576,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z5454 u22 22),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u121 Z2934 121),Z6891,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z724,(R Z4062 u22 22),Z724,Z724⟩,⟨(R u91 Z1427 91),(R (R Z4739 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2264 108),Z6082,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3158,(R Z7109 u35 35),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R Z7402 u35 35),(R u65 Z71 65)⟩,⟨Z922,Z4276,Z922,Z922⟩,⟨Z1622,(R (R Z4836 u8 8) u72 72),Z1622,Z1622⟩,⟨(R u116 Z2581 116),(R Z6460 u35 35),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3663,(R (R (R Z7699 u35 35) u46 46) u110 110),(R u65 Z443 65)⟩,⟨Z1140,Z4456,Z1140,Z1140⟩,⟨(R u37 Z1880 37),Z5125,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2803,Z6733,Z2803,Z2803⟩⟩,⟨⟨Z608,Z3891,Z608,Z608⟩,⟨Z1349,Z4618,Z1349,Z1349⟩,⟨(R u121 Z2093 121),Z5737,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2952 57),Z6938,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z758,Z4102,Z758,Z758⟩,⟨(R Z1495 u85 85),(R (R Z4758 u8 8) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2313 101),(R Z6166 u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3234,(R (R Z7146 u46 46) u110 110),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z139,Z3491,(R (R Z7460 u35 35) u128 128),Z139⟩,⟨(R u91 Z967 91),(R Z4318 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1657 u128 128),(R (R Z4858 u8 8) u72 72),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2675 116),(R Z6534 u35 35),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z485,Z3719,Z7760,Z485⟩,⟨Z1182,Z4494,Z1182,Z1182⟩,⟨(R u101 Z1902 101),Z5171,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u119 Z2855 119),Z6782,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨Z665,(R (R Z3999 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1378 91),Z4664,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2157 108),Z5872,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7000 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,⟨Z1527,(R (R Z4777 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2409,Z6238,Z2409,Z2409⟩,⟨Z3275,Z7207,Z3275,Z3275⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34718 ok34718)
