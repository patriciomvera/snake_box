import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s34650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294296514854936) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 1008911881324724270) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925315) (lf 6493920523659648335884) (lf 1925315) (lf 1925315)) (node (lf 2056437) (lf 9445777897618454413360) (lf 2056437) (lf 2056437))) (node (node (lf 401421) (lf 1135014320024813612) (lf 401421) (lf 401421)) (node (lf 8781505959783715618958) (lf 9298276022413756923988) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1827035) (lf 5903624714399380570126) (lf 1827035) (lf 1827035)) (lf 17114816699)) (node (node (lf 14698127507) (lf 136354475827320) (lf 14698127507) (lf 14698127507)) (node (lf 1466519) (lf 806234502782550030) (lf 1466519) (lf 1466519)) (node (lf 59930162274341) (lf 8117288049742616723476) (lf 59930162274341) (lf 59930162274341)) (lf 1157564759124410592)) (node (node (lf 106113677893785) (lf 9150620974244193681436) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 1112519960850972708) (lf 8523341883) (lf 8523341883)) (node (lf 16040960235) (lf 8560289137286418513952) (lf 16040960235) (lf 16040960235)) (lf 3195205))) (node (node (node (lf 2483134469) (lf 878297595318222876) (lf 2483134469) (lf 2483134469)) (node (lf 1342130966160048162) (lf 954873084245606452) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839151123) (lf 8707583855704349605900) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 1071978764487606340) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980732527781374738436) (lf 954862082686738484) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 401449) (lf 9298276032309361573990) (lf 401449) (lf 401449)) (node (lf 139103322218653) (lf 8560009904213916385294) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345131228)) (node (node (lf 1946329101) (lf 7084360455804573614104) (lf 1946329101) (lf 1946329101)) (node (lf 3825541145) (lf 1071934784022142990) (lf 3825541145) (lf 3825541145)) (node (lf 61029942616135) (lf 8781442893991406600212) (lf 61029942616135) (lf 61029942616135)) (lf 3326221)) (node (node (lf 29140078370853) (lf 1008908582387138600) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575985) (lf 1153019922709741616) (lf 8657575985) (lf 8657575985)) (node (lf 130307497500845) (lf 891802890871013412) (lf 130307497500845) (lf 130307497500845)) (lf 3227993))) (node (node (node (lf 13356032135) (lf 878307491057238046) (lf 13356032135) (lf 13356032135)) (node (lf 3288702989) (lf 9298113878533520130106) (lf 3288702989) (lf 3288702989)) (node (lf 134154714497172) (lf 8560081960708442816524) (lf 134154714497172) (lf 134154714497172)) (node (lf 16980549813) (lf 8781713156148537688168) (lf 16980549813) (lf 16980549813))) (node (node (lf 954862087519248530) (lf 1135014320964337722) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 417811) (lf 806234502648332300) (lf 417811) (lf 417811)) (node (lf 123710025097375) (lf 8191147080333092323342) (lf 123710025097375) (lf 123710025097375)) (lf 141304358887615)) (node (node (lf 10551816850933027094542) (lf 1008898685977034780) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 16845889723) (lf 1071955127537877012) (lf 16845889723) (lf 16845889723)) (node (lf 9076870067985174806694) (lf 8781695095570539806740) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309861)) (node (node (lf 125906229469349) (lf 9150611973642008690728) (lf 125906229469349) (lf 125906229469349)) (node (lf 565315) (lf 1062958375723958342) (lf 565315) (lf 565315)) (node (lf 140203773485231) (lf 8707863092075386617892) (lf 140203773485231) (lf 140203773485231)) (lf 3424615))) (node (node (node (lf 1171471) (lf 123158389915688) (lf 1171471) (lf 1171471)) (node (lf 3288719375) (lf 9372081002112122585152) (lf 3288719375) (lf 3288719375)) (node (lf 5839167513) (lf 9445624755439914237964) (lf 5839167513) (lf 5839167513)) (lf 141303956185273)) (node (node (lf 7895918115861830975622) (lf 136352865214584) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098979476296319124) (lf 1062947927746248716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140752589652128) (lf 8560280120191559106574) (lf 140752589652128) (lf 140752589652128)) (lf 70927023808577)) (node (node (lf 122606218043535) (lf 1008911880116764700) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389140509) (lf 1062937480237834272) (lf 8389140509) (lf 8389140509)) (node (lf 136904835915945) (lf 8707655924293503942688) (lf 136904835915945) (lf 136904835915945)) (lf 3375413)) (node (node (lf 15503515811) (lf 123158725492780) (lf 15503515811) (lf 15503515811)) (node (lf 7896134315035445444742) (lf 1153052355081388083) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8657952817) (lf 8191246178216592326704) (lf 8657952817) (lf 8657952817)) (lf 3252619)))) (node (node (node (node (lf 286727) (lf 878307490654584856) (lf 286727) (lf 286727)) (node (lf 101716705222821) (lf 1135030263077634094) (lf 101716705222821) (lf 101716705222821)) (node (lf 14832738445) (lf 8191020978444014092300) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 990900775847247940) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 109964250431534) (lf 5570207763) (lf 5570207763)) (node (lf 35737416622125) (lf 1117015867252473942) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725718556701) (lf 7305577264003856629774) (lf 68725718556701) (lf 68725718556701)) (lf 8389615709)) (node (node (lf 102265185861778) (lf 1117018065000661092) (lf 102265185861778) (lf 102265185861778)) (node (lf 1368215) (lf 98415820701710) (lf 1368215) (lf 1368215)) (node (lf 128108474425509) (lf 738671707312914452) (lf 128108474425509) (lf 128108474425509)) (lf 1157563659344150720)) (node (node (lf 864779649745649816) (lf 1008922875367424030) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575611) (lf 990888681219186736) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 8781695102167609573408) (lf 16846282987) (lf 16846282987)) (lf 3342661))) (node (node (node (lf 4630814725) (lf 954870333855924252) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 1008922876843819060) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 738667309266403340) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 1153049056546455620) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840616371656237060) (lf 1026927929504596020) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 106114751783081) (lf 639588116323221516) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976811344028) (lf 6493992582353198022670) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1139548161054703836)) (node (node (lf 10805813397) (lf 7084387477402337886232) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 806232304161914900) (lf 12416622745) (lf 12416622745)) (node (lf 131407277777123) (lf 1044916484390289428) (lf 131407277777123) (lf 131407277777123)) (lf 3326223)) (node (node (lf 88253503491431971867082756) (lf 9297996775047603634216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 135804450734148) (lf 141300197744817) (lf 141300197744817)) (node (lf 1067481769849749676) (lf 1062939679261229092) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244381))) (node (node (node (lf 11275534470) (lf 1035935127282958366) (lf 11275534470) (lf 11275534470)) (node (lf 7315234829) (lf 9150620990736868098106) (lf 7315234829) (lf 7315234829)) (node (lf 5839151175) (lf 891789696731480076) (lf 5839151175) (lf 5839151175)) (lf 9298276040562678857908)) (node (node (lf 5838659603) (lf 963877535526600768) (lf 5838659603) (lf 5838659603)) (node (lf 1466515) (lf 98415686483980) (lf 1466515) (lf 1466515)) (node (lf 9371954918371161194654) (lf 9445525677347623534606) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140204578693311)) (node (node (lf 12819112095) (lf 900814493943431196) (lf 12819112095) (lf 12819112095)) (node (lf 4362559517) (lf 806241101060374560) (lf 4362559517) (lf 4362559517)) (node (lf 57731273498665) (lf 7305649331493499338784) (lf 57731273498665) (lf 57731273498665)) (lf 3424553)) (node (node (lf 1026919682362613922) (lf 6862999537914772619308) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1859779) (lf 1071977664975962163) (lf 1859779) (lf 1859779)) (node (lf 1144045712696983726) (lf 9445777891021384646692) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260781))) (node (node (node (lf 113811198828687) (lf 1135014319756378152) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943850287122137102) (lf 123159665246294) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 189124053729304) (lf 8781641047976964751372) (lf 189124053729304) (lf 189124053729304)) (lf 1121531563521933496)) (node (node (lf 88520954929301) (lf 1026937276360065108) (lf 88520954929301) (lf 88520954929301)) (node (lf 466983) (lf 1071933685114978316) (lf 466983) (lf 466983)) (node (lf 15772475619) (lf 8707863079980758712334) (lf 15772475619) (lf 15772475619)) (lf 8658067521)) (node (node (lf 2214846493) (lf 1008922875233206300) (lf 2214846493) (lf 2214846493)) (node (lf 11658630516849915559964) (lf 1071955128343183392) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 128108474212521) (lf 990879885126303776) (lf 128108474212521) (lf 128108474212521)) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 1008922876306948140) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 6051171644292049518604) (lf 15638012103) (lf 15638012103)) (node (lf 7315726385) (lf 9445624775231123537968) (lf 7315726385) (lf 7315726385)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1026927927625547800) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 7822257255745224917044) (lf 15637749925) (lf 15637749925)) (node (lf 16040714439) (lf 9445399575458545303564) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 1071965570347876420) (lf 2056419) (lf 2056419))) (node (node (lf 14161191059) (lf 1026927929101942830) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 1035953273654001764) (lf 4362477615) (lf 4362477615)) (node (lf 12839492372788973043740) (lf 8781316789903305113614) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8389501021)) (node (node (lf 119859250970770) (lf 1135033563021803622) (lf 119859250970770) (lf 119859250970770)) (node (lf 1515577) (lf 990890333842407438) (lf 1515577) (lf 1515577)) (node (lf 134705812644005) (lf 8707601874500905631764) (lf 134705812644005) (lf 134705812644005)) (lf 3326211)) (node (node (lf 1008911880453062808) (lf 1144037461258649630) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12819325103) (lf 999897535378866224) (lf 12819325103) (lf 12819325103)) (node (lf 8389501029) (lf 9445804910420125663264) (lf 8389501029) (lf 8389501029)) (lf 3260743))) (node (node (node (lf 1171591) (lf 1035935127148740636) (lf 1171591) (lf 1171591)) (node (lf 368677) (lf 1135030263480287284) (lf 368677) (lf 368677)) (node (lf 6241820741) (lf 8560027917512914272268) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 8781713137456840015942) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283283) (lf 1144021519816441908) (lf 117110136283283) (lf 117110136283283)) (node (lf 97318457409704) (lf 666609714087493644) (lf 97318457409704) (lf 97318457409704)) (node (lf 1826911) (lf 8191093037137563779086) (lf 1826911) (lf 1826911)) (lf 115457138711704186634747998)) (node (node (lf 14832345237) (lf 1008923974476415000) (lf 14832345237) (lf 14832345237)) (node (lf 16711688377) (lf 135799618699284) (lf 16711688377) (lf 16711688377)) (node (lf 128108608413863) (lf 8707754996888236507156) (lf 128108608413863) (lf 128108608413863)) (lf 3522835)) (node (node (lf 95119098552483) (lf 1117002670025932840) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197695649) (lf 135805256138820) (lf 141300197695649) (lf 141300197695649)) (node (lf 1957999) (lf 8707755005684329529380) (lf 1957999) (lf 1957999)) (lf 3162463))) (node (node (node (lf 13423149208) (lf 878296496611885096) (lf 13423149208) (lf 13423149208)) (node (lf 130303739076749) (lf 9298113881832055013440) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 1062926485121695756) (lf 118211661586583) (lf 118211661586583)) (lf 974935)) (node (node (lf 10671562903) (lf 1116999922857476160) (lf 10671562903) (lf 10671562903)) (node (lf 3557072917) (lf 990868890009886732) (lf 3557072917) (lf 3557072917)) (node (lf 141302345490653) (lf 1044913185855406094) (lf 141302345490653) (lf 141302345490653)) (lf 9445881521099733975230)) (node (node (lf 105014166282383) (lf 9150368772665060474908) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091381) (lf 87968916733984) (lf 8389091381) (lf 8389091381)) (node (lf 8121032805) (lf 8707601881097975398432) (lf 8121032805) (lf 8121032805)) (lf 3195179)) (node (node (lf 3154452519) (lf 9297969755648862617644) (lf 3154452519) (lf 3154452519)) (node (lf 11953940565910645915652) (lf 1071978769118249054) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9372022478413690945710) (lf 891809487940780080) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3441009))) (node (node (node (lf 113261375897743) (lf 878307491996762156) (lf 113261375897743) (lf 113261375897743)) (node (lf 131404458762415) (lf 1117018065336205412) (lf 131404458762415) (lf 131404458762415)) (node (lf 8255152219) (lf 8781650055176219508748) (lf 8255152219) (lf 8255152219)) (lf 8389615707)) (node (node (lf 101715631349909) (lf 1144030866671910996) (lf 101715631349909) (lf 101715631349909)) (node (lf 93696104730989123072213014) (lf 666610813599121422) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930162520133) (lf 9445777878926756741134) (lf 59930162520133) (lf 59930162520133)) (lf 141304359002305)) (node (node (lf 4362346521) (lf 1008923974744850460) (lf 4362346521) (lf 4362346521)) (node (lf 11658900736126092673052) (lf 135800692441124) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1117020815994978472) (lf 1071944679626932256) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3309885)) (node (node (lf 57728185999397) (lf 1117015864433901612) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695949) (lf 8117206980551277395980) (lf 1695949) (lf 1695949)) (node (lf 8657903665) (lf 8781641067768174051376) (lf 8657903665) (lf 8657903665)) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 1144021517937393688) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 7822284277342989189172) (lf 15637881001) (lf 15637881001)) (node (lf 16040714383) (lf 7305631306099873546252) (lf 16040714383) (lf 16040714383)) (node (lf 1859763) (lf 1071977664975962180) (lf 1859763) (lf 1859763))) (node (node (lf 29139004497941) (lf 1144021519413788718) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362477613) (lf 1135043460572610680) (lf 4362477613) (lf 4362477613)) (node (lf 123709890928845) (lf 720654010268516366) (lf 123709890928845) (lf 123709890928845)) (lf 141304224719085)) (node (node (lf 51129505521685) (lf 1144052856904466556) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639541) (lf 1044933529370951694) (lf 8120639541) (lf 8120639541)) (node (lf 1099005867797004452) (lf 8117360107336654782484) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195149)) (node (node (lf 15235063971) (lf 9150359772062875484200) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 1112518862144634928) (lf 17114325167) (lf 17114325167)) (node (lf 130307900350637) (lf 8191147092427720228900) (lf 130307900350637) (lf 130307900350637)) (lf 3260747))) (node (node (node (lf 10134610055) (lf 878296495940796446) (lf 10134610055) (lf 10134610055)) (node (lf 892973) (lf 9298023806540972556346) (lf 892973) (lf 892973)) (node (lf 121510330785941) (lf 792710504794947596) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 8781713149551467921500) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136348821) (lf 123158390063162) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 720652909616037900) (lf 1466419) (lf 1466419)) (node (lf 1576329145188302878) (lf 9445471634152094990350) (lf 1576329145188302878) (lf 1576329145188302878)) (lf 141304358985967)) (node (node (lf 121506840682637) (lf 1008893188418813980) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 999897533499818004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9076870068535266394310) (lf 9445723839029763080212) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440927)) (node (node (lf 125905692565667) (lf 1008923975550156840) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027620231119008) (lf 130853897093188) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927727) (lf 8707854084876131860516) (lf 7449927727) (lf 7449927727)) (lf 3391845))) (node (node (node (lf 11544002701) (lf 878307491728326696) (lf 11544002701) (lf 11544002701)) (node (lf 129754184654988) (lf 1135030264285593664) (lf 129754184654988) (lf 129754184654988)) (node (lf 1108003719927611542) (lf 8191246158425383026700) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023639)) (node (node (lf 14429642899) (lf 116561655914580) (lf 14429642899) (lf 14429642899)) (node (lf 134702591025301) (lf 1112511163147206668) (lf 134702591025301) (lf 134702591025301)) (node (lf 140752589668572) (lf 8117459183229922230286) (lf 140752589668572) (lf 140752589668572)) (lf 70927023841401)) (node (node (lf 14966579351) (lf 9297969746852769595420) (lf 14966579351) (lf 14966579351)) (node (lf 4362510381) (lf 1112510064977739808) (lf 4362510381) (lf 4362510381)) (node (lf 136904835916005) (lf 7305703374689027883040) (lf 136904835916005) (lf 136904835916005)) (lf 3326251)) (node (node (lf 11745435815) (lf 1008911881190506540) (lf 11745435815) (lf 11745435815)) (node (lf 1468229558381068294) (lf 1112519965414375528) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7449976881) (lf 1062946276330995760) (lf 7449976881) (lf 7449976881)) (lf 3359091))) (node (node (node (lf 122893) (lf 123158389948460) (lf 122893) (lf 122893)) (node (lf 855780697969049742) (lf 1026943874570682452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16846135515) (lf 9445777877827245113356) (lf 16846135515) (lf 16846135515)) (lf 16980599003)) (node (node (lf 10671595667) (lf 1135024766928781398) (lf 10671595667) (lf 10671595667)) (node (lf 1515671) (lf 720654009127665678) (lf 1515671) (lf 1515671)) (node (lf 59930430971941) (lf 6051252713483388846100) (lf 59930430971941) (lf 59930430971941)) (lf 141304224751841)) (node (node (lf 123705863954589) (lf 1135030261869674524) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592287) (lf 1112516662316040228) (lf 4362592287) (lf 4362592287)) (node (lf 893035) (lf 8781541979780278698016) (lf 893035) (lf 893035)) (lf 3440961)) (node (node (lf 10920940896786848227366) (lf 9298185928430976794668) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695939) (lf 8781289767206029213708) (lf 1695939) (lf 1695939)) (node (lf 1007733) (lf 8781650074967428808752) (lf 1007733) (lf 1007733)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 878296495538143256) (lf 155653) (lf 155653)) (node (lf 11879653543) (lf 123158725509166) (lf 11879653543) (lf 11879653543)) (node (lf 1925339) (lf 666609715228344332) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 8781713125362212110384) (lf 2007267) (lf 2007267))) (node (node (lf 401441) (lf 1144021519279570988) (lf 401441) (lf 401441)) (node (lf 1071961176664227982) (lf 9372081013107238862932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1794259) (lf 6051198666989325418510) (lf 1794259) (lf 1794259)) (lf 16846250171)) (node (node (lf 12550660243) (lf 138553499082876) (lf 12550660243) (lf 12550660243)) (node (lf 1564839) (lf 792711603165724686) (lf 1564839) (lf 1564839)) (node (lf 64328208785445) (lf 8560009907512451268628) (lf 64328208785445) (lf 64328208785445)) (lf 1157564759124410560)) (node (node (lf 123705863938201) (lf 9298275991627431346204) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228243487) (lf 98418102403120) (lf 4228243487) (lf 4228243487)) (node (lf 15906726115) (lf 8707863089876363362336) (lf 15906726115) (lf 15906726115)) (lf 3227973))) (node (node (node (lf 4630618117) (lf 878300893853155356) (lf 4630618117) (lf 4630618117)) (node (lf 1342130966965370924) (lf 1135017069340753972) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14430150867) (lf 8781370831999322030092) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 1153043558988234820) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840616371656237074) (lf 954870335466537012) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 532529) (lf 9372081032898448162936) (lf 532529) (lf 532529)) (node (lf 139103053717661) (lf 8707583856803861233678) (lf 139103053717661) (lf 139103053717661)) (lf 1153060609606975724)) (node (node (lf 51129237020685) (lf 7896017195049270280216) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120639529) (lf 1152999578522771470) (lf 8120639529) (lf 8120639529)) (node (lf 61029808136231) (lf 9445525680646158417940) (lf 61029808136231) (lf 61029808136231)) (lf 3162383)) (node (node (lf 55528357437477) (lf 8412553059507934543912) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575969) (lf 1153057306105086000) (lf 8657575969) (lf 8657575969)) (node (lf 139104127393965) (lf 990882084149559332) (lf 139104127393965) (lf 139104127393965)) (lf 3277145))) (node (node (node (lf 11342651527) (lf 109964250300446) (lf 11342651527) (lf 11342651527)) (node (lf 7315267629) (lf 1135030263882940474) (lf 7315267629) (lf 7315267629)) (node (lf 1098999269653364884) (lf 8707655913298387664908) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 9445804950002544263272) (lf 16443547861) (lf 16443547861))) (node (node (lf 954862087519273109) (lf 1144021520219095098) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1482931) (lf 1112479277309526028) (lf 1482931) (lf 1482931)) (node (lf 140202833862815) (lf 8560081961807954444302) (lf 140202833862815) (lf 140202833862815)) (lf 141304358756543)) (node (node (lf 86441664369572614550765582) (lf 8486258964412544385052) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 137451705688242) (lf 806234503990509600) (lf 137451705688242) (lf 137451705688242)) (node (lf 1908841) (lf 8781713109969049321492) (lf 1908841) (lf 1908841)) (lf 3326245)) (node (node (lf 125906229502117) (lf 9150620980841263448104) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1071965574978715718) (lf 581699) (lf 581699)) (node (lf 140203773452463) (lf 8781650068370359042084) (lf 140203773452463) (lf 140203773452463)) (lf 3539303))) (node (node (node (lf 3154370575) (lf 1026927928699289640) (lf 3154370575) (lf 3154370575)) (node (lf 7449485359) (lf 1026937276695609428) (lf 7449485359) (lf 7449485359)) (node (lf 8120885273) (lf 8191345237617185357836) (lf 8120885273) (lf 8120885273)) (lf 1153058410315284712)) (node (node (lf 1253401) (lf 138551888470140) (lf 1253401) (lf 1253401)) (node (lf 9002839869819446395028) (lf 1112518859728715788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6913040483) (lf 8707854072781503954958) (lf 6913040483) (lf 6913040483)) (lf 8658083905)) (node (node (lf 122608365592719) (lf 1035937875927810076) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389042221) (lf 1062947929088426016) (lf 8389042221) (lf 8389042221)) (node (lf 128108608430249) (lf 8781442900588476366880) (lf 128108608430249) (lf 128108608430249)) (lf 3391797)) (node (node (lf 11745419399) (lf 1026930677746794540) (lf 11745419399) (lf 11745419399)) (node (lf 8486430125394151096454) (lf 1153057310265835630) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909361) (lf 8560181059691454447664) (lf 909361) (lf 909361)) (lf 3375481)))) (node (node (node (node (lf 548871) (lf 954870333587488792) (lf 548871) (lf 548871)) (node (lf 11879653541) (lf 9150611976940543574062) (lf 11879653541) (lf 11879653541)) (node (lf 15906480269) (lf 8559955859918876213260) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 999907975236206660) (lf 2023651) (lf 2023651))) (node (node (lf 10109185075051545919507) (lf 954870335063883822) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 3288719405) (lf 1135030265761988694) (lf 3288719405) (lf 3288719405)) (node (lf 1567320846287716436) (lf 8117234003248553295886) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 8658067565)) (node (node (lf 119857371906194) (lf 1135032463510175844) (lf 119857371906194) (lf 119857371906194)) (node (lf 2023591) (lf 135799216046094) (lf 2023591) (lf 2023591)) (node (lf 130307497681061) (lf 8117306064141126238228) (lf 130307497681061) (lf 130307497681061)) (lf 3162371)) (node (node (lf 1008894837821505688) (lf 9298113863140357341214) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575599) (lf 990890336124108848) (lf 12953575599) (lf 12953575599)) (node (lf 1941613) (lf 9445777888822361391136) (lf 1941613) (lf 1941613)) (lf 3162439))) (node (node (node (lf 1105927) (lf 963877533110681628) (lf 1105927) (lf 1105927)) (node (lf 401453) (lf 9298113875234985246772) (lf 401453) (lf 401453)) (node (lf 14698569875) (lf 7305649320498383061004) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 1071986461069115460) (lf 8389566549) (lf 8389566549))) (node (node (lf 86321931657363) (lf 1035935128759353396) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751766697) (lf 806222408020246540) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298167940976811278492) (lf 738668408778031118) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153060609204256988)) (node (node (lf 10805813389) (lf 9298023787849274884120) (lf 10805813389) (lf 10805813389)) (node (lf 16711622837) (lf 792714901700608020) (lf 16711622837) (lf 16711622837)) (node (lf 128108608643271) (lf 1062930883168206868) (lf 128108608643271) (lf 128108608643271)) (lf 3375377)) (node (node (lf 88255274378863047984037892) (lf 7822284270745919422504) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197744801) (lf 122057803939908) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135037413930401964) (lf 1071946878650187812) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3277149))) (node (node (node (lf 13423018118) (lf 1116999920575774750) (lf 13423018118) (lf 13423018118)) (node (lf 97318390243469) (lf 9298194943326812946490) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054855) (lf 990868890010025996) (lf 6376054855) (lf 6376054855)) (lf 991351)) (node (node (lf 2080563207) (lf 123158390112320) (lf 2080563207) (lf 2080563207)) (node (lf 1482805) (lf 135799081828364) (lf 1482805) (lf 1482805)) (node (lf 9371954918371161129118) (lf 891790796243107854) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 140203773386943)) (node (node (lf 14966595743) (lf 7822194192156302082076) (lf 14966595743) (lf 14966595743)) (node (lf 8389140539) (lf 1112485875721568288) (lf 8389140539) (lf 8389140539)) (node (lf 8121032807) (lf 8117306070738196004896) (lf 8121032807) (lf 8121032807)) (lf 3457321)) (node (node (lf 1026919682631049378) (lf 7084360466799689891884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1459221260487139394) (lf 1071977669606621276) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1076488969238724782) (lf 8781713118765142343716) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3309933))) (node (node (node (lf 95668115988614) (lf 1144021519011135528) (lf 95668115988614) (lf 95668115988614)) (node (lf 97318524477583) (lf 1035945575461994582) (lf 97318524477583) (lf 97318524477583)) (node (lf 1794139) (lf 9445723834631716569100) (lf 1794139) (lf 1794139)) (lf 1153058410315186360)) (node (node (lf 10268893333) (lf 1035944475614822484) (lf 10268893333) (lf 10268893333)) (node (lf 516147) (lf 1112519959240359948) (lf 516147) (lf 516147)) (node (lf 15504007331) (lf 8781650056275731136526) (lf 15504007331) (lf 15504007331)) (lf 8658034753)) (node (node (lf 4362346527) (lf 8412670146501176623132) (lf 4362346527) (lf 4362346527)) (node (lf 11658900736126495391788) (lf 1112519960582537248) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 136904835670185) (lf 999887084515262496) (lf 136904835670185) (lf 136904835670185)) (lf 3424567)) (node (node (lf 1384489) (lf 9298113870836938735660) (lf 1384489) (lf 1384489)) (node (lf 15570903238) (lf 6493893502061884063756) (lf 15570903238) (lf 15570903238)) (node (lf 1056877) (lf 8191345257408394657840) (lf 1056877) (lf 1056877)) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 1035935126880305176) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 7896044232040197341236) (lf 12416589993) (lf 12416589993)) (node (lf 13893165199) (lf 6051252709085342334988) (lf 13893165199) (lf 13893165199)) (node (lf 2056403) (lf 1153030364848504900) (lf 2056403) (lf 2056403))) (node (node (lf 1237139) (lf 1035935128356700206) (lf 1237139) (lf 1237139)) (node (lf 4362477615) (lf 1117018066946818148) (lf 4362477615) (lf 4362477615)) (node (lf 1567320846287667228) (lf 9445399576558056931342) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 141304224768237)) (node (node (lf 1286173) (lf 1144040762276560998) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 990869991333789710) (lf 4362543157) (lf 4362543157)) (node (lf 134706081079461) (lf 8781388850795878055956) (lf 134706081079461) (lf 134706081079461)) (lf 3547567)) (node (node (lf 1335331) (lf 7084324435803647606824) (lf 1335331) (lf 1335331)) (node (lf 12819325087) (lf 1044933531652653104) (lf 12819325087) (lf 12819325087)) (node (lf 7315693613) (lf 792723698934480932) (lf 7315693613) (lf 7315693613)) (lf 3162443))) (node (node (node (lf 1237127) (lf 1116999920441557020) (lf 1237127) (lf 1237127)) (node (lf 3020201997) (lf 7822284280641524072506) (lf 3020201997) (lf 3020201997)) (node (lf 6241820693) (lf 8707601870102859120652) (lf 6241820693) (lf 6241820693)) (node (lf 7852433461) (lf 8707863122861712195676) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339658901) (lf 878307492936286266) (lf 99516339658901) (lf 99516339658901)) (node (lf 105564995961004) (lf 806225706555179020) (lf 105564995961004) (lf 105564995961004)) (node (lf 69825364418591) (lf 8560027918612425900046) (lf 69825364418591) (lf 69825364418591)) (lf 115457138711704186634747966)) (node (node (lf 14832345229) (lf 8412679151501408124952) (lf 14832345229) (lf 14832345229)) (node (lf 12416524441) (lf 891811142442729492) (lf 12416524441) (lf 12416524441)) (node (lf 131407143526599) (lf 9445624759837960749076) (lf 131407143526599) (lf 131407143526599)) (lf 3227925)) (node (node (lf 99517145063587) (lf 1008922876038512680) (lf 99517145063587) (lf 99517145063587)) (node (lf 141300197630113) (lf 129754385449028) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960551) (lf 8781541981979301953572) (lf 7449960551) (lf 7449960551)) (lf 3211615))) (node (node (node (lf 1155085) (lf 878297596123529256) (lf 1155085) (lf 1155085)) (node (lf 96768634421388) (lf 9298122889031309770816) (lf 96768634421388) (lf 96768634421388)) (node (lf 122609976533143) (lf 1071933684510654476) (lf 122609976533143) (lf 122609976533143)) (lf 2040055)) (node (node (lf 10268893319) (lf 1135014321366990912) (lf 10268893319) (lf 10268893319)) (node (lf 7852171301) (lf 990890333708189708) (lf 7852171301) (lf 7852171301)) (node (lf 123710025212065) (lf 1062927584633323534) (lf 123710025212065) (lf 123710025212065)) (lf 9445881518900173848766)) (node (node (lf 122606352326799) (lf 900818891990007836) (lf 122606352326799) (lf 122606352326799)) (node (lf 3959791645) (lf 135800424005664) (lf 3959791645) (lf 3959791645)) (node (lf 7047258153) (lf 8781388857392947822624) (lf 7047258153) (lf 7047258153)) (lf 3244331)) (node (node (lf 6912548903) (lf 7084387488397454164012) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 1062977067421630568) (lf 1630279) (lf 1630279)) (node (lf 7449976937) (lf 990888681219326000) (lf 7449976937) (lf 7449976937)) (lf 3457393))) (node (node (node (lf 927837191354310790) (lf 109964250415148) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 131403519221903) (lf 1008923978502946900) (lf 131403519221903) (lf 131403519221903)) (node (lf 12765696389844770185298) (lf 9445732841830971326476) (lf 12765696389844770185298) (lf 12765696389844770185298)) (lf 8523833403)) (node (node (lf 12416393365) (lf 123159665205334) (lf 12416393365) (lf 12416393365)) (node (lf 1515699) (lf 806225706689396750) (lf 1515699) (lf 1515699)) (node (lf 59930162520101) (lf 8781713106670514438158) (lf 59930162520101) (lf 59930162520101)) (lf 141304358969569)) (node (node (lf 10625612834976808796184) (lf 9371909845535072895004) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1564735) (lf 1112510065246175268) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 1153009474127560736) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 89464347826477860678582308) (lf 1135030262943416364) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1679555) (lf 8190993956846249820172) (lf 1679555) (lf 1679555)) (node (lf 860209) (lf 9445723854422925869104) (lf 860209) (lf 860209)) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 878288799225069596) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034123428) (lf 7896071253637961613364) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998018190) (lf 8117288045344570212364) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1728691) (lf 1153042459476590660) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 878304193998700596) (lf 46732801155093) (lf 46732801155093)) (node (lf 401453) (lf 1144050659827368056) (lf 401453) (lf 401453)) (node (lf 139103322218709) (lf 7305631307199385174030) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069)) (node (node (lf 2214830093) (lf 7084252369413516525592) (lf 2214830093) (lf 2214830093)) (node (lf 4362543145) (lf 1112516660839645198) (lf 4362543145) (lf 4362543145)) (node (lf 1099008066820260004) (lf 8191147083631627206676) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244301)) (node (node (lf 15235080355) (lf 7084333443002902364200) (lf 15235080355) (lf 15235080355)) (node (lf 17114325151) (lf 1071953475719815216) (lf 17114325151) (lf 17114325151)) (node (lf 139104127639725) (lf 8560081973902582349860) (lf 139104127639725) (lf 139104127639725)) (lf 3342667))) (node (node (node (lf 11208351879) (lf 878297595452440606) (lf 11208351879) (lf 11208351879)) (node (lf 7315234829) (lf 1117002671233892410) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206549) (lf 7305703363693911605260) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114357) (lf 8707908159957497610334) (lf 16712114357) (lf 16712114357))) (node (node (lf 810733705035423890) (lf 1026927929907249210) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 434227) (lf 806232303625043980) (lf 434227) (lf 434227)) (node (lf 1576329145188270110) (lf 792711604306575374) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 141304358985951)) (node (node (lf 121506572181645) (lf 6862945485923151052828) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 1062947928283119636) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266394278) (lf 8707863083279293595668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277089)) (node (node (lf 125906229436579) (lf 1117015864165466152) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027620231053472) (lf 135805658841156) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 8523735087) (lf 8781641061171104284708) (lf 8523735087) (lf 8523735087)) (lf 3457381))) (node (node (node (lf 13691486349) (lf 954855485616971816) (lf 13691486349) (lf 13691486349)) (node (lf 129753983254668) (lf 1144037463540351040) (lf 129753983254668) (lf 129753983254668)) (node (lf 1108007568553853078) (lf 8560181039900245147660) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2039929)) (node (node (lf 10671546503) (lf 15034024131) (lf 10671546503) (lf 10671546503)) (node (lf 134702322458773) (lf 1044912086343639052) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709958095008) (lf 8560181040999756775438) (lf 123709958095008) (lf 123709958095008)) (lf 8658083965)) (node (node (lf 12819095695) (lf 900822190524940316) (lf 12819095695) (lf 12819095695)) (node (lf 4362510365) (lf 1044923081459916832) (lf 4362510365) (lf 4362510365)) (node (lf 128108608659657) (lf 8117360113933724549152) (lf 128108608659657) (lf 128108608659657)) (lf 3359023)) (node (node (lf 11342766215) (lf 9298023798844391161900) (lf 11342766215) (lf 11342766215)) (node (lf 127008023060679) (lf 1071986461069115443) (lf 127008023060679) (lf 127008023060679)) (node (lf 8657952873) (lf 1071953475719954480) (lf 8657952873) (lf 8657952873)) (lf 3391859))) (node (node (node (lf 270351) (lf 1026927928967725100) (lf 270351) (lf 270351)) (node (lf 1071961176731410598) (lf 1035951073825439828) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1810651) (lf 8781713105571002810380) (lf 1810651) (lf 1810651)) (lf 16980598971)) (node (node (lf 12550660253) (lf 1144031966183538774) (lf 12550660253) (lf 12550660253)) (node (lf 2023609) (lf 806232303759261710) (lf 2023609) (lf 2023609)) (node (lf 57731139018789) (lf 6493974571253223391252) (lf 57731139018789) (lf 57731139018789)) (lf 141304224751809)) (node (node (lf 106113677910169) (lf 1144037461124431900) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523358271) (lf 1062947929356861476) (lf 8523358271) (lf 8523358271)) (node (lf 909419) (lf 8560280130087163756576) (lf 909419) (lf 909419)) (lf 3522881)) (node (node (lf 10920940896786848227364) (lf 9150620983040286703660) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794255) (lf 9445372553860781031436) (lf 1794255) (lf 1794255)) (node (lf 1007715) (lf 9445732861622180626480) (lf 1007715) (lf 1007715)) (lf 3441023))))) (node (node (node (node (node (lf 286725) (lf 878297595049787416) (lf 286725) (lf 286725)) (node (lf 128104984289447) (lf 1008922876441165870) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173398220994) (lf 7305577262904345001996) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2007251) (lf 9445795912016963928112) (lf 2007251) (lf 2007251))) (node (node (lf 1225005489071439884) (lf 878300895061114926) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1450033) (lf 1026943874704900182) (lf 1450033) (lf 1450033)) (node (lf 2056411) (lf 6493920524759159963662) (lf 2056411) (lf 2056411)) (lf 9372081034554964132026)) (node (node (lf 14698143891) (lf 139653010710654) (lf 14698143891) (lf 14698143891)) (node (lf 1564823) (lf 806241099852414990) (lf 1564823) (lf 1564823)) (node (lf 107598678076773038304280612) (lf 8707583860102396117012) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124213952)) (node (node (lf 123708011454621) (lf 9372080982320913285148) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523341871) (lf 135801497747504) (lf 8523341871) (lf 8523341871)) (node (lf 16846266603) (lf 8781650066171335786528) (lf 16846266603) (lf 16846266603)) (lf 3260741))) (node (node (node (lf 2483200005) (lf 878304192388087836) (lf 2483200005) (lf 2483200005)) (node (lf 1342130966965354530) (lf 1144024268595511348) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698586323) (lf 9445453618654073847820) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 1062977062656868420) (lf 8121131093) (lf 8121131093))) (node (node (lf 83418980840614172431630340) (lf 963877534721294388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 135799215906830) (lf 97318524526761) (lf 97318524526761)) (node (lf 9298167940976811344076) (lf 8781370833098833657870) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153060609606975708)) (node (node (lf 6241361941) (lf 9150395792063801491480) (lf 6241361941) (lf 6241361941)) (node (lf 12953526453) (lf 1153057303823384590) (lf 12953526453) (lf 12953526453)) (node (lf 108203214782563847118798886) (lf 891794094777991188) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211535)) (node (node (lf 55528894308389) (lf 8486340035802906968104) (lf 55528894308389) (lf 55528894308389)) (node (lf 96718788228421268019740704) (lf 108863664209988) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1135037413930598604) (lf 999889283538518052) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3391835))) (node (node (node (lf 13490135175) (lf 123158389833758) (lf 13490135175) (lf 13490135175)) (node (lf 3020201997) (lf 8486529196882861523002) (lf 3020201997) (lf 3020201997)) (node (lf 134155184283796) (lf 8781442889593360089100) (lf 134155184283796) (lf 134155184283796)) (node (lf 16443547829) (lf 9445804952201567518828) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838675991) (lf 109964250579008) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 806241099718197260) (lf 1532083) (lf 1532083)) (node (lf 9371954918371161194702) (lf 8707655914397899292686) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140204578824415)) (node (node (lf 10805829783) (lf 9150341751067296202780) (lf 10805829783) (lf 10805829783)) (node (lf 4362559541) (lf 1112479278651703328) (lf 4362559541) (lf 4362559541)) (node (lf 7047274597) (lf 6493992592248802672672) (lf 7047274597) (lf 7047274597)) (lf 3375401)) (node (node (lf 810742502202319010) (lf 7084333445201925619756) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630403) (lf 999920075568562268) (lf 1630403) (lf 1630403)) (node (lf 140203773255855) (lf 8707908128071660404772) (lf 140203773255855) (lf 140203773255855)) (lf 3178861))) (node (node (node (lf 25840603750407) (lf 1035935127954047016) (lf 25840603750407) (lf 25840603750407)) (node (lf 4228243471) (lf 1035944475950366804) (lf 4228243471) (lf 4228243471)) (node (lf 8120868889) (lf 8560280119092047478796) (lf 8120868889) (lf 8120868889)) (lf 9445854497302812360888)) (node (node (lf 2214797333) (lf 139651400097918) (lf 2214797333) (lf 2214797333)) (node (lf 1098977826827436180) (lf 1071933684510515212) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504023779) (lf 8781641049076476379150) (lf 15504023779) (lf 15504023779)) (lf 8658067577)) (node (node (lf 8191210140627843072142) (lf 1117002669220626460) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389042205) (lf 1112518861070893088) (lf 8389042205) (lf 8389042205)) (node (lf 136904835899593) (lf 9445525687243228184608) (lf 136904835899593) (lf 136904835899593)) (lf 3473717)) (node (node (lf 15503581351) (lf 1035937877001551916) (lf 15503581351) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 5460875833932270125068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8657936489) (lf 8707755012281399296048) (lf 8657936489) (lf 8657936489)) (lf 3408249)))) (node (node (node (node (lf 286739) (lf 963877532842246168) (lf 286739) (lf 286739)) (node (lf 128104984289445) (lf 7084387492795500675124) (lf 128104984289445) (lf 128104984289445)) (node (lf 129757137707148) (lf 8707529812508821061644) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023635) (lf 1044943972181000260) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 10134659219) (lf 10134659219)) (node (lf 3288719401) (lf 9150611998930776129622) (lf 3288719401) (lf 3288719401)) (node (lf 1567303803656110108) (lf 8559955861018387841038) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 8658067549)) (node (node (lf 119859250970780) (lf 1144039662764933220) (lf 119859250970780) (lf 119859250970780)) (node (lf 2023575) (lf 1112497969141694478) (lf 2023575) (lf 2023575)) (node (lf 134706081112293) (lf 8191093040436098662420) (lf 134706081112293) (lf 134706081112293)) (lf 3227907)) (node (node (lf 1008911880453079196) (lf 1117015863494377502) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12953575583) (lf 1112510066051481648) (lf 12953575583) (lf 12953575583)) (node (lf 7315742821) (lf 8781713116566119088160) (lf 7315742821) (lf 7315742821)) (lf 3211591))) (node (node (node (lf 4764852231) (lf 123158389817372) (lf 4764852231) (lf 4764852231)) (node (lf 3288702989) (lf 9298122882434240004148) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 8117306059743079727116) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 1153052355081388100) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516071190675) (lf 1116999922052169780) (lf 99516071190675) (lf 99516071190675)) (node (lf 864788446912544936) (lf 639588120886624268) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298154428528259072156) (lf 7305649321597894688782) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2089087)) (node (node (lf 14832378013) (lf 123158725328920) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 806241100255068180) (lf 12953526441) (lf 12953526441)) (node (lf 131407277777095) (lf 1071938082557165588) (lf 131407277777095) (lf 131407277777095)) (lf 3440913)) (node (node (lf 88255274414894044026257412) (lf 1008911880922071080) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115288670369) (lf 135804584968260) (lf 106115288670369) (lf 106115288670369)) (node (lf 9298226494919463764140) (lf 8117459195324550135844) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293533))) (node (node (node (lf 13423149190) (lf 1135014319085289502) (lf 13423149190) (lf 13423149190)) (node (lf 130304007577765) (lf 123158725656640) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839052823) (lf 999876089398984716) (lf 5839052823) (lf 5839052823)) (lf 1040503)) (node (node (lf 5838725143) (lf 1026927930309902400) (lf 5838725143) (lf 5838725143)) (node (lf 3825639461) (lf 891811141905858572) (lf 3825639461) (lf 3825639461)) (node (lf 9371954918370892693662) (lf 990869989521653774) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099734106334)) (node (node (lf 88521357582479) (lf 7895981168451274506268) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959857197) (lf 87965494042656) (lf 3959857197) (lf 3959857197)) (node (lf 7047274537) (lf 8191093047033168429088) (lf 7047274537) (lf 7047274537)) (lf 3522857)) (node (node (lf 1026919682631073957) (lf 1008905284120641580) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1459212463387459588) (lf 1112519964609069148) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1144045712696787118) (lf 9445795905419894161444) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3342701))) (node (node (node (lf 113260302033030) (lf 878300894926897196) (lf 113260302033030) (lf 113260302033030)) (node (lf 131403519221927) (lf 136354475868280) (lf 131403519221927) (lf 131403519221927)) (node (lf 6376104027) (lf 8560289126291302236172) (lf 6376104027) (lf 6376104027)) (lf 2056315)) (node (node (lf 10805780631) (lf 1117009268907638868) (lf 10805780631) (lf 10805780631)) (node (lf 417831) (lf 1153019920293822476) (lf 417831) (lf 417831)) (node (lf 8634112179769926238370) (lf 8707908115977032499214) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002361)) (node (node (lf 2214830105) (lf 9150539909450900865052) (lf 2214830105) (lf 2214830105)) (node (lf 11658900736126495326236) (lf 806241101328810020) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 1117020816129425576) (lf 1044923081460056096) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3473719)) (node (node (lf 57727112241189) (lf 1008923975818592300) (lf 57727112241189) (lf 57727112241189)) (node (lf 876635) (lf 639588117464072204) (lf 876635) (lf 876635)) (node (lf 892977) (lf 8560280138883256778800) (lf 892977) (lf 892977)) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 1116999920173121560) (lf 1597575) (lf 1597575)) (node (lf 128105521225897) (lf 1008908583192444980) (lf 128105521225897) (lf 128105521225897)) (node (lf 16040845519) (lf 6493974566855176880140) (lf 16040845519) (lf 16040845519)) (node (lf 2056371) (lf 1044956066809086020) (lf 2056371) (lf 2056371))) (node (node (lf 1728659) (lf 1116999921649516590) (lf 1728659) (lf 1728659)) (node (lf 401455) (lf 1135032465456332900) (lf 401455) (lf 401455)) (node (lf 123709890978005) (lf 6051252710184853962766) (lf 123709890978005) (lf 123709890978005)) (lf 141304224768221)) (node (node (lf 18143888187405) (lf 1135043458626453624) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639465) (lf 1112510063769780238) (lf 3825639465) (lf 3825639465)) (node (lf 1099008067021611234) (lf 792714902841458708) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3383707)) (node (node (lf 303139) (lf 7822194198753371848744) (lf 303139) (lf 303139)) (node (lf 17114325179) (lf 1112516663121346608) (lf 17114325179) (lf 17114325179)) (node (lf 8389500973) (lf 7305703376888051138596) (lf 8389500973) (lf 8389500973)) (lf 3195211))) (node (node (node (lf 1368199) (lf 1135014318951071772) (lf 1368199) (lf 1368199)) (node (lf 7315234853) (lf 7896071256936496496698) (lf 7315234853) (lf 7315234853)) (node (lf 5704818709) (lf 8781388846397831544844) (lf 5704818709) (lf 5704818709)) (node (lf 16980582645) (lf 9445732885811436437596) (lf 16980582645) (lf 16980582645))) (node (node (lf 117108525703317) (lf 109964250529850) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995961000) (lf 666609718650896396) (lf 105564995961000) (lf 105564995961000)) (node (lf 1576329145188302934) (lf 8707601871202370748430) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 115457138711704186634616894)) (node (node (lf 88521223348365) (lf 1117015863091724312) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622825) (lf 990873288056397844) (lf 16711622825) (lf 16711622825)) (node (lf 131407143526567) (lf 8560280123490093989908) (lf 131407143526567) (lf 131407143526567)) (lf 3277077)) (node (node (lf 125905424130211) (lf 9298113868637915480104) (lf 125905424130211) (lf 125905424130211)) (node (lf 869299194036617376) (lf 135805524607044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8523735147) (lf 8191345250811324891172) (lf 8523735147) (lf 8523735147)) (lf 3277151))) (node (node (node (lf 3020136461) (lf 878300894658461736) (lf 3020136461) (lf 3020136461)) (node (lf 129754184655012) (lf 9371909865326282195008) (lf 129754184655012) (lf 129754184655012)) (node (lf 1108007568553951430) (lf 1152998479011282956) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2089207)) (node (node (lf 14429659287) (lf 1144021520621748288) (lf 14429659287) (lf 14429659287)) (node (lf 93091568007182266614972436) (lf 1112510063635562508) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 141302345490593) (lf 1071934784022282254) (lf 141302345490593) (lf 141302345490593)) (lf 9408965512754617893054)) (node (node (lf 122608365609119) (lf 7822230220953321111580) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389091373) (lf 990879885126164512) (lf 8389091373) (lf 8389091373)) (node (lf 66527500738601) (lf 9445471644047699640352) (lf 66527500738601) (lf 66527500738601)) (lf 3260715)) (node (node (lf 6912598055) (lf 8412553061706957799468) (lf 6912598055) (lf 6912598055)) (node (lf 1468229559387742274) (lf 1112518865902731368) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 8657952877) (lf 999895880608284720) (lf 8657952877) (lf 8657952877)) (lf 3482023))) (node (node (node (lf 2214715405) (lf 954870334929666092) (lf 2214715405) (lf 2214715405)) (node (lf 131403384938639) (lf 8412679184486756958292) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967087323) (lf 8707908114877520871436) (lf 14967087323) (lf 14967087323)) (lf 17114833147)) (node (node (lf 12416458905) (lf 1026938375871692886) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 666610818162524174) (lf 1564857) (lf 1564857)) (node (lf 55531981545509) (lf 9445795893325266255886) (lf 55531981545509) (lf 55531981545509)) (lf 141304358969537)) (node (node (lf 88521357631641) (lf 1026943870812586012) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592315) (lf 999897534573559844) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 8117459193125526880288) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 10920940892388331929636) (lf 1144037462198173740) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1794253) (lf 8559928838321111941132) (lf 1794253) (lf 1794253)) (node (lf 1056817) (lf 8560289146082511536176) (lf 1056817) (lf 1056817)) (lf 3359103)))) (node (node (node (node (lf 106663500726406) (lf 878294296783290396) (lf 106663500726406) (lf 106663500726406)) (node (lf 3959808045) (lf 1008911881727377460) (lf 3959808045) (lf 3959808045)) (node (lf 1728595) (lf 8191075021639542636556) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 1044957166320730180) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801187861) (lf 878307492533633076) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362477609) (lf 9150621013826612281444) (lf 4362477609) (lf 4362477609)) (node (lf 123709890928797) (lf 8117288046444081840142) (lf 123709890928797) (lf 123709890928797)) (lf 141304224653533)) (node (node (lf 51129505521677) (lf 8412490000317058220056) (lf 51129505521677) (lf 51129505521677)) (node (lf 4362543129) (lf 1062947927880466446) (lf 4362543129) (lf 4362543129)) (node (lf 1099008067021611172) (lf 8560081965106489327636) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260685)) (node (node (lf 1017911383462019235) (lf 1008901985317273640) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1581121) (lf 1071955129416925232) (lf 1581121) (lf 1581121)) (node (lf 139104127590605) (lf 8707655926492527198244) (lf 139104127590605) (lf 139104127590605)) (lf 3178841))) (node (node (node (lf 13355835527) (lf 878300893987373086) (lf 13355835527) (lf 13355835527)) (node (lf 3288703013) (lf 1135017069743407162) (lf 3288703013) (lf 3288703013)) (node (lf 134155184283858) (lf 8117360102938608271372) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980549861) (lf 8781713150650979549278) (lf 16980549861) (lf 16980549861))) (node (node (lf 954848893111279762) (lf 1035935129162006586) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 483379) (lf 720652914179440652) (lf 483379) (lf 483379)) (node (lf 140202833862871) (lf 7305703364793423233038) (lf 140202833862871) (lf 140202833862871)) (lf 141304358985919)) (node (node (lf 990879889489035404) (lf 7084306414808068325404) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 516155) (lf 1112518860265586708) (lf 516155) (lf 516155)) (node (lf 9076843046387410583718) (lf 9445732846229017837588) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178789)) (node (node (lf 99517413531813) (lf 1135030262674980904) (lf 99517413531813) (lf 99517413531813)) (node (lf 9445602264933327044768) (lf 990900781685899334) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291503) (lf 9445723847825856102436) (lf 69826438291503) (lf 69826438291503)) (lf 3359079))) (node (node (node (lf 13691617421) (lf 954870334661230632) (lf 13691617421) (lf 13691617421)) (node (lf 1062946280693858444) (lf 9298276011418640646208) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798001593970114710) (lf 8707754992490189996044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113643749955258445950943288)) (node (node (lf 14429708439) (lf 125357748936804) (lf 14429708439) (lf 14429708439)) (node (lf 828761849185206420) (lf 1044933529236733964) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1153045214564941984) (lf 8707754993589701623822) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023841345)) (node (node (lf 14966579343) (lf 9150422815860589019164) (lf 14966579343) (lf 14966579343)) (node (lf 8389140533) (lf 1044933530578911264) (lf 8389140533) (lf 8389140533)) (node (lf 128108608659625) (lf 8191147090228696973344) (lf 128108608659625) (lf 128108608659625)) (lf 3440943)) (node (node (lf 15503532199) (lf 954873083708735532) (lf 15503532199) (lf 15503532199)) (node (lf 127007083520135) (lf 1112519965682810988) (lf 127007083520135) (lf 127007083520135)) (node (lf 909417) (lf 1153018270220582960) (lf 909417) (lf 909417)) (lf 3424627))) (node (node (node (lf 401423) (lf 1035935128222482476) (lf 401423) (lf 401423)) (node (lf 1071953480082833550) (lf 1117015867118256212) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14967070931) (lf 9445795892225754628108) (lf 14967070931) (lf 14967070931)) (lf 17114816747)) (node (node (lf 14698143901) (lf 125359359549540) (lf 14698143901) (lf 14698143901)) (node (lf 1564851) (lf 1112477078420455438) (lf 1564851) (lf 1564851)) (node (lf 64328745918533) (lf 720657308803399700) (lf 64328745918533) (lf 64328745918533)) (lf 141304224555201)) (node (node (lf 123705863954585) (lf 8486529180390187106332) (lf 123705863954585) (lf 123705863954585)) (node (lf 4228341807) (lf 1071946878650048548) (lf 4228341807) (lf 4228341807)) (node (lf 876643) (lf 8707854082677108604960) (lf 876643) (lf 876643)) (lf 3547567)) (node (node (lf 97318121824421) (lf 1008905284254859310) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925327) (lf 5903624713299868942348) (lf 1925327) (lf 1925327)) (node (lf 111830139851395718072385586) (lf 8707908134668730171440) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3539327))))) (node (node (node (node (node (lf 155655) (lf 878300893584719896) (lf 155655) (lf 155655)) (node (lf 15637749927) (lf 9298113871936450363438) (lf 15637749927) (lf 15637749927)) (node (lf 15906611405) (lf 8117234002149041668108) (lf 15906611405) (lf 15906611405)) (node (lf 2007219) (lf 9445804919216218685488) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 878307492130979886) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 1035951073959657558) (lf 26941189365801) (lf 26941189365801)) (node (lf 1810525) (lf 666610814739972110) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 14698373279) (lf 1035953271707844708) (lf 14698373279) (lf 14698373279)) (node (lf 2023615) (lf 1112485874513608718) (lf 2023615) (lf 2023615)) (node (lf 130307766132963) (lf 8781370836397368541204) (lf 130307766132963) (lf 130307766132963)) (lf 1157564758855778496)) (node (node (lf 123708011454617) (lf 1035937876062027806) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 1112497971423395888) (lf 8523341855) (lf 8523341855)) (node (lf 16040943843) (lf 8707908125872637149216) (lf 16040943843) (lf 16040943843)) (lf 3293509))) (node (node (node (lf 4630683653) (lf 878307490923020316) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7896161325630509187124) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 6493992581253686394892) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 1071984262045827140) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980840616371454885892) (lf 123158390014004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106114751783085) (lf 135800423866400) (lf 106114751783085) (lf 106114751783085)) (node (lf 8265136760400524181660) (lf 9445453619753585475598) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153060609606910172)) (node (node (lf 6241361933) (lf 9297969744653746339864) (lf 6241361933) (lf 6241361933)) (node (lf 12416622761) (lf 720657307662549012) (lf 12416622761) (lf 12416622761)) (node (lf 108203214755541699262988326) (lf 990873288056537108) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293455)) (node (node (lf 55528894341157) (lf 9150422822457658785832) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691323553) (lf 120958292295748) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135037413930598572) (lf 1044925280483311652) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3178845))) (node (node (node (lf 13490266265) (lf 1026927928028200990) (lf 13490266265) (lf 13490266265)) (node (lf 7315234853) (lf 9150611983537613340730) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 9445525676248111906828) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 2080563219) (lf 954870336271843392) (lf 2080563219) (lf 2080563219)) (node (lf 1466531) (lf 1112485874379390988) (lf 1466531) (lf 1466531)) (node (lf 8265145767599913156766) (lf 8781442890692871716878) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578824383)) (node (node (lf 10805829775) (lf 9297915703657241051164) (lf 10805829775) (lf 10805829775)) (node (lf 4362559533) (lf 792721498770374688) (lf 4362559533) (lf 4362559533)) (node (lf 66527500755045) (lf 738678304382681120) (lf 66527500755045) (lf 66527500755045)) (lf 3408169)) (node (node (lf 1026915284316102818) (lf 1008901985585709100) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1728707) (lf 1062970470351863900) (lf 1728707) (lf 1728707)) (node (lf 1144045712696983758) (lf 8781695104366632828964) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3244397))) (node (node (node (lf 1215997190170861574) (lf 1116999921246863400) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 7449468943) (lf 1135023667752697940) (lf 7449468943) (lf 7449468943)) (node (lf 189121772027928) (lf 8707854071681992327180) (lf 189121772027928) (lf 189121772027928)) (lf 1153058410315284664)) (node (node (lf 3825410069) (lf 123159530987604) (lf 3825410069) (lf 3825410069)) (node (lf 466995) (lf 1071955127001006092) (lf 466995) (lf 466995)) (node (lf 15369789603) (lf 8560289127390813863950) (lf 15369789603) (lf 15369789603)) (lf 70926889590849)) (node (node (lf 1318945) (lf 1135017067730141212) (lf 1318945) (lf 1318945)) (node (lf 8388976669) (lf 1071944679626792992) (lf 8388976669) (lf 8388976669)) (node (lf 136904835899561) (lf 891800691847757856) (lf 136904835899561) (lf 136904835899561)) (lf 3359031)) (node (node (lf 15503515783) (lf 1117002670294368300) (lf 15503515783) (lf 15503515783)) (node (lf 8486466157489704943750) (lf 5903597691702104670220) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893033) (lf 8781541988576371720240) (lf 893033) (lf 893033)) (lf 3424633)))) (node (node (node (node (lf 9518817198302440767492) (lf 123158389784600) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416524453) (lf 900822192135553076) (lf 12416524453) (lf 12416524453)) (node (lf 14966972615) (lf 8781316788803793485836) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 1062958370958917700) (lf 2023603) (lf 2023603))) (node (node (lf 1220755) (lf 123158389964846) (lf 1220755) (lf 1220755)) (node (lf 3288719401) (lf 9371981935014948159574) (lf 3288719401) (lf 3288719401)) (node (lf 1567320846287716380) (lf 8707529813608332689422) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 8389566557)) (node (node (lf 119859250954386) (lf 1117019164512288870) (lf 119859250954386) (lf 119859250954386)) (node (lf 9076653869361316282518) (lf 990869989521514510) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307766132901) (lf 8560027921910960783380) (lf 130307766132901) (lf 130307766132901)) (lf 3318163)) (node (node (lf 1008911880453079192) (lf 1135030262003892254) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114341567) (lf 999895880608145456) (lf 17114341567) (lf 17114341567)) (node (lf 8389501035) (lf 9445795903220870905888) (lf 8389501035) (lf 8389501035)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 1026927927893983260) (lf 4765048839) (lf 4765048839)) (node (lf 7315267629) (lf 1026943872423198772) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 8191093036038052151308) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 8707854103567829532742) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516339626131) (lf 1135014320561684532) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544936) (lf 1112467182681440268) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298167940976408625308) (lf 8117306060842591354894) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023726687)) (node (node (lf 10537312397) (lf 1008922874964770840) (lf 10537312397) (lf 10537312397)) (node (lf 12953526425) (lf 98416223354900) (lf 12953526425) (lf 12953526425)) (node (lf 131407277777063) (lf 1153002877057794068) (lf 131407277777063) (lf 131407277777063)) (lf 3391763)) (node (node (lf 88255274414894044227608580) (lf 1026930677478359080) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197695665) (lf 127555362160708) (lf 141300197695665) (lf 141300197695665)) (node (lf 1135037413527748780) (lf 8560181053094384680996) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3342685))) (node (node (node (lf 109962438312070) (lf 1144021518340046878) (lf 109962438312070) (lf 109962438312070)) (node (lf 130304007577741) (lf 1008922877649125440) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 1044912086343778316) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 10268893331) (lf 1035935129564659776) (lf 10268893331) (lf 10268893331)) (node (lf 3825639445) (lf 1112497969007476748) (lf 3825639445) (lf 3825639445)) (node (lf 9371950412022486253726) (lf 999877188910612494) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099734106302)) (node (node (lf 122606352326807) (lf 9371720694350722990108) (lf 122606352326807) (lf 122606352326807)) (node (lf 3959857181) (lf 98417028661280) (lf 3959857181) (lf 3959857181)) (node (lf 66527500754985) (lf 8560027928508030550048) (lf 66527500754985) (lf 66527500754985)) (lf 3162411)) (node (node (lf 1368103) (lf 8412526040109193527340) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 1112516666208354398) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1144045712428351662) (lf 9445804912619148918820) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3285391))) (node (node (node (lf 113261375774854) (lf 878304193461829676) (lf 113261375774854) (lf 113261375774854)) (node (lf 105015240155279) (lf 1035953272043389028) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869907) (lf 8707863078881247084556) (lf 6241869907) (lf 6241869907)) (lf 8523849851)) (node (node (lf 10805780629) (lf 1135023667417153620) (lf 10805780629) (lf 10805780629)) (node (lf 516135) (lf 1153057303689166860) (lf 516135) (lf 516135)) (node (lf 1876069) (lf 8781695092272004923406) (lf 1876069) (lf 1876069)) (lf 141304359002337)) (node (node (lf 4362346525) (lf 9298113862040845713436) (lf 4362346525) (lf 4362346525)) (node (lf 11658900732827557789724) (lf 1112485875990003748) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1117020816129196200) (lf 1062937480237973536) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3277117)) (node (node (lf 57727649128485) (lf 8412679162496524402732) (lf 57727649128485) (lf 57727649128485)) (node (lf 181426532859970) (lf 7305550241306580729868) (lf 181426532859970) (lf 181426532859970)) (node (lf 1056873) (lf 8707854091473201627184) (lf 1056873) (lf 1056873)) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 1135014318682636312) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 9297996781644673400884) (lf 15637815465) (lf 15637815465)) (node (lf 14966972559) (lf 720652910756888588) (lf 14966972559) (lf 14966972559)) (node (lf 1859795) (lf 1062970465587003460) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1135014320159031342) (lf 1220629) (lf 1220629)) (node (lf 35737416605737) (lf 1135033564967960678) (lf 35737416605737) (lf 35737416605737)) (node (lf 139103322218715) (lf 6493974567954688507918) (lf 139103322218715) (lf 139103322218715)) (lf 139105067180253)) (node (node (lf 2214830101) (lf 1144050657881211000) (lf 2214830101) (lf 2214830101)) (node (lf 3825639449) (lf 1044913185855266830) (lf 3825639449) (lf 3825639449)) (node (lf 1062977070778040484) (lf 7305703368091958116372) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178765)) (node (node (lf 11208532131) (lf 8486276985408123666472) (lf 11208532131) (lf 11208532131)) (node (lf 12819226783) (lf 1062947930162167856) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 8117360116132747804708) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244363))) (node (node (node (lf 1630343) (lf 1144021518205829148) (lf 1630343) (lf 1630343)) (node (lf 368653) (lf 1008911882130030650) (lf 368653) (lf 368653)) (node (lf 51132995510293) (lf 9445471633052583362572) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 8707908158857985982556) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136316053) (lf 954870335869190202) (lf 117110136316053) (lf 117110136316053)) (node (lf 105564995944616) (lf 1112470481216372748) (lf 105564995944616) (lf 105564995944616)) (node (lf 1576312102422495262) (lf 8781388847497343172622) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 115457138711701987074490430)) (node (node (lf 121506840682645) (lf 6346391615862070296604) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 990890334245060628) (lf 16711622809) (lf 16711622809)) (node (lf 131407143297191) (lf 8707854076080038838292) (lf 131407143297191) (lf 131407143297191)) (lf 3359007)) (node (node (lf 99517413499043) (lf 9371900844932887904296) (lf 99517413499043) (lf 99517413499043)) (node (lf 1153027620231119024) (lf 130849266237491) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8523735143) (lf 8560280132286187012132) (lf 8523735143) (lf 8523735143)) (lf 3318163))) (node (node (node (lf 1206988891270258692) (lf 878304193193394216) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1062946280693858444) (lf 1117015865776078912) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1108007568553951382) (lf 8117459182130410602508) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023655)) (node (node (lf 10671546515) (lf 116561655005251) (lf 10671546515) (lf 10671546515)) (node (lf 101716973625493) (lf 999897532962947084) (lf 101716973625493) (lf 101716973625493)) (node (lf 141302345474209) (lf 1152999578522910734) (lf 141302345474209) (lf 141302345474209)) (lf 2105473)) (node (node (lf 10671546511) (lf 9150395794262824747036) (lf 10671546511) (lf 10671546511)) (node (lf 8389091357) (lf 990890335050367008) (lf 8389091357) (lf 8389091357)) (node (lf 8121032745) (lf 792721499911225376) (lf 8121032745) (lf 8121032745)) (lf 3309867)) (node (node (lf 11342766243) (lf 9297996777246626889772) (lf 11342766243) (lf 11342766243)) (node (lf 1468220762288046086) (lf 1071984262045827123) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 909421) (lf 1044931877553078320) (lf 909421) (lf 909421)) (lf 3539313))) (node (node (node (lf 3288457229) (lf 963877534184423468) (lf 3288457229) (lf 3288457229)) (node (lf 131404458745999) (lf 9298122900026426048596) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832853203) (lf 8781695091172493295628) (lf 14832853203) (lf 14832853203)) (lf 16980599019)) (node (node (lf 828750302635278484) (lf 1117010368419266646) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515687) (lf 1112470481350590478) (lf 1515687) (lf 1515687)) (node (lf 59930430971973) (lf 9445804900524521013262) (lf 59930430971973) (lf 59930430971973)) (lf 141304358772929)) (node (node (lf 106113677910173) (lf 1117015863360159772) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592303) (lf 1044933530847346724) (lf 4362592303) (lf 4362592303)) (node (lf 8255283307) (lf 8707755003485306273824) (lf 8255283307) (lf 8255283307)) (lf 3408193)) (node (node (lf 10920940896786378440740) (lf 9150611975841031946284) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1925325) (lf 8707502790911056789516) (lf 1925325) (lf 1925325)) (node (lf 13577380159482921549872) (lf 8707863098672456384560) (lf 13577380159482921549872) (lf 13577380159482921549872)) (lf 3383707)))) (node (node (node (node (lf 1409392645) (lf 878296495806578716) (lf 1409392645) (lf 1409392645)) (node (lf 1342104577880981538) (lf 9298023803242437673012) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107619411) (lf 8560009903114404757516) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1062971565098647620) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 109964250480692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362477609) (lf 9298276031209849946212) (lf 4362477609) (lf 4362477609)) (node (lf 139103322218701) (lf 8191075022739054264334) (lf 139103322218701) (lf 139103322218701)) (lf 139104664527069)) (node (node (lf 6241394717) (lf 6862999526919656341528) (lf 6241394717) (lf 6241394717)) (node (lf 8120705081) (lf 1112518859862933518) (lf 8120705081) (lf 8120705081)) (node (lf 1892455) (lf 8707655917696434176020) (lf 1892455) (lf 1892455)) (lf 3293453)) (node (node (lf 1351717) (lf 8412499016312405999656) (lf 1351717) (lf 1351717)) (node (lf 4362477601) (lf 1112519961656279088) (lf 4362477601) (lf 4362477601)) (node (lf 139104127590573) (lf 8781442902787499622436) (lf 139104127590573) (lf 139104127590573)) (lf 3211609))) (node (node (node (lf 13355901063) (lf 878304192522305566) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 1008922877246472250) (lf 59926672416805) (lf 59926672416805)) (node (lf 120960574963860) (lf 8191147079233580695564) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980549845) (lf 9445795937305731367006) (lf 16980549845) (lf 16980549845))) (node (node (lf 954862087250813074) (lf 1116999922454822970) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 417827) (lf 1112477078286237708) (lf 417827) (lf 417827)) (node (lf 123710025162911) (lf 8117360104038119899150) (lf 123710025162911) (lf 123710025162911)) (lf 141304358887647)) (node (node (lf 1302559) (lf 7822176177757792567324) (lf 1302559) (lf 1302559)) (node (lf 1007675) (lf 1071938082557026324) (lf 1007675) (lf 1007675)) (node (lf 9076870068535266164902) (lf 8707908119275567382548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)) (node (node (lf 125905692598437) (lf 8486529186987256873000) (lf 125905692598437) (lf 125905692598437)) (node (lf 1153027619828400288) (lf 1112516664597741638) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407411994799) (lf 8560289139485441769508) (lf 131407411994799) (lf 131407411994799)) (lf 3408231))) (node (node (node (lf 112161730035853) (lf 963877533915988008) (lf 112161730035853) (lf 112161730035853)) (node (lf 1433647) (lf 9372062987713613070400) (lf 1433647) (lf 1433647)) (node (lf 8120885333) (lf 8781541968785162420236) (lf 8120885333) (lf 8120885333)) (lf 141303956283625)) (node (node (lf 14429642887) (lf 126457260564582) (lf 14429642887) (lf 14429642887)) (node (lf 1098979476296319140) (lf 1112516660705427468) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140752589668512) (lf 8191345238716696985614) (lf 140752589668512) (lf 140752589668512)) (lf 8658083961)) (node (node (lf 14966841503) (lf 7822284264148849655836) (lf 14966841503) (lf 14966841503)) (node (lf 8389140525) (lf 1112516662047604768) (lf 8389140525) (lf 8389140525)) (node (lf 136904835915977) (lf 8560081971703559094304) (lf 136904835915977) (lf 136904835915977)) (lf 3522863)) (node (node (lf 11745419427) (lf 963880282963492908) (lf 11745419427) (lf 11745419427)) (node (lf 127008023044231) (lf 1153051258992459884) (lf 127008023044231) (lf 127008023044231)) (node (lf 1056879) (lf 8117459201921619902512) (lf 1056879) (lf 1056879)) (lf 3539315))) (node (node (node (lf 270349) (lf 1116999921515298860) (lf 270349) (lf 270349)) (node (lf 1071961176731410574) (lf 9298185950421209350228) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16846151899) (lf 9445804899425009385484) (lf 16846151899) (lf 16846151899)) (lf 17114816731)) (node (node (lf 12550643859) (lf 126458871177318) (lf 12550643859) (lf 12550643859)) (node (lf 1466535) (lf 738668407637180430) (lf 1466535) (lf 1466535)) (node (lf 64328745918501) (lf 7305631310497920057364) (lf 64328745918501) (lf 64328745918501)) (lf 141303956119745)) (node (node (lf 123708011454623) (lf 9150611967044938924060) (lf 123708011454623) (lf 123708011454623)) (node (lf 4228341791) (lf 1071955128611618852) (lf 4228341791) (lf 4228341791)) (node (lf 1007723) (lf 8781641058972081029152) (lf 1007723) (lf 1007723)) (lf 3178821)) (node (node (lf 11342766245) (lf 1008908582789791790) (lf 11342766245) (lf 11342766245)) (node (lf 1794243) (lf 6051198665889813790732) (lf 1794243) (lf 1794243)) (node (lf 2023669) (lf 8781695110963702595632) (lf 2023669) (lf 2023669)) (lf 878287699444989976))))))
set_option maxRecDepth 524288 in
private def p34650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d4109804892e71abc4b94fe181de3ebc7ecc21304063cf47ec81889fbf112c1f783d70f2a1fc43c64fdd87e20fec2534fdb84d60c3a7eccf3d074e0aa4187803900d53f460778fd09faf0eb47e9c0331fa53f561d3827105693f4e01a830e9fa302f47e7c01100913f3676a81f29f97085c0284fc98d22123a7e3c03b04ea01ba7e2c55b0b8d3f0e31e86a89f830c9c05d4fbf82ae0c3a7dec4770c393eee10c830e9ee31c147b887069f7315c42b784e50a813ede32f87089f6712040ae8fb28e331fc438c4fb5878e10123d5c7ab0f9e1e127d9cf9902153ec60a38f549f0b19fc368474f9f0a1d3a7d7c03100913eb636082770b993a8e3298ea29f5704441a1c2c50685116632c84588f831fa43e04fa98676088a7d3c4230c393e9619780489f47083c07980488fb71f6c2fe4fa1825e023c0604f9f8026071a7cec01303893e6e0888f99802201b27cbc15d00d93e5633d810e9f2705747a94f9181a23cfa7c7c30507693e36324861c9f17076413d4f898e0a1c0419883b48e671f843994f8792420d444944f858fde1dfa7c1c4090266016a798c4751e613e06018804c9eff04b42554f7d828e3d4a7bdcf47061e19843844f7983920b5c1874f4989aa3d227bbc6cb09953dd607a820f00a13dce35f85cc9ee318d43544f6f8cf60d0a7b6c3c90c393d860958f609ed700c40374f6981c605ca7b3c32f07693d9619683b69ec703cc1874f6180b60fd40854f5f81de012a3b7c7cf0edd1c863b987209ebb1ae42e6473b8f9e1cea7adce8f091d3d6623a84ca9eaf11d435f84d109953d560478eca9ea700c40364f51811e3d3e240810a9e9b102409c805a9e970bfc30c853a9e931afc2654f4787560ec41874f4587e63d0e16482c700393d0610c80f3009d3cfe026804b066603da79ec14d02a20c3a3e5c1d31c8d13363db87ca899313341fd84c89e77036422b4eef8caa0e5477746d18caa1b4279cc67b0d450b7e16282e105be06dc047801c9e6f19bc32686db0b761aca79ac2c301660ca41704f3389f63a22798c4d309551e6e3cd83ee8ccf194c33344458ca61112797c38f076d19ae329866a9e0b0cb402447f59e0a1fd273fc6531cfd3cb619b8e7e9e571fdc3fa4f2980fe2faa793c18507751c9639287818fe21e02792c079188d11162b584449e471c843b987889e430e5c13c4f1f990a01e46004f1d80f2326278dc1dd0a793c561c58f149e33141c30e4f17813634a2775c653066a3baa78ac1d9055209e2789c6530ace1992788c6531dd53c3e30986a49e1b0e642e54f0b816e129a784c6550cea1b32783c2c3064a19041704f058fee1f8a781cef903f11d2e3ea874a9e031de43f3c7e90fcd3bfe31e86a49dfb018c3ae42e585860b9277dc6750d453be63a587d50fd53bde161832505c13bd632086a48ef7190477047138e261dea779c6530c6e3bc417b86648fb3194c31d832b0cc91c5638a87d90bf93bc6272853c8eef1ddc3b1c7f30ec53bbe34086d08ecf1c543b382f09ddb1de43a4c7e90e911ef63fb87bc9dd718d433247d38faa1f4a774c615061d3b9e33a861c9dcb19541cc86d10da61854771c26d061d3b8633a86a49dbf03841874edd858a1954340861c9db70b0c16f42e385860b8a76cc233046a310a76bcd9d0476309a76ac7bd0fee1d1213fc6750d9d09f613e830304fd3b4e09b81909da3065c0f44ecf8016001c000843505a20f340528ecd8f0a1cd63e787349d9711ec0854ec982920514763c10f0d570b141a18609061d0b7616182dc8d4f1aac30086a69d8b196406a842308ad3b0e329863712693b0631f86a89d43194c750451d8cae0784275853a8a2f145c301851c877f10c421a8c8a87770efc17a83ba9cdb002c000846d024e0fbc02b8e6d0f253afe52d86eb15353af6047810a9d771bdc1c786d09d7304d402d4eb7875e0ea41874eb584a2102c02e47c78f8e1e0e3f087829d670c0c1db413b881204ec02d4eb1866219aa3cfc7810fe21e7a3aec26905e21d743f4876a87c70f141f14eaf8ca6111619a866a887f10fc30284449d5b1804309843c9d57092c02e4ea98592035c72e4ea783ba14fa49ac3350cd124c649889349d4b02dc2204ea3866e19aa750c3370cd126ee4dd89b99372117c4d949319262117c4974e9f83ca139429d4e9d8c6e198a74dc06d00de013402580dd072e0ccc72e4e998fde1d3a74bc3c10e2e1dfc1e6842f00ae044c2564e95864a0ee2749c48f1d231c74747c7cf0f551d5e1e0850100520f3a387c70f0ead3a362c084049d1703bc05d4e8980520f041e781ad1d0f1e1c3a0c7b70e8111f623e861c9d0b0e5c18747518fe21d42733ce670ea13a0e24084049d0315ec13182209cff18d43334e7d805207bc27d81aa9cf7085c0264e798666086a73bc32f07791e2e3f7878a9ceb004c0264e7387160a0a738c20b009939be3a78e6d8fde1c5a735c2110099398e1cd86751cc51c8e3f787229cd303b41874e678fe21c92732c71b0e7f1f8439f4e638caa130c37786d09cc302ac00e4e5f882a173a72ec65703ba0c3a72dc41900e539660da801c9caf0cbc0c080f69cab19542e18e5383ca15024e1c5450aa6270a728c1dd0a75393e2a284e30a092a462a8854b1521393606a84569c970854102830e9c9300fc1f34e4789c61492492c1b100390c76189831d1249) (ReplayFast.packedGroup 6 0x43cc1e647df882600dc3ef50f5886e4134879c7ab207543c618c865c9cfb413c7438e7ca1df1d3c1e740a1804e0282876c681072a1b3a875c393021d4136013904c9f27105c7c950e9849e0172873c54d07b14396133901ca1c73a3c1f747298e521eba7c8cf9100954386218848ca1bf1e0c1e650d780623f6c3f790d6a1bb3a6474b50db81e63b6a86cc30f21af03cc7d750d581ba116a3cfc3cd0f3e119a7ddc2071f75432601890c921991f7e1f087df07c5434e047801d032e0c3c0ad826f00d53f6e0368fdb00dd3b3619482e0814310d40508ecd079943468498056a19f09d413b830ea19b00c47e350cb82c2058c18750c980da01bc07980eb1fb70e5c7ed50c7806239c2214c42908b1431609890c3811e043a860c405021e1a0c1a150bf8376007285ec57b044142ee20c806c9f7f056c7df50b9811e3af425690b7821e056c3d84fcd83a63f343e550b5872a1a041a150b381e63f4a858c013039142be3b3874503f142961e290a4814310d40504e9b82623a6a856c041061d028607280a0a157021c08850a9880e1a7c21d84aca14f16047415075a0ea18723f9c4110fe5017e205825100bd42962c08fe4a14708cc02b50a18d3a39fa83bc63b20ed29ae225852114d5427e0099088a13b02ec32380bca137054c20b8f52a13310647a58f3d1ea5425e3f483eaa12b135c2554fad88323eb2849cf23079d42462c2908f8b061872846c0bb017a191c76d508b89aa25a2844c1c5038e144c17050878d3a16aa842c78f0f51420e22583d69fff15ec0ca8ffea10319042d6507f9f7a18742c28404a0df10642c0850f20dd41f627783cea0f71dac3d950798af61daa83bc32b0ccd41d6048842ca0e7005c0e35071888e0f5a837c50920c941b60a38072a0d7120c30e50699eae09cc7a58151029a3cf472583ad0569419e3df87a10a09419620385a520c71a7c7dac6971f7a3ed430e5061828e400a82fc3910f6141762c0824d0b51416e20c8f52a0b3104c0375057806205d40a8814d20ab1fbc02450538d321872828c4070d3a1692827c4fb079d413621b83cc9eef09347bb504b8e121c1c33a86d4a0930e5434086d49e33143478c504789ca14ea822c6ed0d49410e1f883fd0b5141060368039061d40fe2118456a07b16042d44f7784160ac47ea82b704da3ddc734c0f51cd140ee236848ca07340dc1e6503589f640d281bc78b0efd40d61e785210efe1e2c1ec50338a1e16a2818c4b70f6a1e42817c63f0d4940b61258058a057084402450298d7e1312813c30f204b035c06d801ca047052408783430f62184c810c601203f1104256501d80ce399c110501b8022012a80cc19504413a0e20a8e82a02f00dc00e50158f160f5a809c3f100b5003e3cd8759001e0884015825f00d54046236900da01a0882807cfd3009140363ac879aa017100c2e3500984b60ada284c1990a11401e1d98188a00b0ecc0c7500382523af2800c21705693ffe13382209ffb10c41e64ffb832e00727fcc3b305693fde091801f00ad3fd60948e9a9fe714dc76847d589021f527f8c43707a13fbe35f87049fdb03b43f74feb8a420f627ebc20b056d3f1e10580489f670e9c7eb4fb181de01227d6c27300dd1c9639280669eef3f5c0244f6f88220f82284c5091ebb14a42764f5784e63d2620c80709d4b104c01e80729d37023c05e4e478a5e07a23fbc227056d1fce29683e28fe3002403347ef8406084c18747e9882600f403647e1841a0ada3efc0311d351f7620c8fac8fb716247ae47d5882a3d223e7c4151eed1f2e32787ca8f7708a476c47b98c8e3a9235ac64f1c8d149e32785268a4b193c29243cd87820f321e8c3c107a10f2e1e083ca879f0f041e7465d8c961972326c64d0d691ade32686b68d63193435846b38c9a1aca1eac3c307a90f661e183d885ab0aec16a43d787860f5a3dbc1291f611ec61628f6e8f27105c7d9477d882a3d5a045c77d01151d7e3be875e8e9b1df43a647738fd21e4a398c7e90e61003e3b9800e8eb31dcc3ac47438ee61d0a394c7730e511dae3f8876a8f4b1f543dd47a38fe61f6a239c7f308e51c463f987108f431fcc3dc475b8fee1d6a39bc7f70e6d1dc63db87708f331f3c3d1470d8fc21c323cbc7e10f411e3e3f0878e8ed31fbc3b4470b8fde1c2a3cac7ef0f6117f63ef85fc8f271f742fe44738f4a11ca1f7c79907dd1db63cb83ee8ed71e541f747698f260fba178c76d05e11cc63b582f08e5f1da4178408b8e62022a388c72f0115003e388800e8e1b1c34007470b8e16003a796c6531e593cde1c28f369e37195c78d4f3b88523cea13fc65504fd3c4e19a8f129de715647794ef18cae3bc275dc6551d753a763298e9c9d63194c75849358ca624d274fc6571d3d3a9e32b8ea687cf0f141f34e49878a3922366c6550d990c7618f831c8dab195436a46cf8caa1b3a216c3c7085919a632986688ccb194c33246638ca6198a369c6550da50b8616182e08a7b195c29e4e538cae394a2a0c6570a8114e632b85389ca3195c728453b8cae14ea29fc6570a7d0f961e283e487c30f141f044ed879213b20cec2c70339393632c8e4c88ab196422a445d8cb2117222bc65908ad116e32c845a9e9710647e3460f8c1e3d2a761c5671d851ed63e787b49fd30c3c0788fe785ae02ea7f2c41108093ef623c8fbc9fc7)) (q (ReplayFast.packedGroup 6 0x42a8e9c32705b947460ff81970389473e04680eb017d4736289850b0c39472e0bc87e8a2870fd48a151c986320b52293c4e30a4d471e3fd864ca38b143c20582512079470e08f846d1f91470601183cc9b7f111c6df51bf879a1eac24551bd871609ea8ddc50f0b4d46e60a387e882a7054c3f451278f521e0c1e550ad88ea1344893403f807e42b28dbc017017d3f961e28fe4a36b0cbc1dc51b381aa11628d8c7a10fc946be0d181a506e146b6087810b07260d0a8d5c0bf2353005c0e451a7a1620122887d10f0091469624d863f0d41468e261839b0da546868d08cab196613dc65a51a1a34213ec2808ceca343334c27c8cd0a243116489084569f6f115c4984e79849a45324edc9e30aa2279a4ebcb2d05a22db24e9ce791875274634d8fb69397272c4ed89d1068a275a4e5d1a113a60d444e551a186960d744e4519f81a6033c00e5197810201f45575195a32a465a8cec4351a7d466e1688c86a3333c8c02b5197960a01e45625195810201f45554e8780fa2fb20d7ce87035d464e3a091918e3e015a8c7c5071f79463606c801ca3172fcc03e8c3ea31301f45f25187a30e310c03e8bf6a30f020403c8cc4a30b035c00e4a6d9862140463a4a6980fa3102496ca69125a118c5364067805a019a51ec365069e28f28c0c027079945d620190f187ea169284bc62721e12a263f387d094e7195c32a85c6926324c45398a8908c229f2539c46508c629ca772c55b1de126c606180bd058644624d7c9af0aa6155c53849af936215444d74e79889630fa6dfc13f098d36de236876a895f00b41ec44a989520fd42574da781b6034402543ef809601340ec8e7882c305846a7918102c2353c03d8cb322ea425c8748dc51dca36dc2bc86911f2636fc6d3846d1eb60fba8bece8f0925459e2258466a12f05848be8d4e9fb3043c8a2810a9dcb05846a7807f1f0630c26e4c7950efd343e0aa814f0fdd2de60968eca92e7112c1ebc02d07ad1236240814b098d05866d3848d186202046cd80791966459c6e3857b213636fc4b98db708da0584687917507de2dde747916a92e7123461880811b3601e46598b7916ee04b44b98fd900a236be0a3909692e704b42468c3100f232cc84d8dbf0102366c8b38dc7006245d45bc8b7701da03d47ed84131b5e116c225897102fa135c0358dc91dca25ca6d3c3c11b4d12463488490891b12346e29183881639b28b5c433207512362468cb320f339b41f88f7c9cdb04ac02d448d9e9a36dc095917500b61a448b541619cda04ec6db81611a9e04d483c91770d2237120b0c16100f632ca0b0c48d1b7e2de45bb8031082e43ec036816121ae46060418d9aa0f339b475c813522ea45ac659808f028e3d82246ce6d027636dc236812f1cda04ec6db917522ee369c6e283c1086212343d48783079616442c691369cdb39b461850718e2e015a736d18116f22ddc040807900fe366c6598d4f22ce03bc84d8031026e371c82b8faf1b7e01ac6db87e90426080c236826f1b5e0c3c1e19079011a15ec11b878d01c239b4838518196f22ddc040807900fe366c6598fe11a9d03c607883ad032145ee1e691798f5612328bad17b1a9e45e40899181186245dc6e291750bda366a8bac11301de2de45bb917f031245d40a4814520a946068bd8d4f22f2044c5bc8b77010201e46cd8fe1196545fe07783a7075a42347e9808d20a945ee8bd917d80fe30c28bdd1790276047c6db51799a1e45e408b8d4ea2f3343c8bc81251b6d45e68bc8f4d186145e60908d0ea2ef102c02d5023a046042a8bac037006232cc0478b7916ee04bc03d8d4f01de02ec7b081491fa60c9c8b9c3eb00a145c62bc8224a027404c7b5516f828e01aa8b6c31b1dd945ae204840b1b8a45b42bc807b1a9e45ac2f58dc8a2d736dc6d383b322d60644077843f086225a28b5c3c109aa36fc218846d226d123e8b5848ea2db01f46cd516ba2161e9a874c40b21d145a620c8f6aa2cf01e4659916580623eb28b1c6010ccd16be2b589348b4f169c1fb85aea2c319d475dc4bd1d75457e240810c83bf00747a181df061d3bb60fc8e859dda0e9233cc6150c12079474246778cee19e4202515d870a1aca2a3c5470d69456e13b815100e1456613182228fe70fa401b87f2a2af1c1c3828635126945560c283b8a0b300f482c51538cde1aca8a8c5ff0c1a11028a7c6411e6945362c085aaa29719d4368514988da123a8a3c475082a101272fc6bf1cbd45062978eb68ecb1d2c3b250eba1d63af2282c1f3228214128a2c3930f61450e20185a8a2831e843a3513f89a240a289ec481227704bc75e513988f6043a814c415205144de1f78e8f091544d6094814b1d7944ce329856ca11f16bc2d48677211d44c6106912f849a0ada896c69d09ae44ae25584030b4944a609f877c8f9b0ecc15b47438e861f32388c7110e5d449e34e84a4a24b1ec408841ab832a06aa891c4d10955448620783e2a23f12040b2511d8b02173288dc42f08cd3d460ae8f50a20b19148825119811a0c3a83dd07b096d445e21890f29cfb00a473e51159d0e06aa889cfdb22230584036510f802202fa886c0290a020f42885c5790ed144267568342a20f04bc02d510583863b6a881c5790ed544062c090ff8d7e171a87ecf53072e3daa87dc41702c63d4a87cc579044143de10881c8a1e7) (ReplayFast.packedGroup 6 0x2d1c8b28b67252e15ec3878e990eb21e6c38f846b00ae044c0908b271736023c0ad92ab021d2cae09087b71655003e0408b5517122d541b582270046003c59a8bc9824e015a59ac14705820af415f802307821c7c38b870f0e1600ac035825f043d003e0a38f5705820afc01183c117924a5c2bd8753001e1e0c23583cd20c210d459a4b5586d6089c16082bf00460f045a38b55024e015c38f87170e1e1c2c0158fad252e2d9a5aac07f16a92e3e17382ed0ede07e49374937882e3e5a1b5c36b00f224dc0408b02926f020449b494f80ae487c1b4494d825a051c7cc8eca926f0dac93b8bdb21362e3c096847b028e3b2c8c991d5021a1fa47a980950242106422e9049046e24dc4a684b3129d2f6e0408bdaa523083c0244bdba4ee0dac5c4cbdb17114a2e3ca84b497b7051c5ed8f5307f6464a93bc08106d62d1e03f8b46a0d7121483551fd80623d7a8c9d061165544ce5cd813123f9410600d81c49d7f13640c64be1811e04425ebc3890f612ede3228eda96b71804308851896473cf482046af8d5e3afa58bc65901ba0c3a553c3f107fa40ca4e4c65722651dbe0118245232649da1b5c9c900f20b0415f8023078201fc57c836b164215ec3b78b17154e2bfc94582370ea61c3c386871f0056015c7e3812101de2bc23b7c217056e0ecc2ef8b2286d701e44e4807f15f22a9415c8f7715fe08cc1b58aa7162d0dae15e82bf0576085c15882b704be0e7410f8e890eaa13bc3b785a70d0e0daa4e4d16513922d6c1f883fd0b5216ac2778bb70d3a008c948916517ae17bc5f04bb78b5213bc0118bb725230f3c3c3870f25212ede0118bc9046e049c5db8056a55b46d415b5185806246143f751918e1e46425adc03100da27248b2814700fe2d9c2ee8b5aa5571ec474b52a98c7a146290ec41307d52a9e15f82bb2439272610b82b104d609bc15b803100fe2724553806c93930af415d83f107fa16ac81987b1247a08dc4e44aa785724a9c06885cf02f62a9c75b52a7842e3eba952c65312614a8e21a9180a54303ac7d74b6780fe2d9a94fc0d11fb54a7606880f688a30364228511580524452801c129200544b6203912ca06b00a481a5283849a4a0a91fc6e5247d45561929154a53700a48275033849a40ca045c2c101153fc60138ff08b9f0e342e746b58a8a1ad28e4c6272391456e20c915a8fab052c3ea47cb8a921f2a2c3c6f91e5914262c385089e77196479d4f138c6e3c4a590cae516414a661fe85aaa52f0af415f92958af60892949c3c508094a462bd928aa51f11ec7f251d78af6475a944c03725114a0e20382170a1e073482e81c7032e06642d3869d251a004c941528d87d2150483b856ca5074a0c027528b857a0afc11b8224a5130fa4026528781a205927bfc47b1efd4a160be8b78a5073cb42b8528187160a0293fc6050ccd49f6241843ca4f711b425b4bdb8046048c5ed51e3885e3c32228c0d508a2478a93cc431238149de01182bf057613ec12281aca4eb191428a4ff59ebe03bc0948fed1f664762786c0ef1fe92df678685c695cb2df4572527382920e9c0c644e589ca15747285271811e043c75e839301de475482a40a581c602925dbc71b0f0616a42778bb71eab008c1e74b7d96fa49c49398b3f1eaa0162939c027176d49c65be805d00b22edc2048113179204bc59f8bdb97b61cd43c2904c9eab04d403d8b6697b70b0415d8437014d2e6e0988f5496fb01f45cd8b7d15cb01e45724b7d844e0af415f82bb21d2092c5ed8b7d22e249c43a9873f035a00a45db52718a022eda937c2bf057600840d4526d823243d27f6d26d00963fb4026526d806a00cc73487ef00a12c965778079164949ae22584b6a4d303bc7e35267872e09ea932c3370ccd498e0a88fbaa4c3103c202525f886240ea92ec0ad0039496e24b8404a4b310147b6c3c71ed93d460978f50a4af0f0c2368768a26b120489a52558d5a171a88ad115079d494e08692518222023c09e524f884611522e7c17b236917262e783fd0b9149360478108a4970f140208ffa8b8317042e28404a493191c05b8ecc8d6b07542dc86b4a48f188c2aa924586461972921c397050549062d886b2a47f18842ab865ca47b0c9491dc6411db548e637d83311cfd48de5fb807b184148d605980f6a467082c0e3523189421a9a917c5bb0dc619cc8ae522d87321b4a326c66f0c9948ae1c885cca45341dc75781c8a44f18d47704d0f9a1e0122732ce650359488e31d9222a38f1cc48e34e8586363a140f9522586560b82911c32b0cd14886195863b1db5487e3b7871ca43b08cc799521b8c8e02e477b52199e561d1290bc1830949485611b8056a427065474452118c820b823b6c7830ed9483e1e283c7236548361cb804b009a369c7c880f303b20c3a905c04d1b4e3eea904c30904f5481e199830ea40b11147518048a407051c82d4e81832a3a02900c03d003947fe0ca82248ba310042e851fd82b6023c86051598af645628fdc6950c3947e619482dca3ef020c6b751f580f635ba8f9cf931c3d47c60168feaa3df00c4809817500d547b61368e68a3d7100400e51e984e641628f3ce690091479611b8c50a007023c80184831d96478e84e843d0179478601b83e2a3bf139429c51dd825601628edc0310426080c79e806aa3b305240c451d78e1e08928eac093028a))) (q (q (ReplayFast.packedGroup 6 0x26ea055c0e3033e02ac02389bb02764b746fc8de71be2112c23352dda0b63d2c96e49bb81c626ec972cdf91bce3484971c44b25c126ee82d80d108b603dc7c1831106520cdc26d843f137607ec3a687ed25c610d42188d18a5c729f484b8a28a1ff186c30386191e862db45c5843d0a36140421888e89f231afc2688706973b064c87c40ab9f020ccc0188b9d07e20fe402d805d124a02ac06780f6973b3e040ff80311ea64b747c84933810600c4024804b03d60fac81585630bd6175c5ce8933150a0fc420c805d1bf2367c6f38227151b1d5c28091150efe002480a4a8582ae3d4a499c031009601241f5856b0ad240ac22d90fb07e2106402d8df91b3e379c2258501151a24cc542846509b6127453a50fb806243f47dd8f4525ad2e76018841721f63d0c5d08b9d080243fa96fc093003943ee20b90fb21ba3eea96ccef90cb94b1616182c70391366e28084f71b351e760de91d282db0a5c11f8031258a05b46bb8f931b06112c3ce80e32056354401492d91afa11b421883cd0efe1e2c3ca83d5096e12d409f85b720b636323cec44b25c2341409d8d7d08cf10c43cf846700021e7480ac78b210505b611f8297258a3e4c0418de51bee40541088d9d0052112c96f816d01ca347c09d91171bdd4b7e97092df0f3d4056018804901c6112c9708d1f027637bc21884670f3e1e740009014a5c3009c21a879ea5bf347c218813b1bdd4b760188fa325b704bc7a2805aa5b3102496bc25500b94b1696b92c51ac14b5e96b80831bfa177470152d78832020c5cb83eb24dd4b561f9805ca5770b0c16386070c3214540e44297852e4aea966c0eb011a02f2963c20f03fe0c3a14bc5ed052e309c95c87570f0e1c3c870d169133b097c8e14297852e438411f85ed006240ac07192b9158a00c420c827500da3e8c6008027086a1e7c0ae89d2852f17b4018806f08324ae2144c2970512267290fc0d1061d43862f6928e8bd303ac04680e0847f00c41e284130bd208fc7a98f6b1e861f7c12f83e9259a4b1c6ce8dfd1ac200a427d921f079e347c3c3878502761d0438787991d1e37bc2188231203206ac1f6855721c205b423452c788263dac01883c51e861f7c1f492c7259b17b42f392c984be366c961c7570f0e1c3c8e1c579046a406211fd2bb047e179c62087f3238508fe2f4808318261d5c0148501047e1e1a2f4c413078a00c48c985e924de3d4c7b583e925924b346fe8d61243e4b0c68f521f8826009c21a80e50f3e111c0ae85dd07ce37dc70185bf24da487c6f752cda592104c7a992c325994b4e2f385d71bfd4b462f385eb1c014b0e1e2919325854b3620983c5232649bc1f48f93259a4b3e2f38d5ea59b179c68e8df524da3e0c6f652cb8bc617cc72052c98bda104c1e2919324de0fa4963c083258b17cc6c352c3811e492c7d145e98bd2310c95c85e918861fcc947c5e7188117a62f4928ea5830e4413d4fa380623e8c7df45e98bd24afe1f492bd878a464c3ef507f802e0712752c2771d4917a62f48083183d0a3e209907e847f08fc2bc828e9f37105c0ae8f9a851f1c3c3a081ab051e406295dcc210106310a8e1d1c32573175c62251c38106176461147438e86165a871d0e32385058e13b81631cb54ade92b87a723854ad60498110a56711ec25652b18a5e3b42957c11925314aae047812f01794a6621b903aa52f11ec086507b88da41ea5f0c48117c1499e3f4926720b14a3e0418c20a4ef020c609526f806248367a9920d1ed5487e204928ea26711ec89950c588f643128c9c0311e854616137807122f30e341595113839a3c1c15b511184120b5c0e64e919d22015a86ec039222142f61fa84030b5542de01d8fdaa0ff195c32c803d07cd41860a3810c9c970934287820d139207341618e4aa043049c0908d009f3345e48264ecb884610f23dbc1470f6e11ec0968ecb021a004404a8f5706861ec48104f97824210d4791c0571e460f327abc26f02a201aa776cb2700a1054e82c826f04d6054c209803d164e0fa41f183e100a2195c726861b1cd1392e8218e4b04d609bc5918e7b875a085415b4e4b80de01c4158803902a2392a59bc431086a2cda5edc0ef1f5d2e3e6a985df1aa92e268268f231fed2d9e6c48d5316ab13ec5a3c19522292cfe6bd81231a052cd6593905904de09ac3f48413078a00c49508faf1e8603cc86b8b171657195c1f34b278426085c82c826f04d61fa420983c522ca00c47a18b1707ce195c28e9184960700c457fc3eb00992be66a58d7f15e3065485e4aa5880e41fa3cdc3f125311dbe04790b71d791d6e236857b0ed10dae20b803122250bb60188e7a85d70b24162810e85cf035c06880ba857301b40ab8fda801f020403c800f06d62c0c1268aff044e0bb417582bd057e008c03f8af905ce2c3c20382b900ae1c7c3a0870f171e087c94b87598e8a1d6c13442b9954a0b0415c82bf00460f04089812115e211ec5cd808f24e20524087802b0f621c2c74b42e785ce0bb417582bd0576008c09380570ede1c7c3a0877124de0dbc1b4868d1dd9003e040800f080e0dac11382c1057a0afc01183c10eb21e6c02b871f0e2e1c3c385821f0056097c8b7479b844e044c0908b2b08f6051c3cd8b79021a004482f806a8f37008c23d81470f6e3d5c59f90dd252d1d6603f800f080e0dac11380230782) (ReplayFast.packedGroup 6 0x179c8d58cb2963301e41d9820b056a097c7eb822700462c641e787870f121c3c39080570af2088c1ab87c696331fdc27b8b190bae33ba58cc3b316362c6410582b51faa09b47f68e691f8e4c6e01b83ea9fe709b47f94bc980462f241e74ee39faa3b8a973c3b325cd401e734813f200d4b9e9979000a59f112c93d47f78fee0ecc10b858b00a640228d5c579203206ac12f81eb1ff1456e8358110a0730fc42634b9d827e4012588c7b1216a1c123fbc079041a0ecc3fb8b112072135c1d989d1041a008c8008ed304be456c17a839705c2063408980570e3e1c6c3878783079e13bc5ce81c8a2b70ecc26b8ed320022744106828306160bfc17b81971fda0b840e484ef0aca1c2434390b98af21f1a81ccb1109ae08341d98023056a3f541368f971da62bcc57b8e69025a0642769c0ef1da53c8e27787c69b3739a48074b11841a0ecc3fb8b1117332e6458ac02316292f263c4872117912e662eb8ce49623008c5888b15824e015c38d87831ff92c461d9820d056a09b415b8fd500462c4458a87f31cd23364024900f0056198419c87d50386337c5b7903921052dbe2178b11077e3f5407791ab05ae403a546c2710d8217224f7d083196126ee01e83e0923b008c25284ab085e044c79147df886234023c9c13108f642e212bc131256502ae05580532676095c3ef8d9d0f76095c99d80ab0f26347c951807f1ac21e1c38787df1b3a2e246f78031028e2534035841904be2bc4701479384ae4cec3ef8d9d0156014c3dd879304ae4cec3ef8d9d172e2e6448e841922b63d2c59182f917b607ac5aa9346923b1e4c12b933b1c0600c47af891d07d217746fe491d84ae4cec3c98bdb01de00c47af8b9717324c6c1f547df8f264cec12b909b26224d846fb80e301da347c9709315089637923c9d33b04ae4cf40554257a67602ac12b879304764d4c90187de8f2702ac11d879324064cec05582570fbf008c48e87890e42015c09087de923b4a8c3efc5d71a411e4e055933b04ae08ec3c9807f16921f7a3c9c02300fe33ec6ac8031254626ec3c480e30e42015c089879325cd095e055823b01564cec96793530046014c018909b1ebe03bc5ed8a8d078a0a3c3f4905907d23d0c0ec85171b363cf41e78327066a1e243908057022602ec79d8257123a27bc4fb4a8d81564cec967935317b607ac07780311ebe426c02983eb0ad208642b58a8d08322dbc7a9850104ae053448e89f708b627be23189ee951b426c2eb8d9f1bf22a346f3536380fe35129a9c03100fe35143ab87870e1e175c9a98d62a59f4d84055807f26762d249b187df8fbe0fa4967536380624cec5a48b4b137603cc07585d71ac61064867806ea6c303bc988535f8f121c8408d8056a6bb008c7cb509380ae13bc84952c98bd21154302842325914d6e0908056a62b00c4987909b078a0a3c8c99314a6b33e8c0365357867643129aac031261e42629a9c419133a01ba94bc12d252d124621b846d09214d46096847b20c14d3e0188e6aa69b0f240cc801ca6970b0c05f534983ca14fa9a3cb971f7637f29a2c63d0a354d0e192830e96df2dbc5b69098a68313ec88a533f832e06642a0533d80fe358299dc08101554ce601e841307c641640f29266a66f024421e533589a611d43e75333806201aa998c5c30ad9264e16b80c2815702ac83c8992a65b11b4218932ca65f097c961532d878215e43b491370efe16441e5532b832a13ec1189114a65339a4993cfbb00914c9610c83eaa64737b46ef85211be14c860de80c2968f13ec1148b4682a3104c1f187e90a6205440a68c439f7639a402849939326310c05585d72406311298fcf0703914c76378827e932717b44c9531b8432081c79e9002a6334924170864109514c5e30986d4a62b0f1420990590fd2054479e81df03ca4c4e79d83e6a62300c498789bb00920f14209828f0fd207fc8c9815116454c3e07a9290a61b0e2c1db499381562b8c570930d0bea178c2f9829b05460a8463e8c7b18ea426410c83b104ae264a986c0ab15c22b8c01885e30be631ec63a915b1e9639a481547c7879e1f1c2cb530b8d22122a984c08d00394c1e21783cc801300248b85305871e1b4a981c12f00b14c0612f85c8a5ff112c0b652fd888e05b297dd04d086e04648bed17d0f094be629b83e6897304fc25c52f7867a087a97ac19909d94bce330856c867f087c110833f0afa1e8a891c47522454bc63c3870f20314bbe3ed861ca18704bc861506789c6419c29252eb8f461efc3e540ab81564bac9778b9925e2175c5cf52f188322e6432a86530c1217fc18382fb076a17ac5398ba307ee1c1c381805b09421aa2977c5ed01062d92976c6a90e054bae05592e9957e020c56350e1889623227f3c3c507d50a5e0798fe6847f065c0e4416d81ca4b82055c23f052e05b405585ed25ca00c48708d451376038c6ac8b4920b63d2c7d18cfb1f264b9e9718d5ca1c31d5c3c3870f21c24b962eb8d62a5bb0fcc96b52c99db6473a904c305241143fe09780f69377012c81583ea92670e341da44678a0213dc6a740ab8062020c49980e30bce17ac2eb8f930156119c09d80f321fe26ec6cf8df91bce37c487dc029089610c43cf49bba0b63d2c7df44679f26175c49980e301064b9404189330bce17ac2eb8f93015610648b4905b04be4b2406890fb2586)) (q (ReplayFast.packedGroup 6 0x32924f7c113080e01fc57e8afb1f7a12b48628b9b1d361a742cf839325591f4618582828b8b101c9418217251203bc7cb8137009210bc21d84390022005401583cd01761e1c3bf82c30e1e1e2c3e8850726a642342c082fb075a39ec8a38aa51f7a1874800859f0b8a1a1412f833b043e06544f78cac8fa304dc07782170092004405d82c31f2e10e421d8407250627249ce90911f9e126c2d247738ee61f442fb53a780463a460938e910d1a45229b4c407218a2e6c1c984c0a2ff05641874e978216043c0a484c186861ec42c285a4892b01e424a449981de4da48bf4495846e002467680090982085c58f8b1d004601fc651926926da00ac7d98cdd162a338c7cb8ed309a6125424c849b1d2d130601193a7079a1dfc3c4878b0e42015c0898009042e4a2466e8b1f163a014c03f8ca301de45fc02481910056420c67484d309aa10342604e979d2e405467453a7885e085c004807f19463f4421893a6a7531a3424953a7826e338a9d2c08f274704a405d53a187d20f8298dc0ef00a24c6c024539f81d6403a9cec0491f660ada9cdc6930c394e5e12f82b0a727183421e400980fe179c9c99165001216fc2eb8d88a72701fc9c950b3809a42cc0285393801216fc9c95395a68e015a9c8c33701ed4dfe9c782b1056e0e2c75b91b480134dfc03f823b26ba16fc00491650bae341a9bfc07f26fd4e2603c8ca4a6ff092400485bf00f24d746404d79a0ee199c31b81c89a9b0e3c2e64b69886211a238cc2172511002603f823b1a9a16fc011800922ca433407180f30e32175c5b58b6921920dac58a83f11b0a4e6c6bf47198b7e459459a85d71af1002611d8d4d042e16fc9c887f300f22bf464d8afb0af21c643c680091ce201440158035006603cc1ec938d061e147c15a838f0b9100262df823b272201e43f98c9b0af21c643c6802307824e241e687870efe1e2438787690e4211ac02b811326fe1054047810f193e0cec0049082a71316fc03c823b27222c5464e8d4d0af2008c1e0842f272a015c38b871b0ed21e0c23583cf0b22008c02b871f0ee2023c098810f01820cec9c4539595f62bf410b8113259a023c23d810f021602f41c980f3008a4e34958830e8e33008c1e087190ea21e043b58057079a11ac089937f085e4b3420a808f021e4e5408553918b7e4e429cac39302c9353603f8d4d272e459411d85bf00464e543ab87890bae1c849ad8d06a72b353411d85bf26ba33e26a6d3970476085c03f8faf01e6038c950858b00a64e542df8b350062008c5a18b451a923f6c1b58b1507e235346a5939b88961e7c2178792a72f01fc9cb539981d63ada9c6c26d27194d2e164934aa72f085c2df858b00a601e464a939584b64cbc15850938226424a2b7c6570ca615ba9c9c0790bce32829c8c0790bae3292581cb3516054e3e16182c703894e36138830ea71701e464a529fa53e01b29c4c2cb06dd4e1e0879385812a18728ccd02123314e0e73f86670c7212b27bcd2c5002600e47bc53819712352a9bfc127193a2e6c862833b072642d41a182230d06451612f85cc84af2e6c862914504ad4d0e1619342a6f7044c087472f867a1cba83ec78320f94de612f8af0a69f00ec95851938df241da6e7c20b15fd16fe2df803122de373c2df93110b7e45946e7825f0046175c9b983cf0f0e1c3c2f393789b9f16fc0188dcf00d6464c815817b20014bb61d99000a327085c6e7858b00a64cf26e7c2170b7e00c47ab91652136162c1358dcf269e40ac9bd83b326fe412c26b92ed02fa39a47a983f923254bb62ff86090caa4bb29bfc6530aca4b14734537b8b7e373c018902b0bd609ac9bd937d85920b148c983ff028e04429bdc0311eae459473485d717c5373e2df85eb0476097c10b91650b16014c6e792f1876640226e7c5791b9e4bc43ab4dcf8bae373a49ad04b22ae24d430086d48f6f1edc4a650718eb6049c83847b787e21eda9bcd1c31b8d183e0188f5722ca104c14790591dda0f8c135860f1cd14c46863931107d603b498a53778a021f1a9bac0311eae2724734826b200205ec03553738a0213dc6e353718f0a1cd4054536f8c8a3b329b6c20d25110f9601b83e4a6d7038c05453699f663f1a2dfc0790b7d49c60938d349feb11ec7fa931b24e14d9e01b8048a6cb11b424547f78a0213dc0b045bf8fee16fc9b24fcf81de06441d682ab1f9e42329b2c5e70bd633c29b0c01701814a3609081271a71476609b80ef0092004401a80331f6647647f445bf80f216fa7cbc1371fa12dbe16b803e8b7f08ec2df87f700463e5c2f58c928b7f08ec2c5805316de4a342df5353826e02ec05e908d05ea0c940c884d3092a126420d90c0a51b03bc10b8ec98092004409b908d04b639ea2dfcb6f042e4a2476444c1842e03bc0248035002a00447e580bd0176427421e82c320ee183430b842522fe146c15a8191031215b494684d9098216fc2024ec981de0124015802317320f343ab8431195d2dbe10b80ef009200d4008928916de03bc09b80bb05ae11ec7648b9a96df00ac0118b6f17331dfc3c4878b0e42015c0938cd9226a420c66f4b6f842e008c1e783cd09de10c44e48b6f17314d1e090812719154cf612d82b0a677044c02b51ab8ca619543834cb39e8639a258cce6903211fde03c823b1632008c2c587f723420f3c3c3870f0e82) (q (ReplayFast.packedGroup 6 0x1fa4068937e92971f7c4a549e39f26278a57cd20f0989278e8b2860f0fae278c581921d04be2be41f58d4f16ae459412f8d4f15f2101c137826b056e11ec14783c5006201b40119165080a160c29d83e701ba3cec22b861b21823adc08980570e361e0c94d8b8e96af183c1f5803100da45943eb826b08f60f142038023080a160c2cd853b07ce037481f84ad0226015c38d8783253646824f1c7d713c64a847d780f304de09ac77480310686023c8628aa116ae0ae458a8b5896af2c545ab4aa187f601a408847df886a1f7a4f1c03113c601b455082b719260122550c03113c601b48b287d704be2be4203826f054e3ebc06880f708f60bec179833716ba137c550891d079210042cf906496bb101c011869d0e061b5430986010c2216142209065212612b2550c407080a166c48e49e3a2ca1f5c12f826f04d6183c0188f5d07f60fc412f8af907d2008c15389e309be012448e8b5d1d2e1a7c2b685410c2e1104253811300ae1c7c38d870f0f060f3421a8aa095f3008c8108ec700ae1c7c38d870f0f062be4826911e9ebb008c82184ef079e1e1c3c4870f0e42015c0908aa1a23e33e24f1c3fd07f60fc44f1869d0b4a12b4286856508824c5c38147d7846e41d43eb90cd01c600c4037905900124d747ae807f082e0fc40118aa0a0eb00c43eb806f07fa0fc482c860f20660faa3ebd0590c1e3e0483a80530fae4cf47d780f3006201bc20b905916064a8422d83f91e860ff41fd83f100d6008c15a838d0772023c00e935f13c91f5e83a8faf01c600c4037841707e2416400480230fae2a866bb8d8308961e7c21784310f2635f23ebd0751f5e03cc018806f082e416458192a108b60fe47a183fd07f60fc4035860f0012008c8b28285056a0e341dc808f003a27943c487210fae015a4f2c3cf079a13bc21785a5139210b434c86931f7e066c30e47d78326023c36b854302261dbc08789e50b4a0cec82481cf03c213bc2b283cf0f0e1c3c3eb92951aa51f5e88a8e89062a07e41b2874d0fda1f5c84b85f7154216dc5515075a0b2183c5df8f81842e0faa763d38119f12f3e1689212977f00c45b3ce3b00912d761fd83f1004613bc2cf83cf123a46625a2c43f126127960ab8ec693c70ff41f8802300a6044c09e80570d3a1c6c83e85a48c1f08dc30749df806201ac0bd82ac8c1f0bb45a2860f22ca3e047539075054a27944ef854b0a8a279c76189e293bf41d415482a50c1e00c47af8f572136002401189df028e01b40c4811300ae1c6c3c183cf079a13bc821919c93bf21cc0768f4308b61fbc4ef8bbf08962f3a5a2c237168a09bc12f82ed218e00c48b2912b03d601fc5b385dd16be2d746a787ef242b03ac025512b968a0bb4581807f04be431c8b28d4f225646862ee8d52a257097c011929b0f0e1e24387872100ae048488fcaf11a0d353e6c48d4f1fea340a5a2c23700fe00c403582ed218e447c0f5821304062d1288fc2ed1606444e71d8050968b444c5aa8b4516863efa889cb5f16ba3efa83ac03122dd3fd6578874f25453d7603f8d049cdf39bc5784e97866e137c74b4ee98c123ba274bcf2d0cce18e42524e3b806201ac15a8c9381a22c7e19780f692cb390471d875b1c6d258e4b1854b12c92bde093811b19392bd621c809101791c5603c8009046e003c2a1802315ea1c6c3c183cd0e2a10c467147158012003c2a18023046e2bd438d8783079e468410583cd085e01fc6518f970e292bd658f8b1d00ae01fc0898121024e328c6478ff519c51c569ae8c8e8aff447c087457d886a10c469b449784be0cec10f449584163e7c0e68fc705964daa0fec20903fa0c3a007c079001e12547e78c8c883b08cc5c44225849a443a007c079092a003c011822525461e243908237272908960118c8b08624d1c1e687890e424852007c49520ea008c24b84ef079e1e2439087870e1e1d04007823726b5003e286850709de101c9418217001e008c1428af315ea2bdc11b8c831f7a015c08981ab032a06b41a7831505a6089410f857d0afe097c0e882b103f2167c3a284ad0e2a10742204497892e3f3c03f8c80892f3f3c20382172256135c9808e9b025a135c6499113080e125c2d285812559125e2038af313921a7c34b859b092e3db474b8405002e02547ae841aa603324c3f992ad8bbe3242895c12d2255478e0039082a257101c89584070d3e11ec74b84a7012a1102889c40709a604b4939814b0982457a0efc1df03c60c3a7aecf5d0c39443e106850f222646ea5ccc2f7173141d624a80790012323c7e7c23726b9125603c84949d37169c2d4903d056e0ac42c192391ca615b25ccc2f505051c5e31a86a48b8b101c85484ad0d2e41d224ac237092a171438b8ce1004601fc650812700ae1c6c3c191e307991c5e24a82370b8a1c5c07781372636082c109808f21191c5e03f8ca08b8b171438b807f13df2c5464e47178b8a085c944802301de0124015871709de27bc1e74717842e03bc024802b0b8a4a2401189ef079a10bc38b49ef80462e6238bc217139203bc024802b0b8a4a240118fd1221e4d2c089939d00ae093438b871b24421e2c3c1856d079a147c21883d919b1171610b9283004617149b484ef0a0e14341e787870f121c3c390805700fe27bc57e8afb192a10e430e90c506761a041a090b3032a156c94a821f2602) (ReplayFast.packedGroup 6 0x1d5c3c3870f0aea14040148195046a174e8b88e8906a21f1a13fc031126e09fc30780690d5e054c60585d318191abe82c825f258613062ee8c7484ff01a4307827f0bae30320a9c1530bae31ba13fc60f033e01a499e825f04fe054c2eb841307d226ec97e8c2084ff4b0c63741538bae308497f8c5c80d3183c01890e900d23d5c13f815324d22f6c5618ac10426080c26041538c1e01a413f815321d2459461a8aeb219a082c1268ec704d6277a0a9c15304fe01a4874860f2622444a0a9c27f00d2426c874860f044a054c5ff8c2b185e112c97080e3254d09fe018806904fe2cd474b8f5e8983476c3c98b2284ff067c034827f042e080c10980311eae051c036806b054a1304821879b0592024c31e830f0c16146213fc06904fe3df2260c3fd07f60fc40188f57028e04447d58b5b0cf6169213fc41300622bfc018806904fe09ac8b7427f80d20fec874860f04fe2adc4e48231032a1aba13fc0311eae051c95380f501da39a477482c91f5505ce3c3870f04622bc2034c27f00d243a4307803102e6082c1098ac315820ae20b9c27f02e601a47b590e90c1e4a845c78c3085db0f241f984010b564aa42d44173806201a4036815d02e609fc874860f22ca15cc61a417382e609fc874860f0ae6444a0b9c27f21d2183c1128bff05da30ba034c173044e13040348b0304162c0c101821300620fe47a18b5d04de45e40354069898205cc113821700d20ac2260c27f0c1e43a420984170ae62ffc61584c1182509fe118817384fe05cc7b5826f006201b48748b350c1e29ac58183eb0416369c6188195212529ae7b5826f04be43a4307821725422e3c61880291cc22bc45ab875309de1e0c4e48a6b079a435c2188ad29cc33dac137916515d62b9c86b4c319ed609bc5618ac121ad2d5e01490ef15e129ae20382171f5e03cc9508f6b04de2cd401891651392435c30c8f431ca610042b690a10b4905ce13f817300d300c41fc8f4307f609ac13780690f263ebc5c78c930c1606740478e6102151e4e1fc8f430416084c10b82a516b905ce018827f07f23d0c20b83fd07f60fc459a90e90c1e45940358a6b042e40cc3c98faf25420ad407180f308b6023c1ce85cf003a05cc61a8c6918e243ec62f49e580521e7a0b9c193027e0f040b989e5005230b46158c2f0af6112c83d417387821e1439d87870e1e1dfc2bd92950ed20cec087811302e630742368c1a94d700c4035827f166a43a4307916516060fac0f5820b1b4e29ac61a8b5518ed29ae20b845b22ca3a9c10583eb0c1e2d5c6188c2b14d630ba5abc60f032a056c84947938062105c1fc83f104fe2cd4874860f22ca085c7d780e3011e1e4c8629369003a10bc19d84ef03260f2c3c28b570f3231c48b38c5e96af475c3c343d18f060f423a7c2d1035909fe2b9827e8d5f0b442778e8884ff183c874827f006245943578f6b00da097c5ab815d0e9d2d5e0ae8b5696cf10c46034b5796ae308c6078c6924da31c25abc3c11fea301c60481950af64042357c60f21d209fc20b86af0e9f304c5ff8c2d24da30ba357d1650c1e43a420984171e7e09fc3a790d90f0e1c3c9bc827f08261d3c0ca86ae8e9f459430790e907fa0fec1f88031042e40fc5ab806b04be04f408687b10b4a13bc3a74b57842e00c40348b6684ff09fc2b9c225049a431c1f58b5720b109fe874860f0062459413f8c3517fe15cc036815d185e0bb4889c5dd18610bb6874860f18260bb41f492ff185515ce874860f17fe304c20984171856130697f8c2e84ff11ec20390e90c1e00c48b2827f1ed601b412f815d02ae130486c87870e1e2bc480c8f3f0ae64a4a86cc029079a4a6c21a8c0a8983459430790e91ed60bb41f48f3f04be00a4578874f0ea613bc3c184c09e7f436461144c1a1d2183c1e6842f09824a8c55944c1880e3dac17683e9042e3a6c4e4803122ca3c3c7ed85a5094a160c26f8e5325e509fe209827f032a00c41f586af0982024c79f44c184de101c550834316b61302357d0e90c1e00c4035815b02ae1abc849c1eb26822b7456f87ee8d5f0fac889427f87fa085c81f841708f6101c874860f00624594887825f04d601a43a784ef2086272426085a5054e0434550869d094209fc08980870592024c024830f066e424c0508c0f18121abc6085093a126308a887c031042e2d9a86ccc0f18e24bfc62f50938bbe309283ec5ef18fd41d62bd900c9f0347e4028474f80520f3c3a78f80a07f00c4137806b071a0ad27c0c19515e23a241688c0e835f4a6c27d81ae9ebb127405f4f0f8d2e1a7c2cd92589d8f00c47ab90cd271e39a274bcf8117b536be1688e888faf1814787460f8fae183c6d782370fae085c0188f57254e03d40768d4f04d63ba41a18f7d042e00c401183f907f63d0c9ba84ef079e1e24390933b20c1353e018806b02f60ad24a5c3b309ae06423ebc7d7046e01fc4a5800926ba3412649d2a121b11f5e59a894b0fae09bc135860f00120fac10b92a11f5e03cc03f8b6316ca0c3a5abc20b171e443c866826b16ad252e03f82370c1e252c5938f8096bb0fe4821879b0c7a146430584e726120c3a4f1cbb72476169a4a5c7d713c609345ae894b171f09349c790cd04de09ac58192a101e6143c4e4830e9297014c810813d087e252a5aec9e3250643343eb826b0c1e09345abc3eb051e))))) (q (q (q (ReplayFast.packedGroup 6 0xdae20b90dd06d60bd486b419b8042428a0b9c173013e01a40188937189a023c137844b00de01ac1fc813f02b6055c00e87ef032612ec2bd83c320f6066c6259357252912ee11382b083371d4c3aa878f0f6a0f542db84ba82e701a40b98031013e09bc03783f9011e0074035815b02ae1fbc649819b03c23ebc0718193166a105c86a83fb078601a48b280210af608cc491860f044240343a9870f08da1e5c38f8057022601fc2eb8d6f1ad2112c88d85c48c1f16ec2dc82b50c1e1b4c37b844b150d183e2258a8e84df2cd4018826b04de324c10b87ef07d6485204fc60f013e051c3f483eb00623d5c7f645b38b660f52307c09f0c1e177487480690bae3892307c069013e17743074a7b8aa606a24efc3fd07e2421a4b2c235047630a2491c07f1ad5183e627807f1ad9033e43681a510f5027e0188217019e012404f8f571cd209ac8f7409f842e033c0188049013e089c02e83f11ea64a7419782b6813f085c01880cf0092038c94490e900d2175c6958da91c1e35bc71d857b032a097c11087530e661e3c3078025022e027a307c007210647ca04fc2d1013d18360ca9294819f175c067417380fe351a067c031042e033c02480311eae2e3c73440cf80d2033c6b7807f18a1033e03480310982085c94480491c7609ac3078c031852305c2bd80cf05f2045c1688231126e1832067c03100d2085c0248e3b0982033c0b9460f842e00c40248e3b04be01a4260807f19fa351c11b857b0242464480c40cfa53a03dc277806d019e0fc41fe8aa120be1692306c0691892300c60b80e5042e313422d844b0c1a097c80c87530e661e3c8f1809e8c1b40fc71d82b52686248a260c27f18060094614427f8042007c684417382e61fa41f4929d1dd905ce1b5806902e631346018c29189215ec0ca844b05a208c40d6873d1d321e2c11085b907a905ce03f806919fa351c119819502a704841688e6500ad01a601891650c1e01a40a981730982259413f85ff0c1218345758bdd0276092c354843d179a10c4348823913d525965738f451d5513060a9817309821e4e097902c898301a430784c104fe175c57144c18bae2b8213fc15302e643241fc90cd01e603ac01890d282e7054c59a806922ca05cc09d8965098209fc4ef8d531b962e045bf8db31b7615e43c9821306d64adc6e149df805209fc260806922ca1e4c0f589df26e61d5c3c38741046a06aa4efd32b1c8125965ed813520260a9402c47939606054a260c5d700d209fc26085dd1b891306018806902a62cd413f851722ca2c0c753879302e613042ee8bd48f272f4c5e08f4309f6148448344c184260dac01481eb02a604ec03483c122ca17744b2873d0efe0f3421784c10fde09bc0979012898306548e782cb046206a213fc153042e05cc03484c104fe1abe32b85ff0c16194c28d856c898304ec161861b0c0e10f47d0427f82a6085c7d780f3254200c47ed83f1220d05ce8b2860f02e630d40348c7b265e179c63b8217267905ce2eb84c100d2183c3c980290bae054c10b8faf01e6038c9508069166a183c0188ae115c631741b58fdb18de0fc4225879f085e10c412b8c6682a705cc13f815322ca183c0348c7b13be45940a9860f15ce2bac0b990cd00621abc4ddcf57177e39a20b9d16502e6054c3078c3500d2372c5bf8b810062179c6e38217137601246a980ed23de3d5c1359328937745940b981531a26085c9448db325fe3e4c6e1415382a641e40a989bb219a03b498a80e3213601a430785d714f52efe10590cd171f09ac6a74a7b981a31749718c6e937705cc30780690f27175c61941538bae054a13fceab07e23d4c125902d219a034410589ba82a7054c13f80690f26054c13f817300d200c48b28b8f205a3aac866820b07e20fcc2048f53126e03e400e851d078210fc9518435253a136c3bf833714f629f44d9854f12c92e3e03480311aa22e3c49b8dc0971f49b47c18db884ff175c59e817300d209fc6884b3d842e00c459e804884ff00c449b827e96bb092c15b427f842e00c4024928902e601a413f8b3da05a3aac12583f11ea62cee06889bb9cae0ada13fcd511b624bfc6e041538bae01a40b9860f006230cc60690c7126e17740a983e918e905ce13f907902e515d659e8b3b061d05ce2ba89bb16ba15d40b9827f22ca0fc402e8227171e179c6a04b8f8a022f3a5aec575265e443a2bac17304fe01a401891651b1a350c0ca85751c8213ec94d87851d1e2d7402e84091c724abc49b8e3c96bb089c6d7457580d2459410b92891c624bfc7c98e3c82e715d40b94b5b882e4372535c43721e505ce0b9827f00d20f048b287931f263e0c951877f0bba25923c9c5dd1a7d05ce10b8173265e2efa0b9c79304be00c449b827f0062085c02480e3251200a403481731a7634c4225879f1f0615f20b9c17325451e4e13f8031042e0124071802900d2404c0378113082e04cc3c98435079a1e1439a82d101511e4e69d8d370afa43ca13fc27f0f264594307806918f600c4997916e8f274594307827f00d231ec3c989df8bce31da4ddd32f1ed51e4e8b2860f0d5f308c607803101ca4b8422389371e7e104c1f489ba84ff175c13f84c180d2183c260427f8bae09fc10b80690c1e303495185df0f0e31f438792ed0766097c15b822715e109fe307827f042e01a42eb84c08aeb) (ReplayFast.packedGroup 6 0x2de60a58b789b6305742654daf89aa3fba6d5c4072159353e0f084eb0a793506034800e9a6b112c81883d69a27155c84b4bdf866218dc37f8666862f0c5c04d82d4978f193c27192ea976709041228d92816f10fc04782971536275c7568fd3176602dc075830f258e065c0e4801d0c863db25d9c43f011e26ee756909d087a10944dd4a9b8bfe4e4a52dca5b14ae1b8c54d4a5b8dd61b7c52d40d381a2034c03644ed8b0613b259fc6ed0b8d0476037839700d9045608a8b3f183d045608e8c65022a34d208ec119023a302a58ed0b1009d2c26203869d22992c062198d2a95e718e4333499b85460a544cd457585fe22dc2df8c3085ff22dc58482ff0aea01e45bd8b1d232a2dfc5808bc717662bca5e3c233032a008c00784fb02a52dee9be88b695c30fe40374ab384be065411890748aeb0bfc45b857526fa2aaa2bac2ff116e2c245708061232a2cf45698b7f158200a455d8ad708da2ecc5598437024a45ea17fcb09116e344c03e8f4d17ba185430382ff05fa0bcc30d8301058a0b0c22191830aea2e5c5e38b77086e2dec35482d114562844346834b17be0ecc50c4d13916e460c5848b2916392f7609d813517b92ece16182c901de4e8a584c8b71766344c5c1808100fa2b2483c8b089a2743a40348ac9186301e45844bdd8c0e186c16182c9087a030255dc481058a0b2455d4bd58f1612ba5e9c4151ee52f3e126820d0a1e07325e0c1ef168d2efe2058eb897530b1c16483c524012cf60968b3c972316042039146969f03bc9a54b43858e0b0c28790f6965301a40554abb8296044245bcb29116e020c0408aba965322dc14282fd05e60b0c041807d169e2bec01880ab1e8a3d0c75a805b16860ed4151889d05a204bc5944b638b3e146a45bcba9172201ec5a78ba9172201ec45b807915762ddc5a190e90ba62d8a5d4c069116d1cfe39f81a8971f3a243c3870f171d2e4645b8afb00fe2aac8748b77163a2c0458485d38eae1e1c38782350a0200a42bc81950ba52e3e1a89170933b1d444ce4b7784962dda5c0c1950e9f00943a74b7f849a2dde105938e9693101c8524b3ba2061e32582c273083216042e548b796922cec5a48b05165a22dc5c88b8324da3e0c5c54b53878a0b1c1649016960b2d24582807f158a00c496d491b89023e6a45bc91b17160bf41798b7f076a2ddc1628b531e862e0c21888b7068a231a5bfc91b13af181c30d843c9237275c5a482fd05e60b0c16484d1077a2e8448d80e301ca2cb47ae80ba92372ddc4eb8b4905e60c04162891b218a03da48dc2c505860e8c7c3892912560d3c250891a96ef2d2417982c706020b0c1648b0500fe2b140188b351e8a007482d805b126622740b890ff100d2dc61fa811093af2d244eb8b3b80fe2b124ebc6150c0e0bf417983b513ae04ec59d86a916bb04bc8bb49d785862c140188f43170602ac75a89d7114d2d4e0188b04967b11ec1754b3b858a0b0c59d8b3d14860d145184b3d858a0b0c1a5835d14292cee16282c3143a28dc1a88a58966b0bfc17e82c7059200c400e83f904f63daa582cb0500f62d22598c0bd06520302593c23720e12c0e203908f0d3e169a552c50d1549027e08f809e8d871c2438286610d860c3a29dc4e90a752a9e322861c954314348c74a8f9d4e477c28e81c6950f08c480c49bb8686043a3dbc4fb179d1d569b883cc8c1f0ca498c460b8222171685a84ce87a30f4438d45738d0e124a25dc5b915e109be19181f2813f1a442494069a2ca01a41378bbb0ae612ec137809f0416433403491651c2235c43f48b35253a0cbc03f8b5d18a515ce2b984bb84de01a48b28bb9097515ce1e9826f013e431c0349165177235c403f8c531d560fc4864860e84df175c2b9826f051e027c105806900622bfc7258bb48ae709bc0348b530bae2ed4874807f159509be04f820b00d209bc25d938f049a171225dc09f219a00c44dd426f84de027c10590cd00d2175c25d860b0ae63ad4816824b1c1e2cec3f44573813e01a42b944bb80d2027c10584bb160643241f883fd1d5640cc628460b87a6027c863860b0c1f2cf41f5460b8bae01a404f826f0ae715cc62844bba71e092c564426f80d209bc2eb809f041601a403f8d6f097643245538b02897715cc04f436b8a860faa04fc06922ca027c5dd809f00d20dac25d9079159512ee04f806906d62dc425d85dd176112ee034909b175a085c5ed8b31046605cc3db8ba886d7027c034860b0bfe2d4c03f8acb21d2146c03490e9176a0dac2f38bb086d7085c4e4409f80d2459404f8bb9013e0dac25d806922ca38446298b2721d238ac94485e71c4d12ee1b5809f097601a48b291b91c2112ee04f875486d70f0c04f806922ca183c696836b097638846b8875518a604ec8748e191c56248e23687978af2438a3aad16500d201fc6b8460fa2ca01a404f860f18a61d5483c8d708eab459403490e91c5600c43aa89371c411d562bc8f83256e3862307d16500d2027c6d5823322ca01a403f8d71213638843db8e1902e7048c7fb8b770e39027e04f806902e62b2487485c58bae2eca137c07f169d05ce16282c900d200c403f8b4f028e01b41fd8110813f027c0b9812f04de404a0b9c09f097605cc59a80691892027c25d8173013e12ec59a806900fe359a25dc36b166a00c47ab8bdb1fc21fbc10990572591)) (q (ReplayFast.packedGroup 6 0x15544ae45498a920d4c4a38555130515265258549135115fe2bf8108897f078425f488b86061fbc341801b002a0f142a181e5212614e243ac8670aa62422083c3290712041c8518eda8d0726fc4e189c1153912fe0f3925c870b047c135c2470d2235920edcbf500f6307a083c38906520b0c1a186091fa609ac194838906863ba485683b516b22efc081860105c2492c161860903fa1a0c30890b50f62041c0ed924924ba07a41fc83f3095a173483a8329076a0fcc1fc82e1058607f48da92490b9a14e48198875070a071c2ad84bf00d2059225fc701096212fc86490cd1116188457c845f11b1222e1b3887e870b1c041fc82c303fa0ca40e182b902ca12c425f90c9219a0e1447689171212225424485bb0b2238e21c2c62115f2117c42e88f1070a222a57cc8fb111a217c1c2c323070921d61da81fd0abe42ca135c32907120d0c774860105c242b41da8683216a1ec45ac8bbf020e46d40ed9249054e078c135902d24ba05941fc83f30b5612b457c86ff097e432443a90cd91de21de47c845f122921d6866887706ce21d243bc45f06ce21da866c8ed10fe12242ca805518cd4326415882908be20ca5acd0a31e692b565ac8abf023e2b525acc12702362d62856c17b03022efe85683891d7a0fec1ff83f5177d25c61c48342927324e44b884b312f5431e01d826b00d542b6194838905c2428e3008342a14330f403e8bf09d0f42840408e86a14330e484cc079197542562f685d71bb5424e0f48e470a6e2bfa83ac5430a7141c61ed8458a0631a44092843712dd1aae19482e10c8a48ca0edc1970d55075e0ed81d6a053497c8429082a03711b48384fc181de400a7aec05120363f047ae458f88da10dc826877f0f0a495c747858f0915405e2c484049fdf10dc8bd4f5b96fa452a7a9c6631d3a18d42d24f51883200c47a5804b009a047406992069e4b06f480941d783ae0072366c6230aa219721c2c5bb0dbe0e1432e87f50d6d19f633e86cc9d1b0f043ad428183b20a02733c7f3198d381e20c8e8c9c0b0cc49c145078a0e424434c850d0b4d141e2d485ab0a1a141c9cd4e0192e640dc3ab4dfb80ce399c10f4df38af64392273c4f91ad90676273819c9bd328c41a28a5888cf119c27c8d869bbb10c489384929acb1d5c691878507da3d6a691c02926ed33263008cc88c2f185c301843c938315344e049bf8aae152c2a889be89f313e46a884fb1add13e627b84f91a8d3326308851a8ac3158478d4c478b62394a1efcf3b003a0f7c06f845a89d70784275819c977f0d0c047848521812e868e28d54929b2efc5d08dfb129a348c6238f511991311e5d08dfb129a348c03d91351ac92efe6238ba11bf601fc8148d64974325346918ddd1aca2efc09a8ba11bd245dc70280371ebe0fa47f74bbf977e3c946644ddd977e01ec6644bbf9bba2e846f48413007a01fc03681471ac92e865df8e071742311c4a68d231c02332403d8d65026a45dc2eb8e04977f2e84623894d1a462efc236813b1be52efe7a987b3177e359403d8cc920b604fc9354bbf8f1a2e846238bbf12e633227a9ce01199225346918ba1188e0f0c03d8d65026a45dc8818e049c032e846eecc47129a348c09791771bb92efe4a68d23177e37760558ddc97432e8480b4ba3871a0eda5d0c053129a348c5d08ba3206200c483a80ef23fa2f6c70385dd1c0215a48158219040e377479e80ab1ea6421e1299042a0eb0f4c4a68d2317422e8c8fe8bdb264a42624a6c94d1bb940fe842916aa06301fc6b2494d929a40fc8188f831be525368188df3004e2e845d1847b025a475483a8cc9213600c44a69351028e37ec20c841300d6381c6f48391086a112c2ee879f1c02038c9935075a06237cc7a68f24a06340c46fd9075188e11b421b8027078241348bd90870efd40c684981252061424e6b2807b1f263322818d04d0f0a3a3c84984372062124c20586911c09424e83a8c46a10f11b4089805b0816442c702507580a640fc8148dfb08da311c838c12320af10dc7cc503f9aca01fc6235031a5461e147478e6d188e048c92f80791bf6426c6645029a136405e03c8cc89cb709dc72d428d83a20a340fc5013864e48ea708c1d91c2140461618327061d3b661c6817f02c928361b1835514193b5e76c8ed6942f0d1c1af8359142d37162038dc4840308049a7500b8bda4b2a7fac5ed25a53fbe2f692d09d030804958493382ee24ca114c2291d0113b628584ec9fc3023c87543178c660c5a13fc02304fd3f6e0aa93348bd300cc2f44f9b849a46ea214c323247d036606c84289f0f023c87580b68b8b39b40a5812b09020fc42e2915e9ee71afc814841520153d76028901b211a06f405d4f5784224a2279fceb516512a96018814d265114ce2838aa489db066429984ec9ddb04d48164ec784a216a2753c3fd0b493a4e0918e931fed36fe1fa83f100ce36fc1eb4e978efe1e2c1eb4e6580220132730c433226d392e08e827a93af2a6c4eb92c69c7b2d9c625843318052d9e21a8b669c770e2c1cb818e95471bac5514a5d8dbe1b8c36d8a5c95471ba45514e11872e2c5a6e5c3010c36115a6e4c2a9065a4c321e8c02307a129b66e48a6c87a30f4402b4dc989ee13ec6194dc7889649e46e4927a9b8b1a7484a4db3a4a2457a48dc481078a49820aec93702ba246c01d92c100e1) (q (ReplayFast.packedGroup 6 0x260a4a4c5572489183e4a4838d020e0ca430784031345183e4a4838d020e0ca430783f51347268c086497592ea01f40418ca08c1f0ca44d1860e92eb357c03d8cc29287357403e8c9e911725dc4ba85551281183e0838949071a0ca492682e10c8a3c1c30780430b4a016c12c888b008e250a307c949071a041c19481130c1e061c92680f6935f102c2d249878b160952307c11312920e34083924d0c1d25166ad807d1939183e4c38949071a2514021810701de044c307805b07ea0432307c1130c1e4924084810d00220fec83689bf024e26bc4e0812517c927060928c03086227024dfc9bf180e30f46258bf1086a27061308a04937f26fc03b81211a3126fe0908c8a935f049460049a99a32048461e497f87e20fd426549498652010c1da93430bfe26924a2c043020e0ca41c583b5268605ec0c085ff249a0b822bfc279217609ea1eec38b03c64d0a020c04108224be2056ce291a8231e2021c949020e010c02380ad1e6a02cc32291f904963aac1ee907316e102b602d902d07ea430c8fc4043820e010c05680b3249a05ec034857e80870ca402180f6927301ec03844f980d22fd408acd4119a101c66508079183d010e19482e10c8a180430285ff1e0e47e402181070586061c1d3817b03020ecc94b81fd22be1b444458e4d044e24e44bf8e3518e634f45c48e228087010c08383290586044c03884f9135e26a48fc82e107ba251408a85ff0c8a0e9c0fe888a9353044c08380ad249a4314087817b07ea26a24d7c071022601624d3cbf912a301ec61149458652269a445d24d021241cc8fc4549832e071a27cc21702262524083832909f219145db81bb0aca143c170888b0c1219544a289510d521c042a449518652085c27c8bb703761914170888b128a02b408989492492254402290be92a30fcc1ff84a6928b0c1c08989492492061c02291b5205a497437e8ad507e60ffc256488b8652085c27c864505c202b40388113020e0ca416182b10716251227cc0710586272427c856d2442071c83b81971d6d13e64a88071820e010c15389af074e05ec1d98113252e0434926915f07f60fd42018f8523f201c402d85cd049a222c27c812518d617ac63344f9980e13e4608488b801e222a4d7c113020e0ca44d783f5021e02b407b49af935e044c92492b313530ca407b8113020e0ca416180ad00b626a456a8945928a4d0a4d7c113020e0ca4320923b1e0e093405690c5021e12143544945a49a043c0bd89450afd25264d791f9016625242ff8107058615241d489b98fde42ca4d7ce71065225242ff82db01ee0e9c01a9342934f183c0c380f69293252419489a581de0b824cfc3e507c2104428e495192a20ac24cbc6530caa1c024a4c949132d26662878570932f041c79a91b5065226a417049818d1a1a2c70b497f92f21b6c4bd494986523b6c10583291e6a3b6c02189490ade2d7c034902d163601d456f494986520b0c1d490b305c1010e2a19223008525161fd90b69287259c4ad8355129124ee49d85570a96250a49dc9450a9a26022bfc38d0afd23660f380370a791aae25684e08a93173c92643dd86520b842ff82c30b9e3adc0cb86aa80870f742a488d9008624ec15881c306521a0c0db89af12fe079c4cc925d132e0b824ccc55710c5265e02182db0c0a152446c893b0562070c4d786832492261c0c390710aae26e24bfc6570086150c1949343074e011407b80ad269a49741e2853c927723642a48107054e254434186451e6a155c2a58943132e0d4c4d248d98a9223644a886830c8a3cd449d49518716195c0f293429277236415385490a86041c19482c3127625444fd854d133125464a8854d13020d4c5244951928a0d4c4d3493b8cae4e3474f48d987ba010c0838329127625fc46c864505c202b44a888bf217e011451d49518652041c02183dd127625fc46c864505c202b44a8887f133e42fa4d4c38d2499267e02289e692a324ec10e835312a125fe2a483dd008606dc0e1890912fe26bc4cf83dd020e291c7838357153d268e0c0923491b3291c505821d13ed1526105804287bb010c1058549008623640db887507ba267e022925c90eb13bc2a8887487bb0f744c3c32901ed25f603c896380fe32624aecc1700f62fb2476c07b17ed236602184ef038e065c08388d90b9e23b449dc0b31cad23b627790730211236627782c31d6e195c341454989de26ba1eec18102f6041c1ee83fb02190f7602184ef0d060e9c32b934303ca0ac412681e702f6431c0cb89af2492060481683b3030e150c19480ef21260b84783860f0c02180c367853907b612341ee89390bde388c71f8e35206234f21eec3dd0a921c54445c1270242349a2a4c4f918ce13dc62544f9824a177c60743dda51a30446358c7d20623152021c3291db6180c2ff91f9016648f49108bb70a86041c4459343071a0e2c1d388d9044e010c1ee854909f229141a9897c89f313e42a789a3043a267a27cca47043a282a021c3291db6180c8fc80b324422edc2a1804313c6011c27c8a710a9629ba27cc4f90a8a258c0b4898691b30ca49108bb711da0aac02389da8087010c29e83c511b123b68fc83291db6180c9108bb70a861a0c1eec53d078a26bc1ee88d989d64972445d1f906522edc91080ad05863b6c2ff86031116075c25f86828a9315241aa83671276) (ReplayFast.packedGroup 6 0x4ce09983ff07e60f1c1fc8afd15f63c3c64e868b118e2a3e31f843c8d1710c464c413382661a2a51dd265009d1a2e5f38285044e32641ff83f307f22bf457d82530d163c3c4f7494f8d261a647b6468b88020fcc2d281bf05422162099c133193210041e483c707f22bf457d868b192a2b54113824f192e065473e8ca1135e143430e894f0d721c0c2ac85c6929f325c652827d04c6221a345c3c519360fcc1e38afd15f60944283914d19422a3c6528521119d04ce5698af90266329c64b83a107760d4445990b50db6235221dc445118904ce6538ad30d16328c3468c9d16362be464b83a1077610ec4598357104e04cc44e840107e6094c0e185a48877329c57c8c9707420eec44e8b1b044e2b4c3468c9d0d16328c64c83ff07e60f241e3833b165a2f9c011894f022604842568c81087641dc76e8a3a965b094491090b514752c6e6538af9192e0e841dd8ad30d1a3274438822d06ce2f9c0998826947728ec4684af9994e2b4c3458ca3193210041f985ab15cf089c127824d17ce3254007929b032a13ec3c48e890e420d940cd4ad399320ffc1e48ad315ce089c5668ca3049e09345f38c950046003c94d81950a8613ec3c4815312162f243908c810a3232740cd811321512b9e1f9888115aa328c124c24915af01745f34ad588020fcc2d54ad3994e325c1dd83a111a52b360048be7044e092c30c8c94958b02cc8fc4ac1871a059255dc24d055d12fe10584bf1cea01440e286451e692aae01b83e9009d2a7e37a86ce953b3ca464b4a9780fa328a54ac4ef20a12a2e8cf80f694ff13bc5ab4a71886247043c28e8f14e202046ae8a77824e40ea53ac0ab020d29c67c9810694df160426d8bd309c100e60378039056246140fe493d85420a8c49e449f893e496a530c3310cc9292e1cb902694930e5c90f4a478c72499251fc63b24490b8e31d832b05c5037e06f918c8847108c89047b581c60142306c2310c191e46115915889170fb4218848a8b67112c1f685b30f6a16d425a45b388961e442d949e793ce00d40198c4293cf012c02682071cd1278e2d2824d0a31273e24d843c8c3708340e64619832a14042bc8757171e348a2c7c23316a909ae13585d705fd15d6034848f8a86003a135c26b157622da135c2c7116e09ac5dc8bd105fe16fc5738b5317ba3d345e18b410b1e2f2a135c2c704d6273c24785bf05fd123e1638069186109ae5a98bdd1e9a0bfc1358bab174a2e9c59783c308da0494348848e84d70b1c87482ff0c2a181c7a686a917ba18642ba851b16a6181c30d84430602117459b89e313ce2f1459c8b75024a09aa4f3cb3708962ef4599846d024a3e624f1ca750b2229da4e7c2c70aea01a45608ac915562b5c17f89e70fe63804566473da06e25ca2bac2c700d22ddc4e7936d0aea28fc5558ad7159a0f044b9873d0f19273e1638b7f04164aea4c3c6bf1ee11cf645b8b3d15a62aec56b846d22060bfa1e8c73d03510b1e17f82c70bce2e4a163c98716da0bfc45b82c70586084496281c509de2e0c11383d1165a009c4f18f4d17161a4485c43d1858e261c5b682c3042207141138b83258a13bc45b8b4f13f610bc089813507a22b124c3c9cf033e261c17f49d594ba2a8c53049cf94822e5c0cf86190c0e146c5c18501046a0b0c4e782c513aa15e411a83511a4529160bf806c9483162c17f4a3f8aea2b2251dc6d911a91d363a687ed2489282e27088ca93f70b0c1648e8a93c7465417f858b13c527de0cf825493cf179c56e49e381562e0a4edc5cb0d9d268e4d192e8938701ec5f549c193822ff403c8c80938301fc03d8be4937f1a147b649bd87e616ac28d49a997f601fc65349a5871e1b424d1c07f01022d2a4d0c38d07164cca25fc20b097d25f60d1816092f302ac8c349699abe01fc620494181563762445cc27195201d46a247678102356a315c00f12f9183e03d8be8845f08bc76b4549845a3b5a293c1ff0a9112fe7cf804c83ef306c03d8bf0820f01fc0408079192d010e19480430c1e0c0c1da810701de07fc8fc41d787e6075a083c3290086183c18183b5137e0ca4021860f06060ed44d183290086183c18183b50302061c92484a9020e222c0fb8a430c560ca4021860f06060ed40c381071342122419480430c1e0c0c1da818102f6041c150894086ff02ac65f41f78c560d5c15e888b0652010c3078303076e1b5c1da817b030e073c54c89bd1206263c325862506460dfc4b484bf152e153c92287e30fd61ef43b3874b019a2a2c2938edb033e07da293c6050c8a116454a83d30a4d25a6191832923f20b840cf8645152a155492387eb0e9607da4a0d24d021a26a41fa805a911718ac19480430c1e0c0c1db86d7076a06040bd81cf020e49244458a81148226d4191835313d6441453f8555248e1fac3a582a103e6067c92691f891170ca4021860f06060ed40c392490c56041c1ab8a3e8c570ca4021860f06060ed40c08187249225a419480430c1e0c0c1da8181030e25e434389a511160edc36b862b039e25dc4a0894905420c8c78149798086183c1948303076a06040c389bf12f1269619480430c1e0c0c1da89a38c762692445c5432446268c19480430c1e0c0c1da8181030e222a4dfc0ef1e0d268e19480430c1e0c0c1da8645134920be417801c8ba30fe42e849838b764572315c6250c56)))) (q (q (ReplayFast.packedGroup 6 0x12943c584d307ae112c6394b3d87e634f47a68eb9167a34f47a68aa5129a1a9c1f98eab00b63ae47a680151fc6085c21f82dd009223bc451818106ba231a69ec543154a2534691800f04d6100400a83f9078a2fec5778c6118fa3f8c10b804901de03b460892a30efe1e2c257851f0bae31fc77185ca9a730c8c5aa4d23954a01a44a64bdd8b962d1e15282ec95db0ffc3008bdc954b02046538aed15de2d1c00a83f900fa2fec036811d154a3d2c2f18c7e97c729cc5f14b4781020fcc5a38e6d18a92d1e1e2801515fe348c0f5801507f201f46538aef15da2fec036811d029a4b1c5a34ca787e639b25a3cb47194d348e1f98e6d18f1329e1f98e6d186d327e1a288c0986300549024b498c7a145259ec435086234e2406c45f08ca203256ec0151fc60064077926921192b4e41388b306ae234a566c41708fe405a55dc1b70039256601b93a083ef306c0fb808300d230f24abc5eb0bbe380a48dc9570dca25623c8c12103351aee23d8b48890b052c8af41db8a1e2b4c6058c4f09de076c6188c65086e3fc4092877f0f0a1e2c74787910b0a121485a86bb193e31b235dc14b0d76135456e46bb967a13244bf8bf5088e246c56644858a1e13bc6278ad3181630c46328791090a16147f887851d1e049421b8abb18da15cc34286bb15bb4ea463c4abb8a1e13bc6278ad3181630c464f8c648f23143c56f84ef189e2b4c6058c3118ca0b247f887851d1e049421b81db15ba142c289879122b6052c81d8c6c8f23143c6188c65189e2b4c6058437024a13bc7f887851d1e4ea463c833b068642d4181839107121e4463b85810b9a17242088ef08f2313bc2878ad31816313c6188c651fe21e1c387877f03b63a343c88c6d188213548ab8aba993f3fc43c28e8f1887049494c4c3183b6143c5698adf15ba142c2898fbd025a2f445eec4070c261a5c80f4bd1859246b2566c3d718b5076e2878c1f159a143c0ed4bcb81864cdc05d4ad38a1e2b7c56e8ad317ea24e403e80ef18820934105939c95a7143c03084f918822b4c56f8add26aa178c63b4bc58d8e4472164c2c9012a47325e1c2f705c247425dfc14525692ef623691be977317bc4a64b6d96da046c08f8117180d298656b8ef10b8d27d637d8a6093e327d436f89f0975701d46b64ba79bb609861308cd4822b04546614ba58902052c7d54b97860614f45be4b938a3a411c0e444e98a7a14fc27486cb082a17325c7d221017d2e2e28c824d0a292dde06a90708d170ccc3454b758cea18d437686a296e30c643664b6da0422ff40928c1a96bf19ec3544b59912e1b9c44a4b55a5b207ea5a0c03325bd2cf624084171b612ce62ad91de966f0cbc1c58a49061e03542674b3387160aa41de40f781ee0c141dc4b2f9992167c7e1429185220ddc1d24b2d865a0aac1db4b1b83023d9a57dc32d05560ed257cc32507692b9e18f83a51e021b32496c1d303f1050601f83e681973ac4496406580ca032c0a040e981d2010a56bc5c703ca1732569cc1f159b020c0348c409543353c29e83c9003927de2c085c6835700a40d547bb84c2375a117c22f0a9315243dd8c328fb708b4703468b83b229222eccdc5154244b2299c14d24c5125e17c82f502c90926068839b1cb908b623b83fb0a6504ce0998ca307e608b4124868b15ad08b61f98c9701022f9c02e809907760ffc00c87db192a125c64b822d0266328c1e2840107920f1c1fc8afd15f60bdc17a827913ee176465249f793ee14f42e549f78a224bba3edc13313ed08b60998ca3013200541168acd192a1f6c123887b0d160ed47b38f04959b2b3400d809910061f6c1da4acd82660fcc1248eab17cd200e192832d03911f6e04c83ff003208a2116c1331946026464c83ff003600642808c950fb6071c0e4822d064a125a3edcc990266328c27b8ca10a02325404c83ff00320cb41068497876a08a61c4838d022104ce1148c9902662f9c04c8afd15f6253c65383bb06d717bc007422982662f9c04c840107e600541e285ab0102325c31582ab06d60132099c099193210041ff83f307920f1c1fc8afd15f64b54113824f04a2325c1dd8c95129e00a40ca8bc119421694277850d079e18743c3870f0452329435c87db092e1a1204ccc990132325409985d3194504ce5668c97026643a45f34133813232540ca8803193200a41e787890e4204cc119805706b63a22566cc990266200c04c8c9500520f3c14e87870e8208f40d548038132325464c8501194613ec277813308020fcc57e8afb0b5216944a78ca70742325c007824f17cd0266099809915ce08b6126824b04922f9a04ccacd02664b545f3809915a60adc64b409989de326401183cf0f121c8400c81c10416325c116887310da015c0238113100602ec04c8c8095a708b414e8850959b04cc5668be715a62b9e1518c9695a7006c1259232959b2b34573840107e6006c569824d2102072a573cacd15f62bf4573824d15a7325c56983a1194d2b9e1f983c7211d2b4e20083f315fa2bec4a785a4959b041c124c715193104ce0998ca304921a2c64b81330bda328a345cacd193109260998ca307e609244384133826621c4345822b192d1a2e099840107e616ac099887108020fcc57e8afb129e329c2f78ca1206608c464a4133993204cc64b824f049a2f9c64a800f15ce13ec469859f1199) (ReplayFast.packedGroup 6 0xce42d5867b078a0f2429c83ff00323c0474589370ab2245c461854b120a389c1a9834d0b7220dc458811111320e5c8aa45598dbe156445f82a9043a225249bc90f0dbe244a2acc6df0b6e219c2a68e2686730f141e485391716167c31b8e711e1e0aac57683391b22389c1338cd086732254372889681e703dc056840107f20f145398e9f1c862ebc079833914c23814738838f17b90ce607980f71c862ebc1e283f9080229cc1ff83f30792005400c85a920ca41742d28227049e385491d81610d0e313c71f819b0e3e1c743b88e8f1eb245241688e1d1a520ce429e83030f6224dc088814b1756334219cc40107f2172c2e382a7147503ce07b8e9f1c862ebc1fc840114e602b41f983c9078a0bdc29e85cb0b8e278c7878e0520c619042d4905d054e0a940b083390ab20b440798d289e1f10041f985ab054e39c24f1c40107e60f247b6867513c616aa74fc40107e63d4a722c3f307920f1c8208519211d199620083f31e22199431b85a49c8717bc0564bdd97ba0ee2702c40107e60f241fc90630cea3bfa6aac07919952b7603c8cd486d301e427c40f7815a10041fc80f714e6177c5dd40f781ee10041f980ad06d2093c56e85a5002a355473885650ace01326aac5df18a6100400a83f9054e0aac2e58d278ab6013256ec0f7015a0da4127840107e640cc142826b0792006c00a83f920c6167c2ef8c5315ba0a9c1558aed223a391c5f6838f00f6479c60b4add985210041fc86c90ab20b446018a3b0b9a417c1528f9910b206944664a3b87fe006433a90b5205e3e6405f80c11196060c74f46c9815a3bd491086751d1515660568f2911390da6142826b08020fcc2d583c70b523c6433a903307f2177c1b489f70ab2143402e823118510da68748c5281ef03dc20083f3206601e40348caa81ef0a14135840107e60f241fc836901ee418c03486c90e3e066c03c8af68d930da41fc83f3050a09ac1e4840101ee418c12290330ee21b2491086351eda19ec7228f591f32138491c88ca8d93085c056836907f20fcc142826b0792100407b90630d0e0914286859f1c7e138448088fd10c21bac8d7450d88020fcc1e385a91e0219d478c40f786d20a14135840107e60f1c2d2850d1e321b240568015042e03dc7388565147503de10b801500920cbc07b46c9815a0ffc1e3801507f20f1410b8add06da137c7388049236646d42e786c9099d2bb600a83f9054e01ba56ec5651e82199a1b6c9010dca240a1b4c28504d610041f983ff078e005400c8f0f0b4a3c641b482170092043c1ff801902ea04421b4c3690226049c090836d15ba349a1b6cadd15d90da61b487710e3e066a1b4c0ad216a3b5c19d824506da0da43468fb51aaa04b45764d55815a42d476b83ff07e604dc2558d551c0a390a7dac245004210041fc8057032a1c7c387860d043e451470c4f0f848a00841fc8e3f00ae1c7c3b8870f0d0e0ffc00c8f0f067642d43d8836f0c1a0e447ec812905a244746964f0f850a09ac7874f99815a0d1437186eb1186489c45f4f598d0e02b41b88f298dc61bac458922711593c3e1ff801500323f640888bbf029205d482a4f0191061b7c43f4e8b9d163b8e37186eb122d3b6e36f88989daf1b8c37489189d3f398c9284e8b91aa1b7c4684e719ce2234c37288d09ce31bac37489149caf1bac4804e4587fe00649bd4e439c861b943748833030a2342721c835122a061437588d29c7f0ffc00c81131fb138d685a8f5896670cb45994d918a860f2471a88650aa6155c4838d91121d38d61e4854b0a9a15144338d9110c536c62a5854d10cd364631b8b8a8c3307742a040ad8c3202b46b94d8b8c8207226b9cd73135201a44a68083010230926b9c07900f630926b2d0e907750d3e459882715a60d3c792889c9aab0ffc00c882706ca3f644694d3d8c8e0b92691c89d06a222ca5f1c49d016a10fa505c8630aae242230cca0b129a43a4505894d015a0fcc02e8eab044e2e845f18d8f0c3235525f1c07b00d233d430c8cb8974335cc03d806919ad2d1e59e8871069a227259ec347068a21b2505c0ad1416020c6b94aa586ca3a22505ca0b168e178c2f980ad0106362c5d08d9094170a140568aa507760a8c5054aa58bc62a942f685f3015a22dc20083f307920f1c1fc8be31c8a390c8328b3d1e321a5c2d54be3833e178c55280ad116e10041f983c907f22d1c8328b3d05da45342868fb4968f17b405680831b1d2cf611380290bc62a9405688b708020f241fc906509de0f3c3c38741054206aa552c40107f22f8a056c0ad154a329c62a4aa5954a2534056806900f2335a056c3f31cda0f140568b3d18f22a944a6801515fe082c61b929b168e179c63e40ad967a2a944a68d2300d202b403c85dd19ed348e59e8aa504d6253400a8fad0e2a2f761fc840114e60f2400a83c515fe3ddc78d8bdc968f2a944a68b4700d22fea5a3c77f0f160f146308aef167a31e4552826b129a100400a83f923e212bc63f851f0b962bfc7bb8b46967b2a944a6840107e6005400c83c50a86348c0078b3d21d240cc5fd8c61186e00a469e83cd0efe1e2c10b804912e603bc8fc8c7318220b444518b79087d34f6552894d04d62cf42a18d23001e43a420083f3206630dc0148bfb085e10c463583c518c22bbc20083ff07e60f241fc906509de14341e78fb50efe)) (q (ReplayFast.packedGroup 6 0x85475c8019017603045a3832f148e18fc35186750bb701cc0568a0b0bb60eda102c3ff040a01cc1f986a7094e18fc1e384408bb70fe420085cd054e176c4f842eb87f210042e68dc90b8e282c039801b078a0cc477983b703920a9c3688878840b08543328073015a0ffc00d801506da194c198887505d64754505830f076e08141368e46968f02b400c80bb0182061c523836c95ab006c1988d7892cb006c31e8d8a8da325943684215815a01cc43a8a0b077619941dc91b5042a291600a8048941710041fc89cf8716353243ac5eb0bbe38aa400c59110f51eee1f9805a8e2f18ac4ae46dd89863bba368cc51046636a2332c0730cca02b2364d1b5009119962f585ef1c49176e11c91e48b7b21d4505450d83020122174c01507f22912130c17f021508a648686df121107ee45686df116107d600a83c515fd03ce2b2804e80e703cc150807281e710041f9850d01e616920bcc1fb05d207d2079c50d01e62e145c1817900e607ac056840107e60f2400d83f920c608a446682611b26072477a867520ee3a2a130c19f034a1b2444e40cf819e06840d188a8845303cc5c18b8507760fe41f983c90802418c286822900360cc4192880304c2364a286c0f3170a2e0c7218dd7015a143c6c985bd0b3e08c4286856510e516f605681791c8603cc6eb824f0bb616f446d45db81e6390c6eb80ad0aca0db42dec07303d603cc1dd8015030e0122127c8c50aca39c20bcce4301e602b41ce8179049e375c2de8e710dd2159447145bd82f210041f985a4869f4884457429d8b7a240a127c29d00e505e672180f3015a05e41d08dd682f303cc056834f02f20b0c320824f1eda19d4771424f87422e120bcc0f3015a05e403981eb049e0d3c07980ad08020fcc1e483f90cca0e845c28d9320c609861e38261151e0f1c00c83c5017e03048d981831202239c2acc45f11e509866e9843f04c234521a7c07303d603cc056840107e60f241e383f90032194c31a8e7f20ee3cb4179824f20c610f405f83a11ba634546c9826188660b44451424f8036143c0e4417987422e0a039c26100e60d3c73f907705e60cd442a824f068a215a039c34f04c205e403980ad08020fcc1e483c50bb6156472a85a90ada417c79286eb117e0d144564559815a156474545db8ab202b4745826100e6162c1e386550cea0bfc78c434f8ab2216413080ad069e2d1c745434f8ab2098442c81790732452c1a78b4711a10d3e1e388cb097a232422f88c7067318fc4e742618ab201cc0568261067239c2131c9170dba2452130c5590f7602b20bcc559015a05e442c86d1015a03cc2ac817910b2098432988530c6a1b8c149886b1706176a130c8590dd6219a127c65308020fcc1e483f90cf6418c38b41798ab201cc07980ad02f22d6419c824f04c2098a19cc40107e6159c2d24263974e099c1318cba82f302b42ac8179058a42d43d8867b060e3db431a8e8a82f32eac05680f300e6156419c83f315aa017480980f3015a0d3c33283a11b260fcc02d8eb902f2200468a434f913a221c1a782951b260b440978d14968f0cd473f4b458546221a56ac01907fe044219cc25306722d1456a887110fe404c3708883216a2d1c4374bab842201ca332c3a10746355a2acc07301e610041ff83f3078e19941968559076e0c1c17e838f07121a1478c85a496b310041f983f90b9615742d245598cca0cb403980f30ab20eda5a2c40107e6159c2d4455984220bf418380ad01e60e3c1dd83f90ab20f241e2840107e6418c18283c704a6016c75c923908b23c9c0c08b4490030b44453455988020fcc2d4850f0ace3c041f985588ccb20044358665015a2b8636f923910cd200640080f31e5d200600a8fa48ccb02b4434840107e61694372886717be2182039c0ad00e619944008331065a38fc4344801815a39c45ac87bb90b21b4637488688ccb01cc3dd8e4301e6375c5d78bb1015a10041f983c907f2006483183a10bc2389c2e386751dea40bc3688859113a231c199866510111b4600c832d065e215442e88010ccb02fc78b45bd8dce2402039c073015a390c0798dd7175e2ec41d083f907e60f2420090631e2216f446885e11d16389c33a88cb172e1b4481784bd118e174622f88c88b7b03cc114c3ff003208a41db40738f76390c0798dd7015a10041f986650b56169473885bd06062eac03945bd81e60eda130c01515c101ce432801507f20e2c1c7838d10a621ac2e880730b7a098271fc6e510cd1eee1e483c51e3614f40f288531c8603cc00a83f90f7601bc6684e0585ee3aca6c8c3c9078a233c78d88589a130f241e289071e36218a5eec4bd08a92ece4878551120d2e5e20083c907f20f145cb4bab837e086a5acc3350cc928ee32a85db8cea3db204dc09b1a11156602e8339976630e411e8c28849f2d6444340f78c6e1462079c28501ee03cc13583c5079214e4056840107e60fe42ed83390b5241942d2824d049e156451d85451b22152c77589089477089c71381611c2a313c09385b91cde066a2acc40107e60a1407b80f304d60ce42d485a5015a0f241e28539120e15642ef8e268ab336442a88eeb121d0ce620083f3015a03dc07983390b560bb42ed83c7239a38142ac45db9762176c5dd455981ee02b4079833905da156400d87d913c73c4c0e2455988020fcc05680f701e6) (q (ReplayFast.packedGroup 6 0x5414f92d50f760aac286429f81e624141d381c306620a7c8b18a9e853f070c20083f307f20f1414f82a70b963bcc2d281c3053e0aac56a825a853f0a7c0e190770d450a7e0e180f307fe006491085db216a0a7c07981c32442176c85a83548bb7220c1b188b08387070c253c6e501590d9e0c286dc86ab0d5440f835710dd0d561b3835510490a7e0bb81108387031446880ad038603cc48b80ad0dba0db20e1c18506d903ce05680f303850a7610e88be851b10041ff8307071226fa131c3c70f7108563a5828c83871b7c36d891481e702b407981c301d2098c83b829d115e18cc7588bdf042a238a14ec6db01590856222855f0429098e36d88ee842b01cc05686db121622bc4348911062a06942db87cb0f7e10d43b182d483871b6c48140f3818a03cc05640c5815a03143568ed6818b0e7405680c51ce1046e00a804c818b176c48c80ad07920f1c1e2811b1e2618dc77988691dba24440e1831b053e074c460864f0a9a2e3c93282bd06ea23e440b80c5215d046e2ed80ad1216070c07488ef0c5e238c61884450a86157c434907712220c6c14f81d3115e138c0d281f30a0a2e0c3a240e9878e0064523863915e603a4195826081d30f1c24e8b468137191c2214073815a01cc04d8ed7013601cc07480ad11aa03ce36d88d2813721d407986350ca6026c08983ff07e600649c182f31f2a3db2039c11b01e6026c089801900e6030452380ba80e703a4131821511a603cc04d811300e602b414e898084c703cc04d811300e60ffc1f986350cea28ec35082f3270508561318214853b0ffc1f983c7095a18e4220426386c2026a10ac09b02360d6c45741c38dd2240a08dd07701e7006404d811307fe043c04d811301d201cc0568019053a129c08d82630cf603cc8d280c1042a070a08dc0ad01d20a74253809b022601cc00c88d111aa1b64469867b01e6469444e80c10235129e30a88ca853b03a405683c9078e3b7437384a7053a232a253c09b022601cc1ff83f30c7e129c35346e78136044c36ec3ff0032043c36e810a84c7098c37386e1123120ae31f83c70879046e08d86a68da3117c404920f1191046e074809b02260fcc465849b118e02743688cfd0236016c60146d180320ffc08583c7078a05f48ea84591019085605683c70dc2085431f8440842b01cc353809b022602b41ff83f3094e08541d1835b069233f4458889b09a63bba10ac11307fe006441588f1013a22c20e1c35b115903ce3208f38813703cc05686eb0386026c10a86d109422402368c1c30da127c673880ac93c70f2493a41c381e6026c10a8073015a070c2508b75049f1b8c48241c3849e03cc05690770d461ba40e146a38036278c0e5424f849e488412780f30136085403980ad0da212843208efb0c29093e07480ad049e39c412780f30136085405684a11cad185648286e11201093e1278635042a026c25080f300e627c430a86a293e318d43298f6d0cf6229c2f2c3451171093e12789f1115e238c2f2844510d11796079831300e602b40d28da90bca05842af8911053e17547e645e58bca02b24f8c0f30bb71ba4056443b86ba2152127c0f3013608540748073015a10ec73889f1049d10ee1e484a1268a23f2127c6e9121503ce0748073015a0f24079843b0a36145c31e824e887703a446680f3013608540748073015a176c4698e710b2236a421d8859034a488444e443b81d210ea079cbab01d203cc0568e71175e41dc5d34baf803648a25d5c09b042a03a42ed40f38136085407480f30bb7128446540f381d201cc05683c9002a39c4789863724ca03cc28a409b81d201cc04d85db0d4e234a5d3c0ad0036093c462856b0391026e03980ad1302026a5c7c3c7078a2f7204dc0730d4e026c3684b85879206840d188af1216191428d46d1815a03a4738429981a2130c0b2409b90ea0a640e19221038622bc18986d101351d862b588e2813722bc03989f1121618c40568869034a36a46d1809b066e291c477866b0866238c16a855f0ec224445c1c7bd0baa1f2a04dc3c701362d1e31c843c8137205c00c88ef171e026a4f8c3c913e1070e05683c9078e2d1c0e18637115e3b5c5accedd193d2d1e00d907703921b4622288e2853321d4039801b11021b445a3890b0396071c3ec820d0532164c6ec4b4780363c4c83b81c493e318dc28d46d190ea220403986d090eb01cc35346d187e6017436842eb8792145428d85672081085617582148bb701cc4c080ac813305ac031809885d703a441380ad07fe006417585db10661b8441688371057398c08545db905a03a441382eb0b0e1ffc24d882907fe0fcc1e383c527060be422c846110550bae05683ff07e60f1c00c8835095a1b9c4198a4720ee18e4130c0bb0881085603980ad0d4e260441a40e9842a03a4102c18500320ffc13040e981d201cc05686a7040903a64f8821501d204dc51f81390bb601cc05682eb10e927c610a80e9030201cc056836d0d4e128c332c901101e119447345db80e62dd419883f3015a0ffc57984a5040b260448140e9842a01cc056840107f20064102887514e627c4161832501d202f484e8f6d0bb619d4579836c8bb71994056807307e60fe443a8a0b13e20c941db8019040a0854074908d041a3ae4200801b078a171c2e685db1de60a9c0e349f1815a01cc1f98875040a) (ReplayFast.packedGroup 6 0x22fc1a9c1f91df210a21a7c1d3069622f2195c8d1119e0c8c21481d31e050bc63f38749085207e40e9890e850700540268285023601dc0fa828d056a0bc4379865304d60f241e3865f0c3a10041ff8685072219b42a183f3002a0fe41e285650abe01a402485a50b8e0a0c9078309039e0cac46788c911aa23342db86290b222c845e384491c610cae15b80770de60cac1bd8379109e03ec1b0883686570a1403b86d707e6006c00a801922da059c0b7862b2722441c476825b0b22072479a882e85e30f2408d807703ea197c1e387051dba0cac1e4811b00ee07d432f83c71dba22cc00a8ad306a20bc444e432b80ee197c00a834b06ba0d8444d882505e3488479a8fc6857b42d4381428d83ea046c20083f3002a01241468859069e0af481982f0857b0d3c1468859023607d4430801500920cac15e434f82360a3442c836110390af603b80150092483c42f818317c60af442e86f308be219a195c3f31d56016c178cac508750a36430801503ea012408d80770a860ecc37f86f710ce21ac14682bd00ee1b5c1f98eab00b6017456282a710aa214c84b87f51e6d0af603480150a860134315840107f21c5c14f85910bae218c15ccfc5134d0a3608d886100ee1bdc435806903ea00542a1804d076618ac20083f307f243a42d2855b10ca171c2db89a6834721541ae885882d31a4460d414380f2333207bc3c901ed046e434816912160a3408d81430aa605820a1c11b02d2242c0a1891510d2069491188ae8237150c1468169121621a420083f30236220402e85ad0346164c6d48d411865046e14681691216050c48a8869023606941a7411b851a05a44858143122a21a408d834f050a0ae43a287470f7a1e8431883c9078e157c48886b51c9e1f2c44b85d50b6e0a9c056891911a6197c5ac42b98a8605e2146c143122a006c0b481c90c760cac96282e1051a199c2a1865307e63aac200801507f20af448c82b911c6157c48885c70b6e0054934862b134d0af63798902851b050c48a801b02d2488c0e4426f802a0fe412f85b900de389c38a8c7682d3050c48a840107e60f2431b8169171608562d5851482d305a40a18915002a159473541698286245431b83c9002a14642b2804c828721a41428323028605a436b8215112e074415a82b10aae0ebc88288af1e06344a10ac16910d20c8c32d828507920f142ab8215054e1c0c72a891103a63c0c43485570dae0c8c00a865d212e189445788ef04c6012210ac8690aae05a436b814306460a1420083f3079222042d5821504de26f430f8b5484df05a443483f3080216ac44082150aae1b5c1918285208209bc477862516a909be00a82631f8d05a60a1865b07920f1c05680c501e6234c48c838f02d20a9c1b68f0f110209bc820864522aa3b7441a8353118109be20083c9199226f475d864311f2117c4774215833e2e120b4c89701e6246414690ed11820df415e80c511a60e3c369886903a202b4191864b0cb60db48d184bd0aae213447c80cd042a0bc20a1c8690646192c32d8285121615542f0889703a2185405680c5051a03cc4698919071e1b4c87684b111820af41be836d234612f442688f900c60334231873105e2117c40b87390e9623bc0a1826f17c6098c0b481a51235185643485e1112e074448585550c291786434890b0aaa196c14283c9078a178436b92470fd61f4c31781cf03a624442a08e550b621c0c2fb82a70b262202317c90b10d2196c2aa85e10c2b1b5c92387eb0e960c8c14281f88bc3242c43483c900360f1406280f311a624641538e550ada22040e3897c82a700940a9449993f61262248c12509210bae31b82ea870717d44ab424986660922032c38300c9176e01b899e8ba30d7c506456f8dc62a8a13ac6fd2461080613a82008ac318d44fa450d871e4c7203bc68700ed14168d586c2808b011465944e3804e1d520a9c24502a506be01481ae807700ec7bc44a78ade3ee224ecb7f166912265bf8f76851b01dc00a80c511a610041f9801b07f20f1414685ab0b4a0a9c2e588e321263b92146c0770912225c00a8fad051a031446980f3123201cc1c780ad0bd61c5424e87bb030a1b2224ecbf711da018c610817f1099122600a8fad00ee0a3406288d301e62464039828504d6195405683f3054e01742f5871511da30840c3939c851b01dc48141a787920f142b0417d834a243203bc4a7015a069c0be80f3051a0e3c03b83b9216a0c9445f835111590d5600a83f9065e4a7a14fc00f246d0a363728916834f05f4198807701e60ee41c7838920ee22c41a888c2819f033c4318855034e21420e1c1d103a6224a0bec9f1018a05f444e862d015a231461884450aca150c2af8859119a233c18a81a503a6164427185050bc2419a0bec0f3018a23541e483c720ee232c0be81c31dba2b4a0e1c0c500ee41dc465817d07fe0fcc32386aa82fb031407988d50136231c468809d971e174204dc3c70172127404d4077818a0a3446580f3018a0a3446a81c3171e232403b80e9118e060c14f4077851a03140e180e9118e03cc46a8b8f119201cc1ff83f3002a0fe400c8827095a12241aa90771d4605f444e80c10a8601b402d809d1916301c03b800f1a310d56463829f88c22022146c205038603cc14f82fd071e0e2414688c30c760d44458429f853e070c19883b6853f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8446cf4099823610041fc80990b9a04cc14c80f7054a225c488890b12320a542dd85450ec237fa152c40107e60a6407b85a507f202642e6813302360a941b384c312262264290890c8987046c1fc840101321734099829901ee0fcc2d282a506ce130c2dd8e030b223fd42b588dc8987224c44885b709850a9620080f307f2173437f82a5111d0a6604c80f305321c0a290c5b909871644701445580f6358a14cc0990e02046c14c838908a912f60318cc688ab0cb42aa4299865a081610283b480eb331c6b18075188903de2b380f6813302641ca801907fe0e6c088409988020f241fc83c5053201dc04c86f708aa172c0ee853d08bb158c46d4455853201dc04c86f7111e04cc152c3f9002a01bc08d83f3052a23fc2dc8cc700f201ec0318c451ac621140bb805a82670f241e2861881330a641fc801500de046c1e28367054a148404c8455026635640318841097a357422e90e0897b130c465445582360b1c03b8455118a195400a8019078a0fac3108fbb008e130c25e80e088ab0f1430a83c7078a1154464844b0c5b01ec66040998a420d9c15283f9002a01bc08d80990c5e05c432a82c707f20054037840100f618b42e58cc70c62011c2dc88de8c6316e4409462d879200541e2862c8c5f0b1c32a83f9002a01bc20083c9078a04cc1338d630b9618b60ee853d0ac6482c421462b83ba188e2b1853c8c2b01ec65e452186ce0a941fc801500de046c1e288870c2a35640b5862b0a4118564438367054a0a6403b811b0c461852315c83b0986223a311c8890c421bcc25e8895111a118c02388048c430f14384856b07d518561fc801500de0f1c1e285211aba112c22a888c8a4305c40b58805250e20ea1b3c29516890a9614c80770d5a0fe400a806f02360f1c1e2836709aa135c22a8521194e3a1c30a8079187e274c850846d054918565f58cc1197e49e4236844b25161dfa290c3c507e614821b3c11b07f20054037829900ee195420083f3078a1c240d385cb06ce148665e80791cda30ea1b3c0770e12069c47f811b08020fcc1b380f70b4a178429085e71c0517867fa8dfc86cf0b1c2b589e6854b22340318d3485330fe400a806f112e0a541b380c511a60ddc14c81670dae0f1447189030de60fac48a85430ad20a9214cc8d3052a046c1e28099109a0a646ac8903171e130c47c844b1ab90a660b888170532240a1b3c367077b1bdc4814367865a0fe408d840107e602b41de8367122a069c78985cb0b4a0e0a1b3c0ad0cb60d9c1b645d59196223c04c8844889323cc22488e68967203c25988f289970ffc1e383f9078a115422c80dd099516b60ec91bc88bb0f1c1e280dd08b915561ff8019022224cc08744c58c5a188445644b388c62402224c461101d05ee0bd89a30d1510ee1f98b1b00b510a6407817111950e1e735825c86fb392c13e435380de04747c542a5863e0e943bc87e70cba1884311890a818b031403b88d281e701dc0798918853f0d744684215921623341ae88a881ef10041f983c901ee18dc0df821484df22ac1ae88ce8237046c13783c50792150c78d820b1fce150c46f854b0a8a238407b88dc84df046c10b840107e60a7c2d2811b03d60f2400a83f9078a3c6c1be822705560a9403785cb04de38941a98ced1c823aac0b0802904ce06545788897110e1d4c1ae873e84df0fe420083c50792046c78d837d054a172c00a806f05560a7c1f985a5070e242c48388cd112216e46778063108e09bc1f9805b01f60d2c45d4387878a0f2408d8f1b07e6164448888970b72389c1378eab0fed0df614f840107e6169402e835306ab0d54400888086ab16542c9890a86a731d403487151c490a7e08d840107e60f241fc83c5053e1b5c062807701e6234c48c82ab05520e3c2d583531e3614542e586010d9d0d4e20083f9041a157466489da857324e4038807f17e90a7e15c811b07920f147618355053e2e2c30f83eb078a0f2478d88e106a6237a14fc40107e616ac14f4355842e046a1a9c28505560a944628889063e16e432e8a890bed0ae608d82170b160a7e1058516851b16c48a9428381a24ad208dca45023601dc14183b3051a07d42a186d7050a0ffc1fc920f053e194c37f86f5098a09ac1aa82b9120a23cc4228387096619343fd874900ee1bfc1428179033e4884453831506c607e443c81d1054e223a15cc0d115810a7e15c8901050a046c0fa854300ee0a3415c870105061954135835506a607440e9888f023601dc14183b303ea150c20083f307920f141538e5500ba16ac43e87170b2a0a7a15cc11b03ea0a34141806900ee0ecc2a18015009a18ac37b83af050a10041f9801b05724a740688ed9220e134438b81f70d220a7c2d285ab0ab60a9c0f484288573046c0fa828d050601dc37b920f0a861b5c14282b90612073c021835311ee245c42588ad0ca219bc066838709660aec18a91c68573046c0fa828d050601a403b83b30a860054026862b0dee0a1420083f307f20df438b8429054e16ac14f85950b22175c15c887a885310041e483f9078a17342a081c306a6269c44a85b9121d0df608d828300ee0ecc90783ff07f21bdc2678f8309b50d4e191835286c316e4489434f833e162c28d432b86ba0d2c44d4283850607d408d8077078a0f2415a87031caa0a342a18285065642d418d834b069e) (ReplayFast.packedGroup 6 0x90e2c888ee83eb0f1c48488f50532117c3dc88e8839f231c0b788288387202c0b888c6834701dc04c81a300ee0c9408d83b5060a010c12141a788020fcc2d291050b55068e00a804901da010a0bfc9791bb103ce03b8099023610041f980f7064a0a8414d832b10a244141c583b50b4a0fcc736825880ef01dc150809900ee0d540bf8365063a0d4407b811b080200541fc885706560e24079417f85422152079d0b501f601b42bf8ad704f901de04c811b002a01dc434885501e60d941a8845881e702640d1807782fe03cc48a88ad053e05fc07981f5034e23842ad890f122a01dc36b88ad062a150c04c811b080200541fc83c50386245c2e3866f0b6e379c17887fb00921ac4907844b11ed070e0bf80f3122a01dc37b890081e707d42a1811b02fe069c079836d098a49143f5874b0646026400a81f903a6070c026855b04dd070e0fa85430646046c0bf81a701e60db426292450fd61d2c0fc81cf0a021f8c79580ad013210041fc86f7051a156c2e382f303850a3617781cf078a239414684a68a4302ac663450183ea046c0bf81a701e60db42628543248a1fac3a58323013200540fc8d2703a623fa1b6c11b02fe07d40d380f30646150c45788e31a26156c3f589110e9624b2079c6d71ce20db403b80f3071e2e3c47c850108c6205a280c1871ced116640e885707122c6c024443b815630e21bec02321a1069e04c811b08020fcc00d85a50392069a1aac099054221a2195c2a1052a214a18ec2a110390c0609f8dc68347068c43442a59b6221942ab890e8487026452241f5813207d210ac3c90a323ad428a417f813205fc102c637002a013402485651d4105fe04c811b08020fcc00d85a5039205fc0d3c1a704ba0d540678d9c834f046c04c801b039210041f985a525ad05fe04c801b039210041f985a50236095404c801b039210041f985a500ba0d540678081186505ee200801507f200641e28ad71542171a07bc2a10546216204cc11b013207640bf817b034e090c10a838b01ee06fc2c8801511520d941a88501117603ec2bf40f7813208541c5832d02f605fc03b811b06aa03dc15282050e010a9603b86f70b2a21e210ac1a702f605fc152859504290a96121817b02fe06fc15242f3802a0fe41be424385e6069c0bd858b02fe02640ec811b08020f2400a83f9060209741aa89bd01ee145c2b485ff0432012c345806d04860e2c73483b484870f24200858b04ba0d544de85ff00ee1c0c12183991cd1090e2c5825d042a090c123888a860305ec2c5811b25b90bce0d3817b0b1605fc04c81d902360f2416282f30c0e086c28d835504ba0c741f9805b05fa0bcc18083c7002a0f141da843b030a012c22c856b0965069e0bd81a70655140600d801500321644417432b88020f241aa81c10c8a26f20d3c17b0b16046c1f981bd0f3a441c12e417b88020fcc0bd85a50b56069c1939104834f0fcc200817b02fe01dc0d385a501ee0caa1dec3c9078e0b0c553417b82f6069c0bf8077066a0c9c195c703216a0c7210ac87106ba21b20bdc17b0132076408d825504290c761958d22842b0fcc02e8214834f05ec0bf80770132076408d840107e60f241e3801507f20cb41c5821b034e0bfc10a805b00ba10ec49983b5009601b47a68eb9030a15ac2b49281087e1e743808a730d723e320d3c09903b2046c196821b071610041f980150b4a16ac2b4804b0876094a0bdc09903b2046c20083f302f606fc02e85ab034e0cb410ac521230d069e1f9840102f606fc2d5805d02fe01dc04c81d90236151c8c3820f063905ee0bf8077077a151c0bd840107e616940cf809903b2046c1fc85010a8a06f410a81a7066a2df418e8278842b01dc1e483c50e06395414082148a8f194c32a87028a0309f405585011c5515161f9801b00ba072c8c3832706390ef620083f30b4a02640ec811b065a0ef4940852181562ed418e43bd865a10041f985a50132076408d83f914e63c5418ec2ff002a0fe403680ab1e7a47dc6ec417b88020fcc2d28099023600541fc831d071610ec0bd806d230d05ee1c5843b05fe05ea18ec21107f2005417f8099063a194c345806d03b2046c13c8b9704f90c7617f817f00ee02640ec811b002a1c0c32a83990d1615fa10ac2150c5201dc36b831d119e234444e8e4f23622dc218ec31d077a0d7445643bd8c5201dc36b865d06ba1fac45587a51c9d0a961aa81bd0b22085214cc9091022118c47a4281976615142a5890882ff0264140817f0546234c196811b077a4c32140c09907f2100414081d9053105fe140809903b210041fc817f0533171c14c88e282ff238c1e283c901323954488811b058e0fe4200828114e616c47f385690ad6242c48a817f0dae0a941de88d2854b0c7c36687e30f7a151c1778ae702e205ac40b868b109905fe1cc80ad06da2e3c0bf429987920f14311417f83b2005400c80c516660cb40c3817f1dbd0a0604c811b08020fcc1e483c51ca6244414c85b712320e6414082a50b4a14062f184c3815642546ec42a5878a238c2b483ea853302641e483c51ca6244408d829901ee24542a584c3054a37fa261c2990132076408d829b0546220446981bf065a086c152c56911c50a6604c81d902360a6415191bd11a50a6604c83c9078a394c488890b0a8a10041f985a50236376c7018dff0a02)) (q (ReplayFast.packedGroup 6 0x189445140f386f60dd446140b9817203ca10ac055042a068a114c8ad06b221fa10ac6d700aa01dc31a8ee103e7093c46540bf82fa02fc0f98214843b16c42db8e53119d085602a807707920f1c00a88cb1202194c15182c70c3a19ec45c8345068e229c43c914f1e4a01220f9c0bf03e602b445b80550cb601dc51d870683e7196c0f940bf80ee190431a863f02fa006409e80bf03f7239c9078559120107ce02a81a39cae232a02ac05502fb01dc1ff80191fb105ee31a8a3a823701dc039c3c70671015603b83c7003205ec0f98285023609ac02a84a104ea01cc6b281a322aa46d454780be80ab07cc142811b04d605ec03b8055002a239c251817d0d4e35940d18f050771046e03b8055078e046a0f9c17b00ee01541e383bb02371bf408d88e6834710041ff83f307920fe41838389071a418c928417d816a05f20bdc17b00ed05f631f80f282f706040c283c72472199408dc63f094610f2079c3c70946110a062c0eb0085015603b923900a901ce03b86fd030a128413a8d6502790156039854300aa0a8403b80c50dfa09ac08d80f302f622b418a817d0342068c40a41a1862e1d940bc417d87920f1418183730716282c1c6838f112a150442581d1051a018c3ac81f282f7015403b80c503d610bc00a817b060a010c024417b9e0e1bf400c91551d2a061c05e40f380ee031437e80ad0dbe1bf4079838f22c2068c406411b8dfa02b41e4819f247a046c0bd863d0a3628ec2cf81fb03423c0208dc19f079222b40d281a1121221fc31e8b6280e701541508077018a1bf413580ad0ac201cc0cf923d023618f40bd88ad034a24220bdc19f247a1bf405686df02f645840be81a508be23d20bec45f114905ee0be81fa8237067c1e48a3b0a3207ec0d2822880e701dc02a81eb0542031437e826b0ac205dc056811b00e505de1e483c7054a16f432b80750c7a3b9a039c0770dfa158413580ad07e605844b28a3b122e05ec03a89370b6e37fc7558c7700ee28ec0bd8bd90dfa01cc00a83f90012003c720811d05d22bb474a8e44823707ac2ab86df02c2259451d80f388ca206422f920f11f5031602a82a100ee09ac10a80f30aae0c8c312811b02ee2d5403b8055054209ac10a80f30236087403a81770c4a0f240cf923d25520a840628907034a22aa10ec05501e6189403b82a104d6085408d817712921fac3e9874b0fc63cac191855703d60f24482821d045e09bc14588ff03a616dc0f9834f0bed0a2e1e28b3911b509be20083f90b8e156c46d422f87920f1c1e289c90ada1874336867b130622e444783812482394a10ec05501e6189403b82a104d6085408d81770646155c31e864111fa229c102c1a516a905de36f89048237155c0f5842f078e28ec31e864112ca23f445381a511b605842b6866508be2ddc47940f3842a240203ac3c9078a05ec29c405588020f241fc83c501e61b5c08d805500ea0aa42e582171e3501d65058f6480ab1b5c03b850d0266081411785ad1db60a3421786d7040a08bc32d83f300aa016c79383bb0302199202ac3f9002a097c037865b026601dc28680551e0209642cf828104a608446ff807d19dd01561458cc7188a01d45eb806300aa087441f8177104908be32d80770a1a0aac1548f0117ae3b6c10e86df1185081603b83f3040a0aac02e826f17ae0aa4099850d045e225444c88931dd616dc1068254845f04cc286822f051b16ec1b0426f90fe3bac2b58872845f0954106822e84ab08dc1188c34845f158414e4215a47201da102c13300ee1434196801507f24c341db806f071a48e44878917112a212c2db82950979046e430811b10d60e3c07986d7002a01240d1c1872369046e0798ae100ed03ce03b80ad0dfa03cc4308077015a1bf422e80ad02360eac03b8217065a1ec42aa411b80ee02b437883f90802171c10b811b0422068c57d830705fa07d64a78254834701dc37e83f300ba268c8ca894f045e21e208dc01507f20d4a079c077015a1bf437d86f107e60f2400a83f9078a05ec29c80f307660ea44308afb0552017403782b904160a041768b4881e701dc05686fb0de200541e280f307620eac57f83c5079205ec29c80ad02360a040d1900b0bc1068e03b858b03460bfc4a741a386162e5410d80811d6a2b7a08dc077079218f428a82150a32046c4a781a3034f465c5838079158d068e00a83f91f1601ba08dc49d232903ce1e283c900ee1bc40bd85390df60f1c07982a505020cb431e8515042a146434989a3239a0bf41da40f3802a0fe44ba811d076a3d9c1968a44818b0c8c0e9854f0e9a07e204cc45f118d01de07980770132046c1f983c7002a01243dc80c5034637640bf805b01c60b2c08980b31a3e10d427141a38132005402480770652069a062c099002a03149078048818b162c0d180c50a8e03cc03b82c30132046c1e483c7002a081438181f50c8a278c1de8edd0d7a1ae402680490ab60ca42c583ff0036005400c84c304fa07a418780d10221081603b92230a86068c06280f30132005402682050abe09bc43488d31216244418d81d3120607e4379874512321ef42db87ca84df0264102807724460054026855f0586068c062854707920f1c31d861d0cda150c07986d70b22218c46689070636074c47e81f90de61d144868f2b06f6090e2db86b283eb07d4121859110ed) (q (ReplayFast.packedGroup 6 0x1b5c05c80bf019e1fec3f3854b212d033e03a809906f60c7c03b801907f21004377801b0a3e171c36b83f30b6e152c35986b7212e17ec25887e30fda0d6c13587bd0e2614941d281d303aa059c0b8816b00fe033c02d87ff103a206c4108aeb0d15033e00c80770942136a05fc09900ea0c7c00d801900ee1bbc36b889b0a9602fc12485f90cba1fb438983a502de05ac41180fb107902fe18f87fb0ffa1f9c389865d074a18940b781711146208c5f18806817302641bd80750036006436b8673068a08a418f87fb0ffa1f9c3898345074a0d240b8854b1046201c32e8be3045d01d604c801900ee1be403a88ad0346026400c80770df201d445683130dde245c1bd801b0b6e0a8c36b83c9078e0b1433d905f112a075405c861d0c7a242435a87c30e261d7c1d2807b04d101d600c80770dde1be448b801b0b6e026415186d707920f1c161864100ea22fc33d861d01730c1c1a1407586f619cc35987fd0e26033c18d88671e4a0d1c43f401b8132006403b86ef0df21b5c1e483c50036245c48782a306f601d405f866d0cf622fc1a288e1115a158c433831b0172033e1d2834902e220cc8a78814817f006403b86f90036243c32b83c9078e02fc45682c30c82187205fc01900ee1be400d890f0cae02641e483c7068a22fc162861d20be006c00c80770df218f448480990546243c377891700aa10041fc85cd112a04cc2dd8965056a219c0d28d9e81731dd4795922f0d66311c44a401b8132006403b86ef0dae02e40bd80bf039e07cc0fd801b116221541bd80cf1152491c57387e302de05ac7958823107a092407d86731135033e00a8d268037195c0fd81f301320c7c03b86d707920f1c3138345003618f4135894f0c3a146c33d819f16aa215a00dc6d7212e1f943b181fb039e07cc04c801900ee01541f9801b039207d402e82b7019e47246c98c2706b20d6c5c4881f0942365a0fac1f301321b5c1a28627063e01dc0fa905f10ae081445d41f58036072432b807700aa0ad416381f483f7073c00c80770dde10041fc81330ac6173404c807720be227c1a288b483e70a8c04c41cf81320a8c00c80770dde026432b864107920f1c161861d0cf603cc18f86d703e61f8c3f68f2b0e260e9432b864107920f1c161861d0cf603cc33683c502de05c40b581cf229e20644c186b3188e20120e7c66d106e1ffc40d89830652034433c88208137026c13187fe8387015403b81cf229e070a0f9c0770cae19041e483c70586187434a8099063e1b5c00a86cd0cba189475688e90ab6157402640bf8172026418f801900ee1bbc36b891305460dec05f88ab03e60e943bc87e70cba189403988ea82f702e404c831f003201dc37786d700ea244c151837b017e22ac320817b0fda1c4c1d281f382de05c4418914f102505ee36b83c90d9a197448386250a2a23ac34e882a817f0c7c84b87ed06b60d143898831117a0e9407d816b109102e604c801900ee1bbc1e485430aa2155c03a8d0910ca18f428a85190b3e070443e83591155026602a86d700ee006437788d501321be4468817b07920f1c05f861d0d2a02e423286d0817f015400c80770dde235437c88d10dae18f432088cd113a2dc43f187bd1e5602fc45981f3119e1ad482f888683e71b5c02a801900ee1be44688641113a18f446683190aa2187c0f980f7040a21620f9c07700321bbc02a86d711aa1be44688641113a18f44668b710fc63cac05f88b308020fe4099905f0b9905ee16182c5113a22cc18c8627017e1fec3f389490cba150c2a58d90817f19cc1c083c9078a260c359821d110d026602a801900ee1bbc46a840107f2195c53988cf0b6e2eec04c8bcd00aa01dc21880b99056231a04cc055003201dc32c88c90df2234424d8098803301544658019074209ac0bd4019817201dc1e483c7015a1a6c34a80bf03e6187400c84a3114e0d6c4164019815a006432981fa8033006412786592549093e03b80b90d2a1a6c1e483c70c3a07ce151826a803302fc05c80770d360f1c00c84a304c102fe03b80b90d2a1a6c1e483c70586187432c82fb0ca6484425983ff07e6453c78540b980ee0fcc05c805b017e0b0c320914f147607ca0bec6750c6a411205fc0551196229c2f2817d015a02fc03b80550cf6093c7b8417d80ee02e436b86a702f643a40be424f80aa0e54588421583b20bca0d1c345117d02fe05c90e902fa085205cc077017e0a14135817b015a015410a81a31ee219ec05c4249916208a61e483c513061acc44285b10b6e394c45541f3899620ac22440b980ee0a14135817b015a01543838635119622e41a288a7069220b48a780b9099611220d1c0bf050a09ac0bd80ad00aa01dc00a83f90dda28ec31e86410346240445388fd063e2dc43f187ed0f7a1c4c1a288b920be01bc15a888f05221ad40b3842911fe09242ea41a380aa232a0bdc05500ee07cc0bd81a2842b015403b91ab129d02fe02a88cb00aa085405691ab00ee02fc4a7817d85460b1a05fc25900aa085405680bf02fa01dc15182c70452190451d8707025228fa114c2a300aa085405691ab00ee0b1c4a780bf02ce05f400d8b3d045218d41758b5f039609bc43742298546015405691ab00ee0b1c59e894f00361c1c51d863d039608a4137887b049e0de4573426f86b215242c988a8849f21bc07d8838845f) (ReplayFast.packedGroup 6 0x351c348825919fa175c0f98579046208520f9cd4709e613fc2738cfd0af235a434883c3087e17ac7308ba11ae2085c0928691169a2d44238846f08da1e8c6b587f90866124c35887a70d7e26dc3c581f284b304bc13a910684af08bc12b85d304b2044c092805b19f209d61fa8fe121860d0c3098601087a3e8486d92aa84b3095c2e9869104b233e4137c43704d345f48264259825e441c04783f51fb2043c7f083431d5a10c44b742578ba6352a117cf83049243a46b7824921d235f45b283c302ba22dc12b820b1d5640b412583f107ea0fdc089812f1a0a10dc826877f0f0a1c8c3c58e8f095e0f5c9d4851f088e363c1178d8d04ce1d6c8f880671b06361c09f84cf1b7e1bdc3f0422f8b96171c15b8b7d04da42d41d7822f1d6d095e12490e916c2057401683c31aa200a4118819504ae016c1f883f507ee0964682904d05a21e1c3bf8e890e821c3c3c5870b0a0606a47ff84af07ae021c2108d8d0a3e043c5e38b7d0cda0d0a12cd0e9005a3af4861813f067642d46f98dfb228a363212bc195046200a45b0802d0786044c0978d05209a0b443c3877f1d121d04387878b0e16140c0d48fff095e0f5c2108bc708e2090a0f3c02904850576124815d21d2328c12b84091d56079a12bcc9d21d2328c3488c9903ce08e42bc824b2606179c6408ca1086e009c79181fa849309240ae8d5900fa326a124c15d049201f46ab82571f060962131c77f254509664a2824900fa355c348825919f6098621b904d024a45f212ccd57116e00545a585d31a8a04bc883808f00b20fd414b80a9218644ec7f0815906863f4c7fd8ee884af01f46b081e904ae3e0c4a2425780fa0654205805d044e016c089802916ba33ec21b904d05a2138c3c3877f1d121d04387878b09f613d40d48fff095e0c840e985251daa24b2124cc990492328c2f68c96849f4b1c80742499f06102c02d8113128a005475a8c950052102c64b85e3220e329464090a7086e43cc4a141e783ce3252117c283201d07ce5e384ae8387177c2d5869d12990576034815d0386355c07e8b288387057407e80ab0bda35ba07ec01520b6102c70380fd00b505760ae858b015642520aec22f0816016c08981c303d2355c0148f830816356c0ae8d5d220e11b40f941c39f06070c2f1840b1ae235fc014805b02263e4c8838d8514d6341a0e1ceb50385090e218917a845f2ca46b742299f26357210ec42b239908563a18b80840b1ea4399800283f7083415b861b01ee3c1c4f541f58bce05820d0c0150b02102c7038419172206841168529135e41447ad89f683e73fbc67d415d882e05720f4cd611d6a35120f3c5d3193107862c08419160a29cc29481a083bb08c45c0417782ee3e6a0eac475227d073e0558d6e8387354c2f18d448347049c7e441a1802a160420c84070fb641920bdc69320a505de20c8581179e09cc126820d0b9a0abc33a86f11de905be15f82c10e1504ce18983a4823707742ae8ef081f7100c54a40f78c8e3bda079c6431f4d03a61688a2881b737540558cc08153005404790c302163f840b2849701a2036c84e82df0175028e0518dd3086a3462051c43108663452001c0a90006028a067c40704ad033619381c1176d02fe040807f14ea355a05ccc17182a01f45948be6815b00540f081e70039007e00f935a813b0f0c2368fde813700d40f4409980f232f203bc0691ba101d62ab8d3880e707642e5405585f23e3a00dc2fb060e0eda00ccfbb0ae1005600a80730a86006c056805500ee0f241e285f11d1609ac51d81770c7a3c6c140401580e6150c00d801900ee00542c38c31009501ce039801b0032015403b809b01722274466809901d2161c4638809118a111407b807510b1026602a80b9003602b400c8e8b11a2026404e88c68173026c039801b015a006403b86eb054609ac05c8e63147618d4456884b05760c4c1bc88e1171e23dc32880cd017e033c48780f3112a417c0d140f383aa16e477e40cf87920f1431540bf803602b43758077003201cc04d80b91cc60a8c1358a3b0c6a212c48488ad07f20054036805507920f144b28867034a05842b68e55112a0ad40318ca881730a8c00d80ad0dc6006402a80771d16243445880e90b0e23c44728819088a01d4435409b803602b400c805500ee005431e809b04d628ec74585871e26012204dc0770c7a01541e480f705460a6c43881bf16c5026608d801880eb06940d0407380ee19041618a3b003602b400c805523263a2a00dc07700321be400d80b90c82033c0f982c3013201d418f83f908021bbc28f85c70dae0f241e3807306f602fc1d2816f02e2026c0e186250cba1f8c3f58f2b0fa616dc35985f70cda01fc30e8aeb0b163e0c35440cf8a3e0f242a18db10502070428c40bf8eea3cac3bc87e701320dec03a831f00361b5c32e85f9048501ce05c809900ea0c7c00c80770dde1b5c15180bf00e61fb438983a502de05c441b914f103101ce03a801b003201dc377854b01320c7c36b865d0c4a01cc47840bf80ee026400c86ef06ee03cc82f8898817301d400d8099003201dc37786d7017222c42a582a3068a230c05f8379109e03ec1ad8836817f425c3f68713068a230c18f83a506b605ac41b80fb109d02e603b80190172015407b828507f21004377801b0a3e171c10a8366817302641bd80750036)))) (q (q (ReplayFast.packedGroup 6 0x429a022c01500890aee00a90be855700542e042a5802a3d0a14ec0150ced09a600a914684a700548604229802a3a0a111c0151cb105a600a8404818f0054492401d802a0072045c6c70d0901c635f84da801301c404581690012031a0b4c58b017d022e0ae80710116179c60f408b82ba01c460b808b035608a411c85790416162c5948be7078622dc2f58c2502d2088c5fe92a30efe1e2c3b483d712e611ac223913f1839088e55f93570446097c14e90b52189088e129822282d3305c2c58b2917ce022c114820b035615e42f58c25005a2afc1e188b7183610340b4809d0862307489b846b054a2ff45b68268854b005474185890d7e1054047829d04be09c41a190c117c2044c09f84930e52019a14ec2b50b920ea41d7852f2732403a129c7530e1e1e3c393897300ce44a460e4229982e174c60941ab8bae308a045c58b017101c60ae8071182e031c14040718116057403881ab053200541268069041608a403c82b1056e2bf411b827104a6101c584847b1722417473c83b9092e1a5c5eb82c90221094e03489ee845335042a1820b00d2093403c8ca51b9e00ac7cf8feb09de1e343c08f54835702fc00a81ab0452101c13a847b1c0d08a6114808119f6356c11b8b88845322dc4d182751e9600c420c9358835706ac0408fcf19f506ae0d582750102358c11485dd12d108a600a84070a1e177c4a6905107fa44ca0d5c023078609d40408d631ab62c9c11440718116057461080710356093414e8c2304a64a0c5848c1f0bde3092129c1ab02ba01c40348be7041609345fe813d16da306c826877f0f1612bc28f8253183e24ec51f81c507d639d2129c24d0a1e094a14ec29d2506177460f429d80d22f9c105824d17fa04f460d904d0efe1e2c8f88c1f03b6094e7cd9073045f450c7ec41ab82ba01c455f88b704ea094c7a8822f17fa009c5b68c1b086e45ec7c9846d183901c603881aa84df307c2ee8c2280e30574105824d157e22dc03882b7056209c485983eb04b3082c126850f179e4444062900e80e301a461182490bba01c2124c20b00d2093428791310562149c739422fa0de0faa0d5c15d182a2afc45b82750062178c61184191e964d62045c15d035609240d5808b02ba08bc12c80691a822704090826e845f3084117801500d22f9c5fe82a5053a4a8a152cc1300d22f9c5fe8c2325460a7e3c3870f051b08c47ff422f982601a45f38bfd05a22db460d8437209a138c3bf878b07ae2db409e8c1317fa0b4421f895508c648844b641ab82ba0a04045815d035608bc0408cfb04af09149ae422f810235120d5c8b7182a2afc6108c13047a06ac13a8253039e0654117425384ae3052116d1d31f01073e00a84071c0e08b412991428357304c5fe82d1005208f409e8b6d183610dc82687870efe1e143a0878b0e6a029c00680071cfa3a240d483d9183e13bc0f5851f0ada0b8c21f8954811705740e782490116073c0d5828d04b10a660348714851b22dc0348d410a864a6c3c4872100f22bf40cd811308f62e6c7f083eb1b4e26e20d5c08b039e05746108c1300d200a45f381ab044e0a3414c8c22853b1dfc3c58b9112e6307214cc06917ce0a4460e89730f1a1e0498380ce852300545c8428d832a00b46f9813f173506ae0ae806917ce00b4014840715722af41e1828d184640f427783cf0f0e1dfc3a0870f0f1612bc1eb8231032a06ac744870b03d6074c16682d301921084158825f043e0cfc397428d802a05740348be7005a00a42038abf116e40d460f821705623a6c12f84ef045a0f3c3bf87230f16019c1eb89730bbe04fc2238c1d1ae6277c26884c68117073c0ae808b0493305c063c0691e39022e0ae81cf0492089c045825900f201a46a082831939022e113809707862af455c8c211826306c034802917ce00b40458c230b0210c41e687870efe1c3c3c58973095e307428f84150b96171c12f86bf150e35cc1f6868d237d022e0ca80290af6099c7ff8df316ae40343a9850309ea11c4237870d0bfa031c0454249839e092412c807900d23504145caf704df13ec122837c84b301a49c5424982ba073c0348be7182600a460d8231032a092460f82170562097c21883cd0f0e1dfc38787230f16087c0338973067604fc5f08c1c84934a6c9a0877f0a9a2f5210ac08104de356a0e7c15d04a6085413a81cf002a101c23d913302620ff43b785aa842b0574129821504920574118827504b20a02141c4fb179108be040822e8503305c0408d5684eb041c60a807d17cd09660ae80311f26136c137808104b2307420c844b00da43544f6426f94e2305212cc08104af178c61142498ece306a117ce7d183d08566a28081182505760ae8d67049243a46bb82151a923aac8168409022635d412b812f19fd08560ae824921d2174c6bb41f394f62e020aecf83045e09240ae81f3205a092c089812f042a35a467e8691047215e412c85970f923a3c219849284b333f410584ef039a3e7c7e3914f249210cc4f542158226082c10a8691047215e412c85970f8e1f140028e99272e43e212cc20b09de07347cf8fc7229e49243ef89ea84af1a4413742158416067c1e182851a0208e42bc80270bce1f7c21f92a3132a1e1c3bf878502f213343c587690e6a1d1c1eb8973083e125423984ef0ce2165a0f9c22f0492057487482571ad2) (ReplayFast.packedGroup 6 0x4ea41ba402f82ce01a487482850a8616c40078be9155e021401481950e5a08c43e08749005e2f9489a812903c22fcc23d8502805f00a416892a31d121e1c3bf87410f1606a43e583d9005e3b3c07381f885df05bc1e9858105de102c07e91831f06441c1148009010632ec65f8cc124da3212177c3d30b020c0420c92031f263d2c0188a7300da04740ab8405062e0bbc041807f187230f4600926d187d0c5e0188316880b101c23d82c4860305bc1e98e8709ce101421e8beb195232fc20e8c8501de44d48018301198110f6743840507a605bc2739195034e02048508be9087a146c8c4443d97d200a4077808f1e1a44d4094909d087a2fcc24185028a3708f4014843705a2413409287870f0a1d0439a80a7001a0a840d4440587a605bc2738e87232a069c2d8812d08f6176423f8beb080a008c2608503a3aa3c347f0842f1f760f347d8877f00564052273ca9d0106002223fc08108fd13060408ca904ae3c7a134c2a1014505be0b7850f04222d0c4e4826902de143c10889c9168614240308eb500fa0f4c03d80091d0e01e42c0836f016e428478f80a3024a41342658785187e3a3c3ea93a912990dbe203812d08f6139c2d240b781de3c340949003029202da134c24d044a44c4158838b04b105be13490e904d20f4c03d800900f205bc6148acb032a08c41b780ef011e04a40f08499200644e4800813f067614921b7cc2904620654565858b05fe00b41e18c0309820b441e58c4b1c7a04942658c4d09021f540a58c550d1a4ea43d687a70ee21c2c20f836e8797085c7ea8407025a11ec1ff91d50022005c28d416f84d201ec03c83d3001200b40b780ef1e1a07848018349085e4da409f83ad09de40041e583f984be1c920b7c3d3001205bc5ff92a3086a1dfc3c2878b1d1e25cc61784590faa30b461b8263824a4ea20b7c3d30012085c7ea858b05fe00b41e185b100520fe4293819504c641343bf878b02de1c2c1ec8089811241343c38741032a00a411882d1024a2e040d482430a0611c45e34263832a00a401683c315a2098c951823105a2021c04487870efe3a243a0878b0a0606a41ec8973178e318c3368ba48a4f00a401683c3180e065421883cd0efe1e2c38583d712e6021c2238c09082a12040a5860a87f3085c7ea83d3080e04b423d83f907fe47542798011002e3cec28d8ad9156e454422582d1086a289a28dcfe3042e146c994452584be37ea131c02704c5146e9c68e4684c70654385826284d30f4c03d8009230601e403e8c2700c23a1c01483d300f600241348c011e1a44d42178c3f0a331cf41e6426980fa01e40308e8707a601ec00482692142049421b904d0efe1e143c58e8f07ae4ea44a687d513a509a60308e8707a601e403e8581080e09a44e98e972545145607284e283c3023c094821701de3c347ea89ba82ef07840bb450d882a120488e90b524a514067348fca89ff1ae43804317854a0c5a279c40705ca191c34f84ac89cf1a7c34b93851fb1073e83781ce8693023c094908c82bb0d240ae44cd89320622265d03f12e5131e85a911c898b19d437786a4897b023c00e44a38b962df413c439f89463e12058c57d160100ee0cc803b269a072416580af01620e7a0dbc7dd083229cc01d84bd036e0b5c00a82cb015e024404680b1073e187486785351da112f60e484b31a9e2cfa259c1c91a9e1a0a253cc0118062f045ff44a386063bc45be44a19bae02ac661449f9dee3f5a244c0ef22e50bee126820b09122bfc17d909e893b0484938449584e209b475b8b11218911fe2fa8bfa83ab44d4608414f9fb60ecc8d581d50efa3e440a78661271a2c5c2978e5e88fb09342c08489041617fc3048a730f9a1a943cd447397f62bbc9aa43678b0a0d9a232c58325e902b60568aa088c72fcc5f881d517f5117e2ee85f3188911760348bf888b304b41fc4449a2ae1f32222c39b1cb5110e5f6828504d62b2c8348c5288570cec086442980d232ba20fc33b2155105e67885df19dd10166608291198d10062188cbe87ff11ec81143f996f2134c0a5915f01b242d42644347868e338a1f9c12b20590fbe3ea894c87bf025408843dda1d2350a1e4c94119890f1e26a83490766261a1e2c06919c10ef60348c82877343a469b43a58d3a265c2ec43a381de4c847e8439f932626c21cac9731c650e0628f925486ef174c658437599ae1f54667436d995e174c6664349882a0d221b3c47f02d10d868618fe122110d6e70c85d31b750a1e1438a0086ab097c28f8e5e86a70cac4b0434f802600cc1ee81c4832704bc04790c3052e3f8419d8fd322e2064c00e434988fe16240b443478156385a1a2c12f1a41073e20c858103c229cc0e7433f9736300219cc0ab19d906862c081a1083229ca195c39f07462532191c2f703bd0c863a08b80863f268457d431d85d60c3a18dc5ed25710c6665580691b250c5e7dd8c92862b334c0348dd8861733cc5948e2a85fb32d45948da884a7023c7f0825285e70b4421980e500050bc601883ef22d1057620a8a7308fa05a2004c15d00123064177806900f2326a177c15d001230640408d5885db3a3c9d44015802a2aea175c01516810ba600a8acc85c7005424f42df802a4092169c0151495077e00a81de81bf005406f42cd802a2a2a165c01524b90b1600a8e06858300541ef42bf802a)) (q (ReplayFast.packedGroup 6 0x3a3c0ea8c0b04c631e20eac4fb0bde089416881d4860331b461787b7181107ce01b87f303e6089c2c582ff042608c418081608427084c208858114e600dc3e682030fde051404980e7033a00720f9c1e103e60bbe6168bff024a0bba0f9c02916ce0f343c387850e823a3c0f98c43019231920f9c02916ce0f343c28e8f180e302c23691bf24be13ec0ca8aa483db022462587f3189e00dc0f98c4d0faa07b20f9cc2903e6300c0f0c0ef1fc60d22044c02f013200bc142826b011207842a18375042e2b3c5f78c49185600a419780ef026e3e5c7d88499031210bc0159001027e0fe41e6432f959e0f2a0f0c02f03c20d3c01783d1046601e4197935d03d6122464443d1805e35520f0cc4918b630ac27d81950462445474481eb05a212246024089805e0784127808883c300bc2a181e106eb35046aa41e19892315c615802908620f343c28e8f18ae0784602812522d64ea462c87d518c10226142826b005e0fac044432f99b6163c6654089865e02241a7c07919590226119808900f2336c1418cca865f312462d8c2b09f606541188e89222a0b440f58c051faa42ca178cef10b91026604c8bef00fa30ea04cc0810131093e56780791619022666c807918ad00e65398038805f0bc475a824f0832022401783d300d22dec01889a3069d0bc619783d3049e00bc1f582f0869f0fac906432f80d2093a188c20b0621093e12780891d6a00bc1e9800900f601fc2738aaf049a082c15882b706230d3c6e7424f849e02241e9800900f60c447c184e6862302241e9800900fe01ec01790e905722fa4118819517da00a482793410efe07ac3c583eb009a00ac873427f84663fda127c089005e0f4c004808300f601fc127897517d632a465d840b00ba13ec94d82270f0e06543a0874f220e3212127c08907a6002403f807b005e160487482b903ee2fa45f683d300124a6c3c28e8f0f0e1c3c03f807b055507c616481f0842709c41d382b283df135413f4089a406084c0448311005e020403c8115010207ba044c21301123ad423e8e87010201e465f8237162908f609b80ef08f6023c8ea8fe1052e093a109c213005e022475a823c842700bc0448eb504260c4462081ef825a07ba188c089005e0f4c17d820b0911084e01780891d6a11f4109427f882a16045e986bf13ee079471d82788427084c11ec07d0be62fd2109cc4117d600b474390a1016e3c7c0929029187e17bc1f74089a40602220fcc2d11441022601781f904260222112d21318a9084e07783d307d60144109834883e704948b587ad0e8203220a9c125099503260ca823105a200940f94089811200bc0fc90e9050a13e4112827f01920f4c119823d0f220b440ca871f02a61d0453d423d8466321c27d8bc90b1e322c0f581f100222bfa112cbe917ca08945f640c986323f3c641408983f200bc87483d3011201e4089802d07860324092832f047a0c44616423d805e01e401683c307a600941688225047a312a1b7c7870e820772197c16118ca0094168823d846206540f88011010e2bfc38581eb07a107c6203823c811300bc8748079019202240f88c2905de30b4096831188f63714180c5ef186d0bbe0138437209a1e1474793a9186e1f548798c2e83e343a4017808900f2032411882d1060243a40f88c4b0bde31543ea84cb189907c6096847b1b8a07b62f78c54811300bc03c80c9005a0f0c2d88adb02c2313c01282d1032a07b4632904d0efe1e2c3858089095d07b601783d305dd032601683c317fe302c6018ab1156a00a4118819509f6445494d81ed03e21e1c3bf870f0f161c2c1eb842101921c4413292f68603065479942ef825a11ec27983eb12a508f609683fe844b13ec1688231242507e68c1802f03f208945fa85f317d508960178e8703f20f4c03e8c27188200a4827877f0f160f5c257851f13a610542f79101129907e674380790102330c654929b0f121c8427d824503362f240898cbf03df11ec6e28bb8835f2fd45f48beb17ca07bc11e82d1035d05be2d1829d1de9039e2d39143224900be017850f04222d0c4e480e7049a089489882b104e20962073c02f0422143c4e48b431d6a067c0b7854307a6039c27384191e9641bc018806f205601b45248fa306220cdc1978329087e2db409e893d014625b44aa895f127e189c3758b5481cf00bc108850f13922d0c284858106de02dc0178eb51686084428789c926aa3a1c2c0850906de05bc0738beb17ca42845b392a30f0a11fc74787d517e6049481d40e79d6a2d0c108850f13924d5474385810a120dbc0408c85080232fc951812317121e141138e8f0ae646ea017c16f07a61604177828521d201a4135802f001201fc5f48aaf17da00a407381f903ee10c41e687870f0a1c3c74782ab886200a408f93a9207645ec4d48bf307da2f4c12f8a8683f301a410b847b05222e6c0988fe1092e04869cf816481cf05bc177806921d20f4c017800900fe2fb44e080e700d227040fb8119086e2fa4168851481cf01a48748bed05224bfc5f9402f85de0a14135806921d2085c0b783d30b6200bc2218b0b195608dc01080e701de3ec40088fb320023c3489a812903c2493c667894b01760644203847b0896335c83b849b055629742b78a5481cf16c4874844300d22c2c142826b190e048402b871d1d1e0f2c0a1843302e6) (q (ReplayFast.packedGroup 6 0x290a145c28b06ba0d4451b428b942a0d2c50e427593fe28241a889fc81d72d4c04784110b0229cc2768ead04ae03aa05ac03f16a610442c08a730112023c9258037097a0aec05a80d10092083c7df810784ea041c04189c28367039c539915b02070d0412b40eba2b6494431f90f0802b00542d340e19e962c8a01fc08f0112038416184110b0229cc01f80e705b613b419a409b83660072046c18b03121bf4262828a807f038416180890822160453982d7011a026c01f8fb0811b0b5c161803f05b606cc96380eb259a023416f82ec8137038404482c30136488c16b84110b0229cc9cf830f057214dc341409b8112038416182d7082216045398103002e023418790cf258e14dc04d41038112038416b82c308221604539924b1f46040a173c3ab261a0e3c88e428ba61a1732070c41101c20224173834d0b4e072c00b936101760a2c02385da869b104404480e1006e0b9c0d884bc85cf1604073808903924d8475682572499039e1cd83970b9901ce5398b2d07623d1c72e807281c302242c582ff0822160453980e7006e4b1c046845101d60b9c07040e78b160bfc208858114e602240e48017032e0d3414b80e6869b0b9c14b830e866b41ac085432f81120c06105912e85db3b2c07042bf8d7e1354383428b8c7e3b2a141c271223a1b043bd428192ee1b7c4bd422f8822171c1ed84ce8207492c073c30f08a217a2068c08908fa034424082bf08221604539828504d60224073813d0502144c2ce8bd10d8a1a14141822f020628fc77b897f0e061382141c08901a20c04208858114e6039c09e8481050a09ac1408bd10d8a2b5c17685cd049a0adc59b9366850309340b2828b045d039e04480d1060210442c08a73050a09ac047924b01ce0a0c044828504d610442c08a7301a20c04047924b01ce0bb4276824d09020a040e2801306430aec05a8048855f0abc4e585d1143e0d3451c4281811e0a045e88ead0181039e047824d2222039a180c27102be1432073d17f01cd0346044847d01a10bbe52e89d50ade1b9452f42ed841200fc111426384c60bb4518835914b10bb61b1835f1439098e4e689f306ba2762117c58114e6093400b8093012a07140e591cd041207f49c68bc481a30224131813d01a208bc145c24d0b4e0594908820920e508be126851303823bdc15b4165845e169a068c263027a47a4208858114e60a141358089049a13b410591d1038a0a2c0e680170a2641ac0858497162e059421f80d109b619a4498426388221604539828504d60224126808f2496082c14582ed05ae098a176c41101120934105828b006e12f4047924b0b0229cc142826b05da0aea145c27105150bb6044820b09da0a1413584110b0229cc12681cd0a2641ac1558037016a3f1a15dd1b7239e3d8a157c39d142e272a155c08f1f0e0302145d11d071e0aba141cb6f05750a0604782db05ae41ac7f08fd9007e0aec2d34257a16a48ac1a142418b021f747c4421585a232120f6c12520ad07ae70a81251a51067683590a481fb02046f14089811203f40ce808903d60204901927683d701a4613806924064d8a0cec08901fa06720f4c7f31bad079e0418069187106760448f9303d6079c04484050b160bfc0f4819d01061fcc901806912d1067601484fb209e1e14747808300d2067403f8c3c833b01fc1479203006201a420c8c3f255e129c25e8f4b00da047464984eb033a3efc26d833515222a4a0f4c1e703d202220f5c1e7011201a4041807f187107a6017808300d201fc61d41e7811210149018069050200243f9806903d208540f341e9983e02044b441e797823052044c1ed0d7602240f687f303d609040f482570b02102c7f2846b21d2020c02d8ca9197e044c0f34257a1d232546508bc1192d07a603d808903da095c0f5824121d21fcc4ba840b0b1601f409d805d03d233ec11387b684af01ec12081ed0b0207ac2058fe508d643a4044807d1ab6016c883811320ae33ea120c1eb011209048748c99010632ea120c1eb011201ec874807d1aad07ae0f686bb04ae01fc0f58bf1048207b412b87f317ea2fa494d87851d1e1e1c38780890b020aaa12bc1ed048207ac3f9808904ad098e9cf830e84af32545f3828b194109060f5808912c62fb20f5c07b03d5089627584bc83d702240f58079182507ae0f687f3011208940148037057201e40fb904f032a08c49a0878503d61e642ab804901c62da2112c08900f2305a0f6c02f011200240f68173010632f2109c3bb09be0d4a0f9c02f0131078603d81e083db022401790e9001205cc0f0c07f17dd05ce03d80088113460c04486bb02e506be1198241195105ce04481af02e601e401b81e103e613020f0c03703c235040f68caf04ae322a0f6c03703c2162c17f81ed044e084c11985ef197107b65c48283190507562f98bb882e706bc0448e87006e07840b98079199a32ac6438cd7024e1e4421982ed0e3905ce01b81e10b160bfc3ea8213044e01e46668c8702e6333a0d7c1d501121fcc01b81ed0faa44d474381af14d201f45dc41ed9d0e462c0f681f381de4e941a483271f6107b60d781ed00fa309a0f6ca6925361e14747807d187a310c60041d583da02240f981d5006e078411882ee83ab1fcc01b81e106021f54177802916ce07541e68c65180e1e1c27d832083ab00a421883cd0f0a) (ReplayFast.packedGroup 6 0x24e0448037082202d402481b514820bac9634041802a0224289808b00e2034402080c481173a8401b8ec3009101062088037016a022428984ed0b0203ac98782e1011603b40498175030601045a983f50b42026c0238223258e02bc7b740938112024c04580890a2600dc98782e1082202d42768581018e4744520907f036639a2063c51309da1684020408b811200dc9878411016a144c2768581009207fc0da8a41018e0104175906b0446167418782c901fe022a063c18901ce0b7c96340c580e2022400a80d116da04f406280c7041e06d416640c7887e24f4051896d127e155c4b440c5827a00dc0448049012729040da8411006e02d428984ed0b0241ac049401d837216842cf84ff082200dc05a8b53003a087485240af8f9e3cea04dd07f021501c601b8089002a01c404d80c50382012204dc071011200540688411006e144c2c089cf00e603bc9878bcb12660b6a039c3b51ece4a42038c0370112005403881c103760b2c02440718112005401b807100e6474428984ed0b02104401b80b5097a023c5a981b503660c82038c089002a104401b807100e6026c2ce829d1dfd026e04490bd055501ce0dc84bc80e3022400a851309da2f2c75080ef00aa167402040558e1201c43814041882200dc05a8b53033900fe0888bbf02924b1a00ac411006e02d40448015007e03442c08041027a03ac98780550b4e450c039837480ab00540448037007e010409e930f0cd6104405a80eb01a201540de9211009206040c1834d05850156044813d087e104401b80b501d6465498784ed0b0201540ff81b1018e0d4425182eb020203fc04a86491cba022c30e4055811204f421f8411006e02d407580490302060c1618055135a09a45274055887e0e8405186eb14f9010601b803f011201042d38055015e484202ac0410112072c00b81648083104401b80b5011200fc0688581013602bc0de921105c2012402685a50c0a18041fa825700aa0434073814b008a3934020409b81120054068841101aa083c04d80d70b4602240d88411006e02d42c0822905d62d4c06390a5258e04141a78ebf020d035e04481b1082200dc05a85810b4a0fd47a28093841e0bac963809301ce043206ac411006e02d40448015007e03442c08049009a07248d4819700aa4c3c02280e705ce06347a784d8815f083c194804881370eec1738b2c8127095c340808d86822b5c77440738b02039c0a5814722962b5c79085cc802b034420880890b0229cc0398037002a07fc0238f6f257a03540468093232a3d1a049c0730822034404480150666011c01b8f6f011a03548f0858101261a643498ea1057e095c79d84571b96109c72e80e70221024e2d38daf1e76031a046d2bd020d0056044807308221604539803f01a24b1402a80ed002a3d1c021823e802b034401f807301120154208858114e600540c18175011a1a64349835e802b022420880d1007e01cc02a92c509da0d4c01b92c50822160453991751b5e024c51f80150e063cec36080411cd1024e2c0841114e603ac962810280ab2db409e8093127a015458f4093887e028c4b5893f0aa625a2046d1750e121c1451f86c10d7246a47d5407388221604539803f01a2022403986990d2600dc024804b041e07fc21f809301d6128c1ed80af011a026c79086f1223902be1079211006e10442c08a7309da0d445a991430396187400b842c81371a642c0808d03223c84377911c812716042088073011200dc024820f14e6034404986f1072e0ed2049c10703fe083c01b841100da416408e8b7b21964b1c70884db1c92170c8ab407388221604539803f01a202248ba85a7044e00dc024804b041e07fc5a980c7036206f406b80eb094608bc049818f07560bac03940938b02022410781ff094608bc0f78f3b02ce10fc53986d7033e0b4c0c4811301fe024c96383730d821c0c2d7861f1d0e026c057935d0546428487a8c3e85a71bdc78a85cc845f039c75440d7811206c401b80c716a607fc10784110b0208bc16980d715f61bd41cbc38b0b99035e2c08a7301121c143608107258e035c03642d38e121c043608afa845f10442c08a7314de136c16986bf045d0dd690881cb002e042a1a8c5810b460d44063435f89da10442c092c520d6187412b83de86b3374c0938c3886af1274605812518c90d4e2c08a730d321a4c8358257270d0d460808fe486270c4c51e8a0f06ae288a085c4112496044485a82570b9a0d0413c4103882200dc05a858123aa042c8d492c701ce040c086410b8822042c087924b1e42131a1a7c41101ce3a921a6c34d15321bac52c434d8dd21b9452b431392ce256c1a8895285db062c5d1819085ab01e40408023048632fa161c94d00fa02045fd413381de4e9205ac659165502ce047906b021d00fe161803e8137026c057c0af01660d44528892b08c2294a059c9211432118450d40af946624a42308a3481370a8c057809b069628b45158461124d02be18981330eee0b5204dc91f14261184508403f8822160401f803701ce396c0688106807f00dc044803f016a02bc059809b00910b6e2088a7301d600dc7d88f5f03fe128c1ed85e9258e275c5a740b5816a0b0e094803e85370a6c1518295138903ae5d49354816b022401b803f08221604539808f097a2d4c92582bb016a03aa145c28b1bd2))))) (q (q (q (ReplayFast.packedGroup 6 0xfe0178017049a00dc2858513037e4c3c02483b70302173c183838920d6043200bc037002a00bc3cd85a7217a02d49878017041613941db83e707123cec01f40178b4e144c285804d0092005c0c085cf066900be01786530caa0bbc592402f805e00dc044805500e606c40de820f03fe1364145831d0726063c02391e105820f82039c01500de093413e807281130054017806f049a09f40df807389b20d344a682a1133501be74e80551d5e1f6401b81c90a3a198c33583e70c0a0be422b405587e23a9a017c0150b4e144c0178055019a01ca02ac66309b20d344a6827d01d6276414989c6805f169c285879b002a0adc066802f055e0e441594039803a403a017c1b5041239440fe80df0281005601c8f93001f003c01c858b05fe160420c8a73011205dc284850f002a273c02a802f0d321a4c37e86fb0c3a01bc1da8f67065a0c940e685a3058a10942138930805f003c044858b05fe00e40bb850f00aa160420c8015139e29cc06891bb00de0ed457d8af9066242c426d802f048101be2c080550b160bfc01c8419015a005202ac00f00720054044858b05fe05dc0804015801e00e42c582ff0b02106453980d10112143c02a8031042200540be802fa66201ba00ac00f0072162c17f8581083229cc0688089002a024426d89f701ae1c1a00ac055001e00e400a858b005e0bfc2c0841914e6034404481770402471428782110122002426e80fd223a09dc049832b13b2168c0b7829d039240bc15d813d16da084a02ac089001e00e420c85810b160bfc53980d1040246ec04587dd2406015433080c5061d022e044800f2376160401c841914e608042c582ff0a1e022c018821100920314222806f061e0cdc998408b8112003c01c80150b1600bc17f8177238a03cc177808a81e700e4007841913ee16042c582ff14e6035e2af8f508073005401780390b02003c04484072066471404c4039801e02248e2802f002a00e404c40d380fa11fa068c1a1039d011674e8044818f1964079409b806240aa048cb7b26a901c628584648097265c7bd403b860613a201cc0390112003c287824d1f362f3c8218283001e02245e7850f041a27247cd8f070b160bfc12c4039801e02248e2802f002a0cbc04c400f801e1604038841914e6022401c858b05fe1f7454292c68073024401d80710112003c2c0858b005e005417f804b01ae00e4349869901a600c434184b31a9e071c0db8ecd009100ee048858b002a0bfc025800f0112160432986ed00e210643ee8ad70b8e353c29e81c9007628fa038c02f002a1604044809101ae01c2048c0891d6a1604007858b05fe012c2ce80890a161a640488419058a29cc8354091802a00bc038c0990073022475a8089049a162c00a82ff0096003c2c0832f0de200e482185c7223a353c15481c68073003c197858b005e005417f804b0de216045308419049e003c2c5801505fe012c378809b01120ebc1d4824d0d2647340388fd301221722007c0891d6a162c17f80c7011200e400740c781fe0a44017801501fe101c04480c720ba0262063c58b002a0bfc02580ff0d2e003c4d280c701a2381477882790b9103462c5801505fe012c07f8697001e2694044809b01a2122417d40ff8112162c17f800f01fe00e601c8101883216045399355077500e620c8581049a09cc01c40ff805e005404c80ff082a003c00a80890b0209344e78a73041611f40388e950b96353c0e240ff805e005404c800f01121604126820b08fa034482181cd139e3a52068c08904160934007858b005e005417f804b018e452c74a81c51a9e172412780708137046c15485c8801f022475a809b0522026c068858b005e005417f804b0112003c080909b006203fc0b180d302062d6c4d192c68207105434184b31a9e05bc0e34101805e0054007809881ff1f647758635039a1a942d182e8801f0344017801501120934034820b246607346a787d90d06003a04dc0891d6a026c20281008137162c017801505fe012c04d8eeb0112160407f808b01321064539935509ba03f452d4101805e005404c80ff8136082c04440eb85120a1c4d6409b8b16005417f804b0b02026c20c80fd15ae171c29e86030c2203aa07ed14b07360e647a440eb880a1a9204dc5810112034406b809a81c31f6478890b1066e012206bc40b1d8d026e04d912f011103462c582ff009602242c0850b0a2616740ae8089002a162c01782ff0096035c2ce80d10b021064162839f14c1035e2c582ff009602242cf8fd681ab42c498740d381fa316a068ceb50131031e181838f07160bc2056c9cf14e60ec40704091815a353c0489088818b00c4036811d05f20c3406982df0362403a057c7d907d63abc7518b1c8097022475a804b002a00bc05780c5159e02045c340c587d63d42057c04b013700540f94093845608dc61d408b98c202044a6407389b2098a025c01501121604126879b0b4e29cc285820b056e01c42e58d4f0a7a23640e2830907d6010c02540718112093400a8310801f316c0078e0c802b1fcc35d8014809b4c3c7d89088808b1f6475781cc808326444c786d913190076076804323a239a200ac0891d6a104400a80890a2601c401b80b501a216040208ef7139e01cc98783b7012603b40c3801d14824b1a00ec513011600dc0268411006e02d4022801d23a1) (ReplayFast.packedGroup 6 0x51c7be906126660fc482f8f7e81bf020c06dc07d1931035e2f680ab019603447a6897881ab3e0c08340cb8bda032c069c083010201f46b78c5120f2334a065c5ed019601f41a340cb815617b406580d181062a5a065c05f08da02ac2f680cb00fa07b405b8c8e8197032c02f80ab0bda01f406885e30be60c2c3f9833881a30bf4014846d19ba10c422582430bc60f34089830b0efe016c3c5879507e20fdc1ea8381096903362188518819702ac063c5ed230d03162188691237d030624887ab209902ee1f4895923c213ac1604073886244343d58072815f1c241c78700815b00b44b9809d210a122a049c02d0af20272048cc6109ae315a038cf3b00e20302045c9a1163502264d1926e80e711b498540719d8a02ea02fc05f00e237dc2f38df480df01e4660405f80be01c46fb807300de330404487f3011502266fb8de10112022e2eb8df881133d346f58df71baa02246cc869104c202dc68d4089805a1d5c3bf878b07b2147c73683f107ee4cbc2e54073987e01e406d40718bda387c055807d19d1017e02f8d5d0c5a01be03080da80bf017c041894280bf02ac0418d6a809f013c03f807900d23292027cc2300f61172023c07b17e500762fa801c807f01f4652401d807e007400b80150bbe011c026cf831889011e03490e9002a177c4d3403f802e1b5c26e801d002a177c02380691be200fc6b183bb06561a3452c8f0914b629342b58f2d1f5d011e2ef804708aa331a023c5df21d2269a022ccd500f635c200ec5df002e005402280690039011600b801500fe4e2200ec07f1ac5005e00b9079003a00540238017003a02042ef801500d237e200ec5df0bea005c36b8015003a013400d85ef008a37fc0278f4d1889013e5cf826b009e2f6c09b80ef043214cc999930d0311013e119935d1a41013600b8015003601146cf804d002a08dc9ae8d2117b647f40ff821124ce0faa022c069002d007600a8045003601a46f8801d20f23112022c015003601a46f88d9f008a013675a8c44808b11b401181270485006e0348dda802f460c00a80170bbe006a021c0791889006e00d8cc701022fe200dc07900fa311200bd0e90086005400d804d00be01bc02380150dae0a1413580170bbe1b5c5fc8aeb008a013c60782d1254601c43bf878b12e6317c1f4822d1449013e10b804e80e34a8c21a86df0efe1e143c5879912e611a462f80e307d23f2a037c5ef0bbe31da02fc5df18a5013e077813709323ec4800818903c6490a026c01500861b5c142826b002e177c61a4043802a0dac2ef8adc8037005400d8043008f177c638404380361b5c142826b002e00542ef8042808b4c1491690008087314c61a8c6900521a342188bbc8037005403c801b0bbe33aa00dc6d7050a09ac00b836b0036050c01082451d210106236802f832a15ec13382312019007612293a680370c6403c8c28802f3ad400e82c3003a005c00d80ef005e1a5c34f813715ea069c30e91cd03322c0c1d1849b1da6200c176402f803603bc00b802f003a01043eb813305ae13641db830505da486c7db401b802e00bc00a8f090036101c34f8045008e08442b689c92512106c021859b05c6419452d8199263d011e00e8015007d011600b801b003a1a5c0d381f08037005c00e8015008a006c108803e803700bc00a8f09008e15b4944801b1e0e4cfc0e44047805e005478484d900363c1c85881c9009214740c0868306ae0a02022c01d002a143c01f4041802e0104017c02f008a084473f907701a9011677580e0805f143c2cf8f131e221f640174043978616a42c1854080830054784801a803b093400a8301074e082c00e87d1056100761d383ad0089006e26c8a5a802f005400b850f003a101c2d2867d0b06100c8dd825100aa3e6c1618211003601042b682ef1c0a1502020d07721624c3c0248af3242e4e0a00ec017237600547cd8251044e0b0c0698e870bbe31146f893a71bf1006e1f4803712b20844027899901ea49fc7264017802e006c09c805e8037005c203801500820074021841b003601bc023804d0b4a16144b883eb1eea0edc1c69296809b16640b440478082005c203801d003601bc0268e05002a010c29f80710b4e16ac2898585008e4244063843907d603dc18981850302032a037c407080611e423b91cd0b49010e020801d002a005c0378e05080e00dc98783b7060a01cc0248181030e010c25484ab17263b141fd83e680e706fc0d880550b4a47ac29d931280df381400a84070f36169c85e85ab0a16411c2c2804d018e00dc1f3404d894a0614256401d80820eb400e83eb049a082c73a84892111007612680410f360e9c01b8fc7016a0072020c3010586005c00a804105de1b4c824839b252d0106020801500dd011e2c2834307260c1c5cd81f0802f3ad400a8017007e0b0a017cf9d261d005e0178017075a0e9c023820b15fe2c947e94047849a169c2f7836903b501161058038805f3ad4017824d044e0b0c74385ef01a637d46f693a71881010674e80ae807f17d40ea85df1bfd00be00b80150b4e42f401786d320920e6c01f80cd055d00fe57f8011022100be7eb804505de253400a827d0535005e75a8015005e4c147588037002e093413e803f261e13641db830507120e3402381bd04ea0b0c020829500c6075466140478092060402191a90211)) (q (ReplayFast.packedGroup 6 0x7e007909b058601ac007801f0b160bfc00a807100aa017c0754055801e426c03580711d0e007c00a809900aa311484d8beb09aa30f42189135180210fc951877f0f1612bc2dc827d140901c6007909b00d6007c03c8e8700e202e423a869d1b8a04dc06240b980f232fc20092790f0a3a3c89a8f1f1712048c20e8227092632a434391ba80e30054663806f8bba330a035c00f003e005484d808100d5017e01b840f016a135402f401f801e426c8c38071003e003c84d806f1e3e30e407992a30efe1e2c007909b17d6253426a8099095e0f5c28f84471ee60c6a00fc00f213601c40378f1f1d0e4a8c3c487210476007a056c9d123f501c6007909b018d01be89a800e80db13540958e6d0296457c85a897e80bf0fa44ac91e108a6113c29585311e8e05ec282405589aa052c5bc812d00aa03640c686f10991015623a814b16f23dfc06c9038801f009c8c18027001e017c0378055129a0b1c6228ac700da03ec61e406d987e30e40368c0101c24a8a036cc3f058e02b45f5807113a601b461d40ad88da03bc56382c71f8204fc0a481451a6a3eec5558c3a80ab01bc02f8027001e01542f1858b05fe04b457585d918fd015602f8027001e162c17f806f00aa314c6268c4b1d0e01c4624809b889601b62d980ac80ab017c013800f0196017c013800f00de01542f180b880ab162c17f80ef00d647f47d7809b0ad2178c0188aeb18d230d4299846d086200a403691bf0d0e015207dc12d0bb101be02f8027001e01bc075c45f1881035e62785dd18a501be02f8027001e01ba065c5e318e101be2f185f318ed01ae2f1807d17f1017e013800f0b160bfc037806b00e202044a6805f1baa376c6e885b3089602b407a8dd2815b0f0c2368db70f1a1ecc1ea85b70969017e2c582ff00be135c1d28113046e02b202fc0cb1bd610c493c87851d1e051c7be8fc11a36048c5c4805f0925032e011858b05fe01c40658ddf08da090c09181471f82345a065c0230896035c05180cb079a1e7c2d9878901c603ec390809b1b2e1e4468c40d78b160bfc01880ef23fa3ebc04d8569040e035c2d980fb171a03aa07dc3c108da1db493c40d7973e035a075c53301d501c601883e9051e0542035c02701f601bc0188027001e02044a6807100d6375c2ee8dda80d701ac6fc85dd1be901ae0a3802301460f343c28e8f0efe0f0421f87e900d60fac9a48a65264611b492f81230ed234842d98d1680df009c03780fb880e0204061894c818b01e478f935d044e46ec0d7406f804e020403780c51d0d035e07780fa818b003c06280791e3e32fc091846d05a9031601183c101ae01e42008cbf079a11b43bf87690f2a03147e040fb9f824e940a48145202103ae843806c8187135c0754071806203bc8fe8faf054a0fac147841320b21fa408e81d9029a40447a389352396030c03886171ca20f9a07ac4d7080e03ae34e8f7e81c33a343bf40d780f2331a065cdf11a42406c6fc40c58b6a12e205ccc0f18e231a423681ec815b1a74203891d01f60df202fc687044e1e6a013c05f017202b406280271ac201ec1e440279e9a37bc1e48dd9004e37946f78dd908da39b406581ed1a3d032e01b80ef274a023c05b8f5f1f620c9c0eb80e0804f11b469a80cd027e009c7b0808f1a3d031605680b902fd02b605680cb0172031407580d700f602ac7c18cbe81d73e0c6ad40d79f06374a062c0ad0172017c06280f500be02e405680c501ae03ac07bc07b197503ae03d85d70bce14843f984a081af175c2f38d630fe625d2062c0c5015637441e1844b0986416c09f857920f50316004807b197632f408f80c5000240a2056c05f0172032c7a680ad01d63d5c06b85e71bd9035e06b8f4d0182179c05b8d1c81d73d3407b85d70bce03aa07bc0f71e9a11b434880fd07d203fc21f80a311ae299c4ee9137165e163453140fd81ae01cc0fa40ad9e9a03f40568ddf1ba602ac65f89730f1a02dc3c08d1901464602056c0fd033e3d340b38053129a11b43488101087e028c05680850e5a1cac3a48f2b0bae179c2508179042226d442d89b30dfa1bbc89b89ab136e15dc1bd86b282031a442368f4d04d63ae409a80ef01fe0fc41fb805907d60e8c815842f1536004401a803326ca0a5c7a3830f0f4e06243ca813f01ce175c25b844b1bcd02b60568d1502a63742056c691018202b468b40ff826a03bc7ae805881fb3d3407f810101fa040c83c8cba820702ac0398ca882033d340498dd31c02365a07fcdd11bbe01cc6ca40fd86fe374a07bc22723b9031623680c481eb02ac2f381e9098503ce2f380f281c30fa410d40cb8172253402f80cb01ee3a1c07080f501ef02fc61c40f5987208ec06b909906b2374c236869103463a4c3d78d150e4203bc0cd809b1b25035e2f38dd6819702ac08380d70172253402f80ab01ea4a3c065809917d6069c13589d307ae38043c68c270f0208f49518f1e81eb08ec26b80f7006e03d41f4838713c103de096847b23aa08ec05581a709ae09ac04c845b26ba112c78f89ed047a097207ac0790156179c66140d78172035c02f40eb9bda1fcc6f840d78156175c2f380d701d603ce0658c4081d701e4733811481af035c04c90a101262faa06bc079197e11b409382d481971fcc18d40b981963e0c06b80cb0106020474380b918aa038626b812d08f6) (q (ReplayFast.packedGroup 6 0x322c5878b13050a15e411c8995059e074c8b88221067a16e43ae40138416004c7cf81c50a22127a0aac0c702aa01ec2f383c482ab179c6bd4139849612fc81640bd800202f438c82170a8600ec06e8155001205641c2828509621a4408f92fb02721204047812f21863f847ec90b50686251c4c2866d0bae17ac0bc92190d610566034807b06d9055600080bd029f1c6406cc14b0b8a03647b0413980f60ef205ec03b00bf174c0fa403b8002037401d81391eae017c1f9800900d23aac1fa824b04161a4498180bd00f6321c219823913d627a40ae86a68273031c0a941238bce3342063ceab07e2092c816820b050a09ac77684bf07d600dc05a8fc71fc6060c0c08175029e366c156839912fd017e0348ccd07e6011603d8d688077000406e803b00be048c0348719001201ec1428319161609ac2eb85eb008a335c20a8481018e321c883913d2186023c09783f702be056412b8bd30272077a091c5d70bd644d4091828504d634b40b48d2e824717ac2eb8097024a10cc21f80c50256422c716405f80761c64034828501ba333403d81228077000406e805f0076054e034804f8bce334403d8d6c80770a14135803b006e103c05a804f1fc610fc16e81530bce34a20a9c4330bd6179c714816109aa03a201dc3eb050a09ac2eb85e70bd6389c5d88e291fda09c401d8a8c80bf0374028c5e71c29013e07781351a1e1332002cc570fe60612000c0dd00a207dc0348177009e00043f9819080031a441e08069001201ec0f0811f155a2aa42188ddd013e13f42c984f10f5a1e9c3d4910b0e1e1e2c3c1846f08e23ff43d1800500021efc87c86b507b101460bb828504d603740c7841500a200dc3f980b50336054c105816324d209c41d381550d962d9c21f8ff90d4e1a4402f8a0714a2262c5418a8100c61b84239415381ba05dc0c780510fe6066c12d815314da145c3538691047227e2028c19d031e05dc142826b00a205a434891350bd60984608405182ee06740c780dd081a0fac3488165041601440778b67087e299c1e386a682cb05940c7419d831e0374142826b033605a42f58c6a8337179c632418f82ee063c34885d704c2066689a8c0e831f03740c2c5d718d105f60778e3b201d05de034895d0bae314c2f587d518a903767c181851f0605dc0828199020a05f40bb818f0012082c03488b7090e12c403d8aaf032217ac6b984630efa134422380dd02da270424a8e5f22820ad20c7c177020a063c0ccc7f300d206462f382b8831f05ec03484870012183c0048069096201ec0f087570efe1e2c2f58d7308c6111c1ea8355258505de7c18176807f020c01f41879ae2020c6ed4177820a05dc0c74185820a061c0828184831f06140c3c0ab020d061660b817f820e020c21d417d80d204144ae417b80d225720bbc1051f06013e2eb804e82df466c6554163806e0a14135820b261e3fcc6cd410588b2103c269814b1c6a04120a7c19724664dbc8e840398072082c142826b075a3ecc1538e811b3500e6105828504d63f5c73d8038824709ac004800f0bae179c2f581630246053c0b781690ba6386a0b4c2171faa0ecc97684d5235605a20b7c2171faa2dcc6de83b325da05a615f826d0cc2366a0a7ce150267174c0b04123882a17ac2f385d72136003c7a684d3024605a4099814f18aa2fec3ab877f0f160f5c223848c82d33d34007816582a605320b1c35b001e3d346298c77186a4b9c63f4123801e3d342d881610bd6048a0a9c25b02a5057637e82b6818f10cc16880e5018d054e1d986bf09aa11220a8c0ef069105362f385eb18f1052660685e71815051e0b085e71865051634e84d70949035600780d48287178c2ee8d5e82830fdc2e3413d88f604c412941399d5a2cc208ec3b325461e1c3bf8ff9031a1c3c391825f027e1fc487c40a9825e441c02c83f5015103f608e8c8e812b005400e8bfb0d3a3e6c07e404b9faa2abc26b83b31ff22c444e8826d1f7a04b48ea810f009602548fd413389a6317c0a78c608247134c61a814f186d04762e98c8282373a346364119825a134c0a5915f1e622f5c0c6411598aa1a7407e41118cc2412a086c4d11d6e1412085d1c3185d042603f80ca820b052c94b410380f635ea080c4170bba17bc67b40fd8766135c38287092092488414540f981f2177483e40f9803a31e2079cc690bba319201ec03d08261fa482c9267023a055c07c832281d74824209803d051e09ec17b81e507ce3cec0ef40278bd6009a070c5df0bba31e2065cca3002a3292063c119040a027a012c691046a065401282d1024a45243d687410e1e1dc40d491c306e217ac0e8826522d903160958415029612047a7915f216a016c26783f70b8e14b406c40bd887e04bc7c3408b80620c7c04580488173103c1f491e1006e089204cc4811b6501c6348826080db00dc8f083e508463f72035c5d317d101560288e652509010e84e927d0179007e09f901c802f03bc555400f80aa460c02a800f002e426c00f80150bbe010c663405f9d4641dc7578e9d234d0156007805f1e9a007c02a8dd9079237bc035868d04c202dc68f406b9e9a37bc6ce8029070617bc6fe87f31bca03346fb868d04c244d468f405f803e05fc02ac5eb001d007e2fa800f803e003c84d8055129a017c8c185ed19e9017e02a807d1299015600f806d001d) (ReplayFast.packedGroup 6 0x2552013cfe31d7203bc09a8fb107ee12640c4908d0406039c88c401f80021774712400d800237640008f4d1c2e0fac09c80ff1b5208b4695843f016207e2000c001001a007c05f80010532003200fc5bf001d003600680810001004e2098088801b000401a801f001a32ec009936d0245004e00f826b001a0004013807f0066003c0348b0b0416004c2eb8cd50af23f5401c900104da39a4815802b0bd6335c0b48ccf013a3334096894a8027004c007403580d2003c05f401f800201fc00f402780ee332a00fc00d003e00cc013800f00d21fcc2eb8cd48067355c0348c98804f003400780690245007e000800d00a600240078069003e085c2f592f119ad007e00680010027014c2f384f8801b01e400040059d6e1344056810c800300040028026801701f46b14005800a013c000800b002600d400f800d0e320024019846d07821e5a006c24b0e320024034801f00663aac204902d022602a40064035800a0fcc00940338e320fcc00480691d561024666846d19960f0c3cb401f9d5610240348ccf19be0fcc00f40138002013c002800b00261c64019803500120f0402285d3124610a2022cf83000900d60348f4d265a0db2019c71900d2332c65580330af200240348f83256e0112019c71900d2332c1e1828502ce3d340428ccd0e5611b412387370af20654881809d201a1ecc03292ce802701a41bb8cce8017013c38c8173000a002c816824b009e3bb4009902b004b06047eb401f9d56102412580c680170004002804f0e32002c00f81730e323d3401285d3265a36b2012c5d3265a3d341e089730af208e42f5878d1b7a1d443c0876b25da4a8c235825f1a163ea4861401f8e3205cc00585d70ba6085c7a6809f0d22370c1308fd51a1a39b40958f0d011e0fd4008d109021d002e008807b0e3200240198719001217ac7a682850a8636847048e1308da091c976825f0af20654012900d1a4a002c00f8fc0806717ac7a680931b46386c4b992ed133a1e32008c5d700d21c64142826b042e2eb46d28e0b1c4200b40558fd50af208d40ca85eb0256388c976825f04da401c80e400580be2ca401d805f1652013c0008005002200cc03d8aaf02ce0a1413582170bae11743f98bef25fe2704996808f17e204c423d8b9b1fc20a5c090403380be2ca4035807b00090046002800100be2ca40234005800a013c00487f303550016000804f00be2ca40338011000a00cc9968bf080673d5c9968c5712e61e343c080b72546301a002c05f165200145f4807317e10016027805f265a30b4700800480230004027805f1652019c0368011050a09ac10b85d70bd611745fd850900950046027805f00da0a1413582170bae17ac04880ef026e49a44a58011006a00cc63f8aef1faa3fa2048c5eb0bae3d5c2438217017a30140488c61047204b408e40bd850a09ac10b89730f1a1e049518ab7181e30447ea92ed0766135c096826d163101b6027805f165201b45f485eb25ce2fea038c01717fd01b6027821700da03bc764406d809e085c02f85d70bd61abc0368bff181e38043f98c0480db0a1413592a30efe1e2c4b98055042e4bc46304067983a01b40338c630d22098405b8c0880cf01b47ab8c5915b22fcc142826b042e175c6388fd500720ad412f826d1b3639a4987801100e23024951877f0bd61c8c639806709ae2e72038c137052d01b661787570f0e1c3c2f58c7325da097c085405f809e0004626805f182e05fc0bd805f80be312c236800f00d22fb42eb8c530fe631241e18b3b12e5017e0078217001e2b2456585d70bd6314c62a812d1ff23f548f6894a80ab0fa47e580ed042e04b402a806d24e614c4280404f8002013c0388027165202f42f3805f01b63aac20480c10152037a060c0c101b9037e681807b1919037608183c481b7360403d8ce6817b179c1f98132813f174c6da4071809e2ca404f804f165209ac01d804f16520644038820b0bae179c63b8adf1faa3fb40b183ea813f0a1401d4071809e01c404f85e7028e01cc632409f809e2ca401d804f14da145c59485e7029a051c5fa807b183e0ecc26b8ed3029210d41688a791a7a28ba038c0010bce31b2028c285001e037a027c5ed00020144038802700d2027c02740ab9ad601ec6674045808a333204fcf83006e3f8c1f9816700d2179c70e8cd102c2385401281511a5101460008071004e01a40918173004e027c1f580ff00a2179c706405180a2179c70e8d2903d6132a04fcf4d02a501c62f38c4e800303dc04180f70002037406d80bd015601c4055800f020e01ec200800f116e0e146548579160e0f04348809f04724bec89b87ad190a11ac387819281ef000406d85ed001e00243f992e4817b003c07b80bd01064afc00440f7801e037c00780f71aad036e00080db0156003c2f3897481b7000405e8083017a3e4c00780da817b02f47c98cba817b003c03d8d5680e301ec65f403b801e041a000c0dd000200ec05e824b02aa01c41f980c7a6063d5c004902d0226092c034869100f60efc6ee823909de07ea038c1550496031c981902d022601c4034869125f601ec0ac8c8c80e340b4089869100e2340c0acc4f71bb905568168113049605547ab83f300124c0c006c0691eae10fc03d8cd919160efc951816d0142039427187870efe113400680070e1e1e2c1ec820b00d2)))) (q (q (ReplayFast.packedGroup 6 0x35146ab894d04fa02ec1fe82671406136c0e19051044e29fa00cc0010006003400a8c230bc6305410b928900110016001800d0002005400290e90016000c004840f001a2564227803707d20f8c29580010b160bfc05a800508160d9c30e8f1921d2114c2f185df1a8a355c4a6802904ce141c32f8699044e006457880af0ea613443c18ffd1ab50016004840f006e0fa41f185310a5625642278453088e02d4000858b05fe00546098c17184600a42f185df182a309410b8005183610c43da879e801b000c000801721d2050c00640178002005413740038002003c8748015004e00cc0018217003e314c61a8c6918e200a423680cd03da317c00b8c0e803f003c00090e9003a007c1e0802d004a31cc0208c6a804b003c0008061002a4bb45cc801f005a003c00090e902a200a45b38024805b003c10b800121d230b4617846d013630ac0f68070803f003c10b800121d230a46258c4d003e11b41f480171c7a00bc1168c03087e0b4445040038002003c874801501e600b40018c3518e231dc01484fb08da10c40ca8243237e09545524003805a000400a80f30bba058408d877f000500ce0008027003a003c8748015006600e40228c7f001e000400e90e915de31cc2c582ff0086099c118828d16ae1d4c27787830f1e01549b492a312e634ca022c001080e003c00a83b325da135c34e8ed313a21c141cc86d50c2619fc22081448087003c00090e90b160bfc56180fb186d00e6000801d001e43a400a8114806700042038027001e43a400a80c301f100b6000801501ad009e000800f21d20a1400a858b020a009c0168c3518d22b94574802908620f343c38741032a00cc12a9135181e098409290570e9e1a3c346868908de13d43b940338002003c874801501920662016c0270002003c874810500c217742ef802d005200cc01a8c6b051a10c486f8752806b003c10b80010bba177c01680150766135497691ab173200d416e814b031a044c000800f21d210fc5b38a4f145226cc168835d034a377460340358002162c17f817c8067000400790e9053e000a016c001001e43a400a8c2d186e058421883b309aa4bb45cc913517fe10fc16e8261149e0d7451440278002003c874810500c200546148c530bba177c6278c5509aa4bb45cc9135180610fc71e82dd01d1009614f83cc800700a4001401f9892312c04d8c4c802303d4000400d800200540054003a5360f342188c64800300040068b2900060a1400780d08007003459480010006007c001807f002200345948001004a009c5fb8793191d0096008820b033e000c0068b290002045c0138bf704963aac0728409004a338a013c07b00050046001807f0021007e03d8cc48023000c008800d1652000400f811f086201ec17e8bf7191e00a41e682430f0e0fb4235870f21864c0c19d822723fd007e0068b29000201ec5fb8ce30276323a008c003022e0034000843501ca138c168807b05f9000e00f800d16521c5400f80030416067c0068001002240b41258eab022610241f980091afa00dc7e380e3004a04bc68240258862025c826826109c610fc3c2868d0d1e0d8c3cc899500ea11a2008c0011842000c00f8011004e000400f80031842009462e8c67001a10c45948bf70416067c04b92a304c2049487a843f0efe1a34637878b18fa052c3ea84af076613544c48c7b149e26cc1bc85dd0a463a12013c0b7181900460008ae304160bfc012801123b23032012c00115c6082c38c8c750bba31ec7ea81628023003400092a30efe1e2c5948bf718ba25cc22c8c6e8007007c000800d1652000c61080091aa200dc38c802908ce361c1e785dd0bde1e1c6c68d8f0e82104400880a9097a441c35f84eb0281004600081dd1a09000e0018011004a3ae41fa81351e9a009a012c00d08623d34594843f004a00a41e687870f0a1d0438787351d1e39b409583f5005a03f4000812b032a0164113800d005210c414683dd006634ec92f80cd26ca34c41b28719035a13ec69f4033825639b41fa91d507ee0fc406c8485006e42d412b8fe3011900b61688125014e255404382dd05ca043c17a90a2804b003421880011a22098409281ed0d1a11b46e6812b21163702008cf4d000200345948db919c60044012402786c23c32012c0291e9a15f41dc83cd0f0e1dfc3a0870f0f160a340648e391c6e1c6406283951c5d000e00082ff15c630cc0128c6700063034077913502523c341a493a50932185c7568ec101e2488416c80b3057a1362001c00d005210c41e687851d1e1cd400082d104c20494621868d000631bc63e80e3029613548024025800230cc5718025181a03bc09b894b093231f42f78c75042e4022012c00d005200045948bf715c60bfc21a92a305a21e1c3bf87850e821e2c39a802518de25cc62e8055019231d2012c12d09a62de40a58087014a062a00fc001001e3582008c0ef026a3c3404780431fc20042006c001001a31440408001001a314403c8314801b00040698001062a47d40008dd9001a0fcc6d4400d80020c546ec800d0e32383c0168f4d1c2e0654118814f1c3e420c236878d1a6a1d4409f80631cda04ac10f83f5085500360008dd9001a00dc00f902d049600947e3401f80023d3470b800d1bb200dc7f18bb505fe36a400f8e2b0822009c695843f01620b7409282d10256) (ReplayFast.packedGroup 5 0x46003800b004a004400fc01f0002102c00180831d6a32fc200811f1952441c64282150a29007e0058167020d004600180070016009400090e9003e000c00090e917e2001410b8167002a09245f48029079a1e1c3bf87850e1e1e2c39a873b1d1e047c179849317ca02e45f782310c1a12ec19d834b07b20264015813f1ed20122005c0170022001c01283c1000a000c00090e917ce2fcc5f8801d001611b45fd8be915664bb2008c017000e00940028003000243a45f3800b0bbe00d45fd4007804a004400380d5000243a4002871900062fcc0008407002a2fbc20d92ff027a2f92003c0d5000243a40088005000e1c640f04007804a000c00090e9000a4a0c5f480290022101c2ef8bfb0d3a36ac891842f02260f3411887870efe1c3c3c584bb07b204c400380a117c9004600880178bc6005a008c005000600048748be70022025200bc003001e325a008c001080e000c874811917cd00160018001002a005c0028cef00d2003c6ff80831b11001600b8005002201a403f800f000200540408d628023001400b80030002162c08480170006000400a801119ca00140078023004e32da011c0030002005466a8023209e1e2439087851d1e10c40178a7719d500be0018001002a44d413f8c908023000c00b8001000a162c0088108804f082c12687cd020100460088003000200540804005802e009c01780050072020c00cc069001e00042c582ff002a2dac0048019184500e60348001002a00346228df1006f102c02d8f931bf249b41a24005805e005c0028033810601a40078001002a3e0c6114005805e01a40138017000200546228f3f0276367c0028d2109f60dba017c017005b000c000801517f243a4007803f198d009e00b80030002005466a8069001e061a012c0510006000465d90e917d9007e2188bf0802f178c00b4019881600f402d4017803201fc00080171d6a009a00bc017005a007c0008025004e3e4c205805b022617740b08ded1bea00a488b402d80323e0c03f8027802e17746204025802e000c037401f802e17746eb4019800600042c582ff002a005c0078009192e104c7c98f6b21fa03aa00bc003000243a42ee84f8800701e4001400d800200540078d62800701f400180011d6a005c0068003000200541248c44802f000c0008eb5000200540068c4512a200340008015000609341058c770f9a41f2006c07b00f2000c03080011d6a00ec00180011d6a005412480170017000475a80150492093410587cd01c1000e03d8002800b367c94d8dfe800701e4000801921d2000c00a800b00020064874840b000a00740018009001a0fa403080150bc6)) (q (ReplayFast.packedGroup 4 0x2e0038003000200545fc90e9198d002600380030002005400d8cd4800f001c03f8005001201a4007800a8013001c029803b003e004c00484b100020074003800319ae33342bd896300060014000801525da092411b825f1956049c80c80212321004e003801300020024258801d000e000c66b8963008a0012004c00700fe00240038013002d007e0038013891e0012004c0070006258c0018ccf000e00140008015001e0a141248237063200840828ccd024e44d40a5848100ae321c0b7871f0e3610cc3878733014e107c3064007800a001c034800f0046004c95f800901060004034840b0bbe25348838069001e000400a8f9309b6001495f80090816017402d808b087e028c527817102d624bc4c4815b02224a72009c01f0106001c034800f000a00042c582ff0026001c0348023187a009461f809b1875008e7c1801f0106001c034800f000a00042c582ff0046004e1f480128047008c0038069004a30fc563801f00620014000858b05fe30ec4e992ff18020cfc23d8131097a3f840ab8fbb062e01240cb80e3019e309c21789e4804b3e4c00340239f06007c0f38006803f001c008c069001e0014005c00907d2000400a9338800f0094003800b0022007c001800121d22fcc5f8800121d2000c002801504922fa4014811f222d) (q (ReplayFast.packedGroup 2 0x1c000801519aa014c002803a80130034041800f00d200340058007000200546f88009006e3112007c007005900360038003000200542c5801917f2460c065400b8016020400580070066002c142800f000e000400a803e80170024003800b000a01fc00640058aea0012005c0070002005400580690099) (ReplayFast.packedGroup 0 0x1201fc00880090006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34650 : (runProg 6 (evenMask 217) (s34650,get4 s34650 0) p34650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h36 h38 h40 h44 h56 h66 h68 h77 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u56 (R u40 (R u8 Z2021 8) 40) 56)
  have u48 := (R u56 (R u40 (R u8 Z2031 8) 40) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s34650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R Z5535 u48 48),Z1019,Z1019⟩,⟨(R u101 Z1899 101),Z6905,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2931 121),Z7684,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),Z4364,(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1199,Z5814,Z1199,Z1199⟩,⟨(R u101 (R u77 Z2317 77) 101),Z7038,(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z651 77),(R Z4664 u48 48),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u91 Z1385 91),Z6114,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2560,Z7196,Z2560,Z2560⟩,(R Z3311 u120 120)⟩,⟨⟨Z815,Z5184,Z815,Z815⟩,⟨(R u27 Z1566 27),Z6396,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2729 101),Z7479,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4136,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5608 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u57 Z2080 57),Z6943,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2947 57),(R Z7761 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4435,Z481,Z481⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5866,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2371,Z7078,Z2371,Z2371⟩,Z3205⟩,⟨⟨(R u30 Z688 30),Z4980,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1402 27),Z6161,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2600,Z7236,Z2600,Z2600⟩,Z3380⟩,⟨⟨Z894,(R Z5356 u48 48),Z894,Z894⟩,⟨(R u30 Z1621 30),Z6490,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2798,(R Z7522 u98 98),Z2798,Z2798⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u30 Z1109 30),Z5678,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6978,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2979 121),Z7849,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z510 u66 66),Z4508,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6046,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2417,Z7113,Z2417,Z2417⟩,Z3246⟩,⟨⟨(R Z745 u13 13),(R Z5081 u48 48),(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u77 Z1489 77),Z6226,(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2646,Z7288,Z2646,Z2646⟩,Z3495⟩,⟨⟨Z924,Z5405,Z924,Z924⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6590,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2847,Z7558,Z2847,Z2847⟩,Z3787⟩⟩,⟨⟨⟨Z300,(R Z4288 u48 48),Z300,Z300⟩,⟨(R u21 Z1151 21),Z5752,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u44 Z2227 44),Z7008,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3096⟩,⟨⟨Z560,(R Z4580 u36 36),Z560,Z560⟩,⟨(R Z1356 u94 94),Z6090,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7159,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3271⟩,⟨⟨Z768,(R Z5141 u48 48),Z768,Z768⟩,⟨(R u30 Z1516 30),Z6337,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2682,Z7431,Z2682,Z2682⟩,Z3563⟩,⟨⟨(R u91 Z977 91),(R (R Z5466 u36 36) u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1813,Z6709,Z1813,Z1813⟩,⟨(R u56 Z2868 56),Z7655,(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4080,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1026,(R Z5570 u48 48),Z1026,Z1026⟩,⟨(R u101 Z1940 101),Z6912,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2935 121),(R Z7735 u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4384 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1203,(R Z5820 u48 48),Z1203,Z1203⟩,⟨Z2348,Z7044,Z2348,Z2348⟩,(R u30 Z3168 30)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4684,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1390 91),(R Z6130 u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2571,(R Z7205 u98 98),Z2571,Z2571⟩,(R Z3316 u120 120)⟩,⟨⟨(R Z824 u72 72),(R Z5278 u48 48),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1580 91),Z6469,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2740 101),Z7484,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4156,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1096 21),(R Z5618 u48 48),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2106 121),(R Z6949 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R Z7765 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z485,Z4448,Z485,Z485⟩,⟨Z1232,Z6029,Z1232,Z1232⟩,⟨Z2378,Z7083,Z2378,Z2378⟩,(R Z3209 u94 94)⟩,⟨⟨(R u77 Z698 77),Z4991,(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u91 Z1423 91),Z6174,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2621,(R Z7253 u98 98),Z2621,Z2621⟩,Z3390⟩,⟨⟨Z904,Z5361,Z904,Z904⟩,⟨Z1641,(R Z6548 u98 98),Z1641,Z1641⟩,⟨(R Z2802 u120 120),(R Z7528 u98 98),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3745⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4236,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R u30 Z1115 30),Z5699,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2172 44),(R Z6992 u98 98),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z2998⟩,⟨⟨(R u27 Z528 27),Z4524,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6062 u98 98),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2431,Z7117,Z2431,Z2431⟩,Z3253⟩,⟨⟨(R u77 Z753 77),(R Z5092 u36 36),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1503 30),Z6302,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2651,Z7402,Z2651,Z2651⟩,Z3510⟩,⟨⟨(R Z933 u66 66),Z5431,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6665,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2854 u120 120),Z7563,(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3814⟩⟩,⟨⟨⟨Z346,Z4308,Z346,Z346⟩,⟨Z1173,(R (R Z5761 u36 36) u48 48),Z1173,Z1173⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),Z7025,(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R Z3102 u108 108)⟩,⟨⟨Z592,Z4600,Z592,Z592⟩,⟨(R u27 Z1364 27),Z6095,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2525 121),Z7164,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u8 Z779 8),(R Z5158 u48 48),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1521 30),Z6342,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2689,(R Z7447 u98 98),Z2689,Z2689⟩,Z3574⟩,⟨⟨Z985,(R Z5474 u48 48),Z985,Z985⟩,⟨(R u68 Z1854 68),Z6887,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2872 56),Z7659,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1031 68),Z5589,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u101 Z1996 101),Z6916,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2939 121),(R Z7739 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4400,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1209 8),(R Z5838 u48 48),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z2354 u38 38),Z7051,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u30 Z3178 30)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4704,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1394,Z6146,Z1394,Z1394⟩,⟨Z2582,Z7212,Z2582,Z2582⟩,Z3327⟩,⟨⟨(R Z829 u72 72),(R Z5297 u48 48),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1590 91),Z6474,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u56 Z2764 56),Z7488,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4172,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u30 (R u21 Z1100 21) 30),(R Z5636 u48 48),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u44 Z2128 44),Z6955,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2955 57),Z7794,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z495,Z4468,Z495,Z495⟩,⟨(R (R Z1250 u72 72) u120 120),Z6033,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2382,Z7090,Z2382,Z2382⟩,Z3232⟩,⟨⟨(R u77 Z704 77),(R Z5029 u48 48),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1427 91),(R Z6196 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2630,Z7262,Z2630,Z2630⟩,Z3410⟩,⟨⟨Z910,(R Z5379 u36 36),Z910,Z910⟩,⟨Z1651,(R Z6556 u98 98),Z1651,Z1651⟩,⟨Z2806,Z7536,Z2806,Z2806⟩,Z3750⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4256,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1140,Z5723,Z1140,Z1140⟩,⟨Z2211,(R Z6998 u98 98),Z2211,Z2211⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u91 Z544 91),Z4544,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 Z1324 30),Z6077,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2464,(R Z7133 u98 98),Z2464,Z2464⟩,Z3260⟩,⟨⟨Z758,Z5112,Z758,Z758⟩,⟨(R u30 Z1507 30),(R Z6311 u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u56 Z2658 56),Z7408,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3519⟩,⟨⟨(R u27 Z941 27),Z5441,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1737 u38 38),Z6682,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2858,(R Z7643 u98 98),Z2858,Z2858⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4328,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1183,(R Z5776 u36 36),Z1183,Z1183⟩,⟨(R u37 Z2284 37),Z7029,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z3111 57)⟩,⟨⟨Z603,Z4620,Z603,Z603⟩,⟨(R u27 Z1377 27),Z6101,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2547,Z7169,Z2547,Z2547⟩,Z3294⟩,⟨⟨(R u8 Z794 8),(R Z5165 u48 48),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u30 Z1526 30),(R Z6364 u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2699 u120 120),(R Z7451 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3603⟩,⟨⟨Z1004,(R Z5491 u48 48),Z1004,Z1004⟩,⟨(R u101 Z1889 101),Z6895,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2877 56),Z7676,(R u56 Z2877 56),(R u56 Z2877 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1035 68),Z5599,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z2000 101),Z6937,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2943 121),(R Z7757 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z471,Z4420,Z471,Z471⟩,⟨(R u56 Z1216 56),(R Z5850 u48 48),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2366,(R Z7072 u98 98),Z2366,Z2366⟩,Z3195⟩,⟨⟨Z684,Z4732,Z684,Z684⟩,⟨(R u27 Z1398 27),Z6154,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2591 u98 98),Z7232,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3373⟩,⟨⟨(R u65 Z866 65),Z5324,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1597 91),Z6484,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2786,Z7507,Z2786,Z2786⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4196,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5661,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2150,(R Z6972 u98 98),Z2150,Z2150⟩,⟨(R u121 Z2975 121),Z7840,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z504,(R Z4488 u48 48),Z504,Z504⟩,⟨Z1254,Z6041,Z1254,Z1254⟩,⟨(R (R Z2406 u39 39) u48 48),Z7094,(R (R Z2406 u39 39) u48 48),(R (R Z2406 u39 39) u48 48)⟩,Z3239⟩,⟨⟨Z712,(R Z5066 u48 48),Z712,Z712⟩,⟨Z1446,Z6214,Z1446,Z1446⟩,⟨Z2641,Z7282,Z2641,Z2641⟩,Z3463⟩,⟨⟨Z916,(R Z5390 u48 48),Z916,Z916⟩,⟨(R Z1655 u94 94),(R Z6562 u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u56 Z2813 56),Z7554,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3776⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4272,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z5736 u48 48),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2220 u108 108),Z7004,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z554 91),(R Z4556 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1349,Z6084,Z1349,Z1349⟩,⟨(R (R Z2482 u104 104) u108 108),Z7139,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3265⟩,⟨⟨(R u77 Z763 77),Z5125,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1511 30),Z6328,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2675,Z7425,Z2675,Z2675⟩,Z3525⟩,⟨⟨(R u91 Z967 91),(R Z5457 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1788 u36 36) u39 39),Z6696,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u56 Z2863 56),(R Z7649 u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4344 u48 48),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨(R Z1195 u85 85),(R Z5796 u48 48),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2310 101),Z7033,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u77 Z645 77),Z4644,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u91 Z1381 91),Z6109,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2554,Z7188,Z2554,Z2554⟩,Z3302⟩,⟨⟨Z807,(R Z5176 u48 48),Z807,Z807⟩,⟨(R u27 Z1559 27),Z6388,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7459,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3616⟩,⟨⟨(R Z1014 u4 4),Z5497,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1894 101),Z6899,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u57 Z2915 57),Z7680,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4064,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1021 68),(R (R Z5544 u36 36) u48 48),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1901 101),(R Z6907 u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7685,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),Z4368,(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R Z1200 u85 85),Z5816,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 (R u77 Z2320 77) 101),Z7039,(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u77 Z656 77),(R Z4668 u48 48),(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1387 91),Z6121,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2561,Z7198,Z2561,Z2561⟩,(R Z3312 u120 120)⟩,⟨⟨Z816,Z5190,Z816,Z816⟩,⟨(R u27 Z1570 27),(R Z6454 u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2732 101),Z7480,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4140,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5615 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z6944,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),(R Z7762 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z482,Z4436,Z482,Z482⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5872,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2374,Z7079,Z2374,Z2374⟩,(R Z3206 u94 94)⟩,⟨⟨Z689,Z4983,Z689,Z689⟩,⟨(R u27 Z1403 27),Z6165,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2613,Z7237,Z2613,Z2613⟩,Z3382⟩,⟨⟨Z896,Z5357,Z896,Z896⟩,⟨(R u30 Z1622 30),Z6492,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2799,(R Z7525 u98 98),Z2799,Z2799⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z175 68),(R Z4216 u36 36),(R u68 Z175 68),(R u68 Z175 68)⟩,⟨(R u30 Z1110 30),(R Z5691 u48 48),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2168 u98 98),Z6979,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2980 121),Z7851,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z511 u66 66),Z4512,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6048,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2418,Z7114,Z2418,Z2418⟩,Z3247⟩,⟨⟨Z749,Z5083,Z749,Z749⟩,⟨(R (R Z1495 u85 85) u94 94),Z6294,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2647,Z7290,Z2647,Z2647⟩,Z3496⟩,⟨⟨Z927,Z5409,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6594,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2850,Z7559,Z2850,Z2850⟩,Z3792⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4292,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u21 Z1152 21),(R Z5755 u36 36),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2233 44),Z7022,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3099 u108 108)⟩,⟨⟨Z565,(R Z4584 u36 36),Z565,Z565⟩,⟨Z1357,Z6092,Z1357,Z1357⟩,⟨(R u57 Z2490 57),Z7160,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u56 Z3273 56)⟩,⟨⟨Z770,(R Z5152 u36 36),Z770,Z770⟩,⟨(R u30 Z1518 30),Z6338,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2683,Z7432,Z2683,Z2683⟩,Z3564⟩,⟨⟨(R u91 Z979 91),(R Z5467 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1814,Z6712,Z1814,Z1814⟩,⟨(R u56 (R u40 Z2869 40) 56),Z7656,(R u56 (R u40 Z2869 40) 56),(R u56 (R u40 Z2869 40) 56)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4088,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1027 68),Z5574,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1941 101),Z6913,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2936 121),(R Z7736 u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z429 u13 13),Z4388,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u8 Z1204 8),(R Z5821 u48 48),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R Z2350 u38 38) u48 48),Z7047,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,(R u30 Z3173 30)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4688,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1391 91),(R Z6132 u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2574,Z7209,Z2574,Z2574⟩,Z3317⟩,⟨⟨(R Z825 u72 72),Z5283,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1584 91),Z6470,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2753,Z7485,Z2753,Z2753⟩,Z3642⟩⟩,⟨⟨⟨Z88,Z4160,Z88,Z88⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5623,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u121 Z2109 121),Z6950,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),(R Z7766 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z486,Z4452,Z486,Z486⟩,⟨Z1238,Z6030,Z1238,Z1238⟩,⟨Z2379,(R Z7085 u98 98),Z2379,Z2379⟩,(R Z3210 u94 94)⟩,⟨⟨(R u77 Z699 77),Z5010,(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1424 91),Z6185,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2623,(R Z7254 u98 98),Z2623,Z2623⟩,Z3392⟩,⟨⟨Z906,Z5364,Z906,Z906⟩,⟨Z1642,(R Z6550 u98 98),Z1642,Z1642⟩,⟨(R Z2803 u120 120),(R Z7529 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3746⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4244,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1133,Z5700,Z1133,Z1133⟩,⟨(R u44 Z2175 44),(R Z6995 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z529 27),(R Z4528 u48 48),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1307,(R Z6064 u98 98),Z1307,Z1307⟩,⟨Z2432,(R Z7128 u98 98),Z2432,Z2432⟩,Z3257⟩,⟨⟨(R u77 Z754 77),Z5093,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1504 30),Z6304,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u56 Z2652 56),Z7405,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3512⟩,⟨⟨(R Z934 u66 66),Z5432,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R (R Z1733 u36 36) u38 38),Z6666,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2855 u120 120),Z7564,(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4312,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1180,(R Z5763 u36 36),Z1180,Z1180⟩,⟨Z2276,Z7026,Z2276,Z2276⟩,(R Z3103 u108 108)⟩,⟨⟨(R u68 Z593 68),Z4604,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u27 Z1367 27),Z6096,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2529 121),Z7165,(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u8 Z785 8),Z5159,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1522 30),Z6344,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2693,(R Z7448 u98 98),Z2693,Z2693⟩,Z3575⟩,⟨⟨Z989,Z5479,Z989,Z989⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6889,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u56 (R u40 Z2873 40) 56),Z7673,(R u56 (R u40 Z2873 40) 56),(R u56 (R u40 Z2873 40) 56)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1032 68),Z5590,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1997 101),Z6932,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2940 121),(R Z7740 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4404,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u56 Z1210 56),(R Z5840 u48 48),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2355 u38 38) u48 48),Z7052,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3186⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨(R u27 Z1395 27),Z6147,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2585,Z7213,Z2585,Z2585⟩,Z3339⟩,⟨⟨Z830,Z5316,Z830,Z830⟩,⟨(R u91 Z1591 91),Z6478,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2766 56),(R Z7502 u98 98),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4180,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u21 Z1101 21),Z5654,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2130 44),Z6956,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2956 57),Z7834,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z497,Z4472,Z497,Z497⟩,⟨(R (R Z1251 u72 72) u120 120),Z6034,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2401,Z7091,Z2401,Z2401⟩,Z3233⟩,⟨⟨(R u77 Z706 77),Z5030,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1428 91),Z6198,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2632,Z7264,Z2632,Z2632⟩,Z3415⟩,⟨⟨Z911,(R Z5383 u48 48),Z911,Z911⟩,⟨Z1652,(R Z6558 u98 98),Z1652,Z1652⟩,⟨(R u56 Z2807 56),Z7537,(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3752⟩⟩,⟨⟨⟨Z247,Z4260,Z247,Z247⟩,⟨(R (R Z1142 u85 85) u94 94),Z5730,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2214,(R Z6999 u98 98),Z2214,Z2214⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4548,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u30 Z1325 30),Z6078,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2465,(R Z7134 u98 98),Z2465,Z2465⟩,Z3262⟩,⟨⟨Z759,(R Z5117 u36 36),Z759,Z759⟩,⟨(R u30 Z1508 30),(R Z6312 u98 98),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u56 Z2660 56),Z7409,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3521⟩,⟨⟨(R u27 Z945 27),Z5443,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,Z6690,Z1765,Z1765⟩,⟨(R u56 Z2860 56),(R Z7646 u98 98),(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3829⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4332 u36 36),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1184,(R Z5789 u48 48),Z1184,Z1184⟩,⟨(R Z2299 u13 13),Z7030,(R Z2299 u13 13),(R Z2299 u13 13)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u68 Z605 68),(R Z4624 u48 48),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1378 91),Z6102,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2548,Z7170,Z2548,Z2548⟩,Z3296⟩,⟨⟨(R Z800 u48 48),Z5171,(R Z800 u48 48),(R Z800 u48 48)⟩,⟨Z1553,Z6380,Z1553,Z1553⟩,⟨Z2700,(R Z7452 u98 98),Z2700,Z2700⟩,Z3613⟩,⟨⟨Z1011,(R Z5492 u48 48),Z1011,Z1011⟩,⟨(R u101 Z1890 101),Z6896,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u40 Z2878 40) 56),Z7677,(R u56 (R u40 Z2878 40) 56),(R u56 (R u40 Z2878 40) 56)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4124,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1037,Z5600,Z1037,Z1037⟩,⟨(R Z2009 u104 104),Z6940,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2944 121),(R Z7758 u98 98),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z475,Z4424,Z475,Z475⟩,⟨(R u56 (R u8 Z1217 8) 56),(R Z5851 u48 48),(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2367,Z7073,Z2367,Z2367⟩,Z3196⟩,⟨⟨(R u30 Z685 30),Z4910,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u27 Z1399 27),Z6156,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2592 u98 98),Z7233,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3375⟩,⟨⟨(R u65 Z872 65),Z5329,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1598 91),Z6485,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2788,Z7508,Z2788,Z2788⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4200,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1105 21),(R Z5669 u36 36),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2162,Z6973,Z2162,Z2162⟩,⟨(R u121 Z2976 121),Z7843,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z506 u66 66),Z4492,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6042,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2407 u39 39) u48 48),(R Z7108 u98 98),(R (R Z2407 u39 39) u48 48),(R (R Z2407 u39 39) u48 48)⟩,Z3240⟩,⟨⟨Z715,Z5076,Z715,Z715⟩,⟨Z1447,Z6222,Z1447,Z1447⟩,⟨Z2642,Z7284,Z2642,Z2642⟩,Z3472⟩,⟨⟨Z918,(R Z5400 u48 48),Z918,Z918⟩,⟨(R Z1656 u94 94),(R Z6564 u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u56 Z2815 56),Z7555,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4279,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5737 u48 48),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R Z2221 u108 108),Z7005,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3052⟩,⟨⟨(R u91 Z555 91),(R (R Z4564 u36 36) u48 48),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1353,Z6085,Z1353,Z1353⟩,⟨(R (R Z2483 u104 104) u108 108),Z7141,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u77 Z764 77),(R Z5128 u36 36),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u30 Z1512 30),Z6333,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2676,Z7428,Z2676,Z2676⟩,Z3536⟩,⟨⟨(R u91 Z970 91),Z5462,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1799,Z6701,Z1799,Z1799⟩,⟨(R u56 Z2864 56),(R Z7650 u98 98),(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u40 (R u8 Z362 8) 40),Z4348,(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R Z1196 u85 85),(R Z5797 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 (R u77 Z2311 77) 101),Z7034,(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u77 Z647 77),Z4648,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u91 Z1382 91),Z6110,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2557,Z7190,Z2557,Z2557⟩,Z3303⟩,⟨⟨Z809,(R Z5177 u48 48),Z809,Z809⟩,⟨(R u27 Z1560 27),Z6390,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7475,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩,⟨⟨(R Z1015 u4 4),Z5500,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1895 101),Z6900,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u57 Z2923 57),Z7681,(R u57 Z2923 57),(R u57 Z2923 57)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4068,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1022,(R Z5552 u48 48),Z1022,Z1022⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6908,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u121 Z2933 121),Z7686,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4372,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1201,(R Z5817 u48 48),Z1201,Z1201⟩,⟨(R u101 (R u77 Z2322 77) 101),Z7041,(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,Z3155⟩,⟨⟨(R u77 Z657 77),(R Z4672 u48 48),(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1388 91),Z6122,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2563,Z7199,Z2563,Z2563⟩,(R Z3314 u120 120)⟩,⟨⟨Z819,Z5192,Z819,Z819⟩,⟨(R u27 Z1571 27),(R Z6456 u98 98),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2734 101),Z7481,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5616 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z6945,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),(R Z7763 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z483,Z4440,Z483,Z483⟩,⟨Z1228,Z5882,Z1228,Z1228⟩,⟨Z2376,Z7080,Z2376,Z2376⟩,(R Z3207 u94 94)⟩,⟨⟨(R u30 Z690 30),Z4988,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1421 91),Z6168,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2616,(R Z7248 u98 98),Z2616,Z2616⟩,Z3384⟩,⟨⟨Z898,Z5358,Z898,Z898⟩,⟨Z1631,(R Z6534 u98 98),Z1631,Z1631⟩,⟨(R Z2800 u120 120),(R Z7526 u98 98),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4228 u48 48),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u30 Z1112 30),Z5693,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6980,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2981 121),Z7852,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4516 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6054,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2429,Z7115,Z2429,Z2429⟩,Z3251⟩,⟨⟨(R u77 Z751 77),Z5085,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1501 30),Z6296,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u56 Z2648 56),Z7399,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3508⟩,⟨⟨(R Z930 u66 66),Z5420,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6654,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2852,Z7561,Z2852,Z2852⟩,Z3810⟩⟩,⟨⟨⟨Z317,Z4296,Z317,Z317⟩,⟨(R u21 Z1162 21),(R Z5756 u36 36),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u44 Z2239 44),Z7023,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3100⟩,⟨⟨(R u44 Z578 44),(R Z4588 u36 36),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1358 u94 94),Z6093,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u121 Z2516 121),Z7161,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R u56 Z3275 56)⟩,⟨⟨Z775,(R Z5154 u36 36),Z775,Z775⟩,⟨(R u30 Z1519 30),Z6340,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2687,Z7433,Z2687,Z2687⟩,Z3568⟩,⟨⟨(R u91 Z980 91),(R Z5468 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1815,Z6884,Z1815,Z1815⟩,⟨(R u56 Z2870 56),Z7657,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1028,Z5587,Z1028,Z1028⟩,⟨(R (R Z1957 u98 98) u104 104),Z6914,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R u121 Z2937 121),(R Z7737 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4392,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1207 8),Z5825,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R (R Z2351 u38 38) u48 48),Z7049,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,(R u30 Z3174 30)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4692,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1392 91),Z6136,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2578,Z7210,Z2578,Z2578⟩,Z3321⟩,⟨⟨(R Z827 u72 72),(R Z5295 u48 48),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1585 91),Z6472,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2754 56),Z7486,(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4164 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1098 21),Z5630,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2112,Z6953,Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R Z7768 u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z488,Z4460,Z488,Z488⟩,⟨(R Z1248 u72 72),Z6031,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2380,Z7086,Z2380,Z2380⟩,Z3211⟩,⟨⟨(R u77 Z701 77),(R (R Z5014 u36 36) u48 48),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1425 91),Z6186,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2626,(R Z7255 u98 98),Z2626,Z2626⟩,Z3394⟩,⟨⟨Z908,(R Z5366 u48 48),Z908,Z908⟩,⟨Z1649,(R Z6552 u98 98),Z1649,Z1649⟩,⟨Z2804,Z7533,Z2804,Z2804⟩,Z3747⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z4248,(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨Z1134,(R (R Z5710 u36 36) u48 48),Z1134,Z1134⟩,⟨(R u44 Z2179 44),(R Z6996 u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4532,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u30 Z1318 30),Z6066,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2433,(R Z7131 u98 98),Z2433,Z2433⟩,Z3258⟩,⟨⟨Z755,Z5094,Z755,Z755⟩,⟨(R u30 Z1505 30),(R Z6309 u98 98),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u56 Z2654 56),Z7406,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3515⟩,⟨⟨(R Z935 u66 66),(R Z5436 u48 48),(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6668,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2856 u120 120),Z7565,(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3817⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4320,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1181,(R (R Z5771 u36 36) u48 48),Z1181,Z1181⟩,⟨(R u37 Z2278 37),Z7027,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3105⟩,⟨⟨(R u68 Z596 68),Z4612,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u27 Z1368 27),Z6098,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2537,Z7167,Z2537,Z2537⟩,Z3291⟩,⟨⟨(R u8 Z788 8),Z5162,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u30 Z1524 30),Z6354,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R Z2695 u120 120),(R Z7449 u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3577⟩,⟨⟨Z993,(R Z5481 u48 48),Z993,Z993⟩,⟨(R u37 Z1885 37),(R Z6891 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 (R u40 Z2875 40) 56),Z7674,(R u56 (R u40 Z2875 40) 56),(R u56 (R u40 Z2875 40) 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1033,(R Z5591 u48 48),Z1033,Z1033⟩,⟨(R u101 Z1998 101),Z6934,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2941 121),(R Z7755 u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4412,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5841 u48 48),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2356,Z7068,Z2356,Z2356⟩,Z3187⟩,⟨⟨Z682,Z4724,Z682,Z682⟩,⟨(R u27 Z1396 27),Z6148,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2588 u98 98),(R Z7228 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5318,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1592 91),Z6480,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2768 56),Z7503,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4184,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u21 Z1102 21),Z5655,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2132 44),Z6957,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u121 Z2973 121),Z7836,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z498,(R Z4476 u36 36),Z498,Z498⟩,⟨(R (R Z1252 u72 72) u120 120),Z6035,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2403 u39 39) u48 48),Z7092,(R (R Z2403 u39 39) u48 48),(R (R Z2403 u39 39) u48 48)⟩,Z3234⟩,⟨⟨Z708,(R Z5039 u48 48),Z708,Z708⟩,⟨(R u91 Z1429 91),Z6209,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2633,Z7279,Z2633,Z2633⟩,Z3417⟩,⟨⟨Z913,Z5388,Z913,Z913⟩,⟨(R Z1653 u94 94),(R Z6560 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u56 Z2808 56),Z7552,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3754⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4264,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1143 u85 85) u94 94),Z5731,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2217 u108 108),(R Z7000 u98 98),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4552,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1331,Z6080,Z1331,Z1331⟩,⟨Z2471,(R Z7135 u98 98),Z2471,Z2471⟩,Z3263⟩,⟨⟨Z760,Z5118,Z760,Z760⟩,⟨(R u30 Z1509 30),Z6325,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2662,Z7410,Z2662,Z2662⟩,Z3522⟩,⟨⟨(R u27 Z954 27),Z5448,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6692,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u56 Z2861 56),(R Z7647 u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4336,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1193,Z5790,Z1193,Z1193⟩,⟨(R u101 Z2304 101),Z7031,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u68 Z608 68),Z4628,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1379 91),Z6103,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2551,Z7171,Z2551,Z2551⟩,Z3297⟩,⟨⟨Z804,(R Z5172 u48 48),Z804,Z804⟩,⟨(R u27 Z1554 27),Z6382,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z7455,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩,⟨⟨(R Z1012 u4 4),(R Z5493 u48 48),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1891 101),Z6897,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u40 Z2879 40) 56),Z7678,(R u56 (R u40 Z2879 40) 56),(R u56 (R u40 Z2879 40) 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4128,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u21 Z1044 21),(R Z5601 u48 48),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2064,Z6941,Z2064,Z2064⟩,⟨(R u121 Z2945 121),(R Z7759 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z478,Z4428,Z478,Z478⟩,⟨(R u8 Z1218 8),Z5854,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2368,Z7076,Z2368,Z2368⟩,Z3198⟩,⟨⟨Z686,Z4960,Z686,Z686⟩,⟨(R u27 Z1400 27),Z6158,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2593 u98 98),Z7234,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3376⟩,⟨⟨(R Z878 u85 85),(R Z5333 u48 48),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1606,Z6486,Z1606,Z1606⟩,⟨Z2796,Z7509,Z2796,Z2796⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4204,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1106 30),(R Z5670 u36 36),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6976,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2977 121),Z7846,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z507 u66 66),Z4496,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6043,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2414,Z7109,Z2414,Z2414⟩,Z3241⟩,⟨⟨(R Z723 u94 94),Z5077,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 (R u21 Z1449 21) 30),Z6224,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2644,Z7286,Z2644,Z2644⟩,Z3488⟩,⟨⟨Z920,(R Z5401 u48 48),Z920,Z920⟩,⟨Z1657,Z6578,Z1657,Z1657⟩,⟨Z2824,Z7556,Z2824,Z2824⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4280,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R Z1147 u94 94),Z5750,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2222,Z7006,Z2222,Z2222⟩,Z3074⟩,⟨⟨(R u91 Z557 91),(R Z4568 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1354 u94 94),Z6086,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2485 u104 104),Z7142,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3268⟩,⟨⟨(R u77 Z765 77),Z5135,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u30 Z1513 30),Z6334,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2677,Z7429,Z2677,Z2677⟩,Z3539⟩,⟨⟨(R u91 Z971 91),(R Z5464 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1801,Z6704,Z1801,Z1801⟩,⟨(R u56 (R u40 Z2865 40) 56),(R Z7651 u98 98),(R u56 (R u40 Z2865 40) 56),(R u56 (R u40 Z2865 40) 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u40 (R u8 Z363 8) 40),Z4352,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R Z1197 u85 85),(R Z5799 u48 48),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2313 101),Z7035,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z648 77),(R Z4652 u48 48),(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u91 Z1383 91),Z6112,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2558,(R Z7192 u98 98),Z2558,Z2558⟩,Z3306⟩,⟨⟨Z810,Z5178,Z810,Z810⟩,⟨(R u27 Z1564 27),Z6393,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7476,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3620⟩,⟨⟨Z1016,(R Z5514 u48 48),Z1016,Z1016⟩,⟨(R u101 Z1896 101),Z6902,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u57 Z2929 57),Z7682,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4072,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1025 68),Z5557,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1939 101),Z6911,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2934 121),Z7687,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z406,Z4380,Z406,Z406⟩,⟨Z1202,(R Z5818 u48 48),Z1202,Z1202⟩,⟨Z2329,(R Z7043 u98 98),Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u77 Z660 77),Z4676,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1389 91),Z6124,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2568,Z7200,Z2568,Z2568⟩,(R Z3315 u120 120)⟩,⟨⟨Z822,(R Z5272 u36 36),Z822,Z822⟩,⟨(R u27 Z1572 27),Z6460,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2738 101),Z7483,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4148,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5617,Z1095,Z1095⟩,⟨(R u121 Z2102 121),Z6947,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),(R Z7764 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z484,(R Z4444 u48 48),Z484,Z484⟩,⟨Z1229,Z5894,Z1229,Z1229⟩,⟨Z2377,Z7081,Z2377,Z2377⟩,(R Z3208 u94 94)⟩,⟨⟨(R u30 Z691 30),Z4989,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u91 Z1422 91),Z6173,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2618,(R Z7251 u98 98),Z2618,Z2618⟩,Z3388⟩,⟨⟨Z901,Z5360,Z901,Z901⟩,⟨Z1640,(R Z6546 u98 98),Z1640,Z1640⟩,⟨(R Z2801 u120 120),(R Z7527 u98 98),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3742⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4232,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u30 Z1113 30),Z5695,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2170,Z6981,Z2170,Z2170⟩,(R u121 Z2982 121)⟩,⟨⟨(R u27 Z524 27),Z4520,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6056,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2430,Z7116,Z2430,Z2430⟩,Z3252⟩,⟨⟨(R u77 Z752 77),Z5086,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u30 Z1502 30),Z6301,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2649,(R Z7401 u98 98),Z2649,Z2649⟩,Z3509⟩,⟨⟨(R Z932 u66 66),(R Z5424 u48 48),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6662,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2853 u120 120),Z7562,(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z4304,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u21 Z1164 21),(R Z5759 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),Z7024,(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u44 Z581 44),(R Z4596 u48 48),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u27 Z1362 27),Z6094,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u121 Z2523 121),Z7163,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3277⟩,⟨⟨Z777,(R Z5155 u36 36),Z777,Z777⟩,⟨(R u30 Z1520 30),Z6341,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2688,(R Z7444 u98 98),Z2688,Z2688⟩,Z3572⟩,⟨⟨(R u91 Z982 91),(R Z5470 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1817,Z6886,Z1817,Z1817⟩,⟨(R u56 (R u40 Z2871 40) 56),Z7658,(R u56 (R u40 Z2871 40) 56),(R u56 (R u40 Z2871 40) 56)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4096 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u68 Z1029 68),(R Z5588 u36 36),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u101 Z1995 101),Z6915,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2938 121),(R Z7738 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R Z4396 u48 48),(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R u56 Z1208 56),Z5831,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2353 u38 38) u48 48),Z7050,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,(R u30 Z3177 30)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4700,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1393 91),Z6145,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2580,Z7211,Z2580,Z2580⟩,Z3326⟩,⟨⟨(R Z828 u72 72),(R Z5296 u48 48),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1586 91),Z6473,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2755 56),Z7487,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1099 21),(R Z5632 u48 48),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2117,Z6954,Z2117,Z2117⟩,⟨(R u57 Z2954 57),Z7784,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z491,Z4464,Z491,Z491⟩,⟨(R Z1249 u120 120),Z6032,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2381,Z7089,Z2381,Z2381⟩,Z3219⟩,⟨⟨(R u77 Z702 77),(R Z5022 u48 48),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1426 91),(R Z6194 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2627,(R Z7256 u98 98),Z2627,Z2627⟩,Z3403⟩,⟨⟨Z909,(R Z5376 u36 36),Z909,Z909⟩,⟨Z1650,(R Z6554 u98 98),Z1650,Z1650⟩,⟨(R Z2805 u120 120),Z7535,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3749⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4252,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨Z1137,(R Z5718 u48 48),Z1137,Z1137⟩,⟨Z2207,(R Z6997 u98 98),Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4536,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u30 Z1319 30),Z6068,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2434,(R Z7132 u98 98),Z2434,Z2434⟩,Z3259⟩,⟨⟨Z757,Z5101,Z757,Z757⟩,⟨(R u30 Z1506 30),(R Z6310 u98 98),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2656,Z7407,Z2656,Z2656⟩,Z3517⟩,⟨⟨Z936,Z5437,Z936,Z936⟩,⟨(R (R Z1735 u36 36) u38 38),Z6676,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2857 u120 120),Z7566,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4324,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1182,(R Z5774 u36 36),Z1182,Z1182⟩,⟨(R u37 Z2281 37),Z7028,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u68 Z602 68),Z4616,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u27 Z1371 27),Z6100,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2541,Z7168,Z2541,Z2541⟩,Z3293⟩,⟨⟨(R u8 Z791 8),Z5163,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u30 Z1525 30),Z6356,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R Z2698 u120 120),(R Z7450 u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3602⟩,⟨⟨Z1002,Z5482,Z1002,Z1002⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6892,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨(R u56 (R u40 Z2876 40) 56),Z7675,(R u56 (R u40 Z2876 40) 56),(R u56 (R u40 Z2876 40) 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1034 68),Z5596,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1999 101),(R Z6936 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2942 121),(R Z7756 u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z459,Z4416,Z459,Z459⟩,⟨Z1212,(R Z5845 u48 48),Z1212,Z1212⟩,⟨Z2358,Z7070,Z2358,Z2358⟩,Z3192⟩,⟨⟨(R u30 Z683 30),Z4728,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1397 27),Z6153,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2590 u98 98),Z7229,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3372⟩,⟨⟨(R u65 Z859 65),Z5322,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1596 91),Z6482,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),Z7506,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3665⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4188,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u30 (R u21 Z1103 21) 30),(R Z5656 u48 48),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2135,Z6958,Z2135,Z2135⟩,⟨(R u121 Z2974 121),Z7837,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z501,Z4480,Z501,Z501⟩,⟨(R (R Z1253 u72 72) u120 120),Z6036,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R (R Z2404 u39 39) u48 48),Z7093,(R (R Z2404 u39 39) u48 48),(R (R Z2404 u39 39) u48 48)⟩,Z3236⟩,⟨⟨Z710,Z5058,Z710,Z710⟩,⟨(R u91 Z1430 91),Z6210,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2639,Z7280,Z2639,Z2639⟩,Z3460⟩,⟨⟨Z914,Z5389,Z914,Z914⟩,⟨(R Z1654 u94 94),(R Z6561 u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u56 Z2811 56),Z7553,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z4268,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R Z1144 u85 85),(R Z5735 u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2219 u108 108),Z7003,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z550 91),(R Z4555 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨Z2477,(R Z7136 u98 98),Z2477,Z2477⟩,Z3264⟩,⟨⟨(R u77 Z761 77),Z5124,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u30 Z1510 30),Z6326,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u56 Z2665 56),(R Z7424 u98 98),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3524⟩,⟨⟨(R u91 Z964 91),Z5452,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6693,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u56 (R u40 Z2862 40) 56),(R Z7648 u98 98),(R u56 (R u40 Z2862 40) 56),(R u56 (R u40 Z2862 40) 56)⟩,Z3832⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4340,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1194,Z5794,Z1194,Z1194⟩,⟨(R u101 Z2307 101),Z7032,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z614 u108 108),Z4640,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1380 91),Z6104,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2553,Z7172,Z2553,Z2553⟩,Z3300⟩,⟨⟨Z806,(R Z5175 u48 48),Z806,Z806⟩,⟨(R u27 Z1558 27),Z6386,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2708 37),Z7458,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3615⟩,⟨⟨(R Z1013 u4 4),Z5496,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1892 101),Z6898,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2881 56),Z7679,(R u56 Z2881 56),(R u56 Z2881 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5606,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2076 57),Z6942,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2946,(R Z7760 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z480,(R Z4432 u36 36),Z480,Z480⟩,⟨(R u56 Z1219 56),Z5860,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2369,Z7077,Z2369,Z2369⟩,Z3201⟩,⟨⟨(R u30 Z687 30),Z4979,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1401 27),Z6160,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2594,Z7235,Z2594,Z2594⟩,Z3378⟩,⟨⟨Z883,Z5334,Z883,Z883⟩,⟨(R u30 Z1620 30),Z6488,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2797,Z7510,Z2797,Z2797⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4208,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,(R Z5673 u48 48),Z1108,Z1108⟩,⟨(R (R Z2165 u98 98) u108 108),Z6977,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7847,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4504,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6044,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2415,Z7112,Z2415,Z2415⟩,Z3245⟩,⟨⟨Z724,Z5079,Z724,Z724⟩,⟨(R u30 (R u21 Z1456 21) 30),Z6225,(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨Z2645,Z7287,Z2645,Z2645⟩,Z3491⟩,⟨⟨Z922,Z5403,Z922,Z922⟩,⟨(R Z1658 u94 94),Z6588,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2845,Z7557,Z2845,Z2845⟩,Z3786⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4284,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1148,Z5751,Z1148,Z1148⟩,⟨(R u44 Z2226 44),Z7007,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3089⟩,⟨⟨(R u91 Z558 91),(R Z4572 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1355 u94 94),Z6088,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7158,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u77 Z766 77),Z5139,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1515 30),Z6336,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2681,Z7430,Z2681,Z2681⟩,Z3543⟩,⟨⟨(R u91 Z973 91),(R Z5465 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1811,Z6706,Z1811,Z1811⟩,⟨(R u56 (R u40 Z2867 40) 56),Z7654,(R u56 (R u40 Z2867 40) 56),(R u56 (R u40 Z2867 40) 56)⟩,Z3841⟩⟩,⟨⟨⟨(R u40 (R u8 Z368 8) 40),Z4360,(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R Z1198 u85 85),Z5805,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2316 101),Z7036,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u77 Z650 77),(R Z4656 u48 48),(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u91 Z1384 91),Z6113,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2559,Z7193,Z2559,Z2559⟩,Z3309⟩,⟨⟨Z813,Z5180,Z813,Z813⟩,⟨(R u27 Z1565 27),Z6394,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7477,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3632⟩,⟨⟨(R u68 Z1018 68),(R Z5525 u48 48),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1898 101),Z6903,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2930 121),Z7683,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34650 ok34650)
