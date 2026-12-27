import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s33706 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 3825541129) (lf 1008923973939626070) (lf 3825541129) (lf 3825541129)) (node (lf 1513271053890756680) (lf 720660606197432346) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1007733) (lf 103363623043086) (lf 1007733) (lf 1007733))) (node (node (lf 927837190414786694) (lf 963877532842246168) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16443220149) (lf 9371909845535072895004) (lf 16443220149) (lf 16443220149)) (node (lf 1794139) (lf 135802840907844) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 9445615755937240875034) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715631349897) (lf 1080971125033140276) (lf 101715631349897) (lf 101715631349897)) (node (lf 139101174472885) (lf 9298276001523035996206) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313249) (lf 16577822800) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889525345) (lf 107764757430340) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 7010483411371519295630) (lf 1117024662070427760) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463588810818) (lf 9150621013826612281444) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 7583899689) (lf 1071953477465128968) (lf 7583899689) (lf 7583899689)) (node (lf 3522841) (lf 990899676335620164) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (node (lf 61026049777679) (lf 1144040758854008934) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510330785989) (lf 1071941381091909658) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 999877188910628878) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 1237139) (lf 1237139)) (node (lf 1466535) (lf 9298275991627431346204) (lf 1466535) (lf 1466535)) (node (lf 1810525) (lf 16577822908) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 1062971568185655322) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 981871590655615122) (lf 963877535526600768) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 9371954901322555981888) (lf 8523341871) (lf 8523341871)) (node (lf 6913040483) (lf 1153057309057876060) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 120958090969158) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10625756950164884652056) (lf 1116978479159509020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120453701) (lf 135805658841139) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925347) (lf 74772159971336) (lf 1925347) (lf 1925347)) (node (lf 3424565) (lf 9445732872617296904260) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 131403384938639) (lf 6862945485923151052828) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672278) (lf 129753110470688) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 1153051256509431822) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 1116999920575774750) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 8265006128515753967656) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344028) (lf 129755526389828) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9335178535360133824700) (lf 990895282852692000) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12684894365) (lf 1144024264971190339) (lf 12684894365) (lf 12684894365)) (node (lf 11806492703664705568800) (lf 9150611991234194735176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008066820260036) (lf 8117206978352254140424) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482761497348356702400) (lf 1153043562209738846) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 106113677861009) (lf 1116985076229275688) (lf 106113677861009) (lf 106113677861009)) (node (lf 1794253) (lf 98415418064904) (lf 1794253) (lf 1794253)) (node (lf 62129856897071) (lf 8781650052977196253192) (lf 62129856897071) (lf 62129856897071)) (node (lf 3440961) (lf 130857722298438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7379454313395251101828) (lf 109964250185800) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1080969475564880016) (lf 9150395794262824747036) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101239497) (lf 16577331280) (lf 15101239497) (lf 15101239497)) (node (lf 8658034745) (lf 990888685380272154) (lf 8658034745) (lf 8658034745))) (node (node (lf 1261038684137005078) (lf 878307492130979886) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11585104751532957909018) (lf 8486529186987256873000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699579551) (lf 15839158342) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881518900173848766) (lf 1071944679626948640) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357615255) (lf 1144031966183538774) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197695665) (lf 9150666041026793046100) (lf 141300197695665) (lf 141300197695665)) (node (lf 6913040457) (lf 846764700002942984) (lf 6913040457) (lf 6913040457)) (node (lf 3178765) (lf 120958896275536) (lf 3178765) (lf 3178765))) (node (node (lf 1315106070263562274) (lf 1035933477075992640) (lf 1315106070263562274) (lf 1315106070263562274)) (node (lf 5436465167) (lf 806232303759261710) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762365821102) (lf 720654010402734094) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3178833) (lf 1071986468451106908) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1161964990027153414) (lf 3277151) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 828759099802173576) (lf 1035951069262037088) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430134419) (lf 98418103107610) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 129754989707278) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 97316511015049) (lf 1080971123154092056) (lf 97316511015049) (lf 97316511015049)) (node (lf 466967) (lf 9371954881531346681884) (lf 466967) (lf 466967)) (node (lf 6376087635) (lf 12617121843) (lf 6376087635) (lf 6376087635)) (node (lf 16846119099) (lf 129752707416090) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269787) (lf 878307492936286266) (lf 1269787) (lf 1269787)) (node (lf 1135012671898730676) (lf 9372026952319524274228) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976316379168) (lf 135805658841168) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70926621089857) (lf 122058408591454) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 8191210140627843072142) (lf 1144050657881211000) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670172896167502018) (lf 9150666050922397696102) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13282196221107966115880) (lf 103363220471816) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3293467) (lf 1153029265336877124) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1006706695) (lf 3408249) (lf 1006706695) (lf 1006706695)) (node (lf 11879702695) (lf 1135043455203901560) (lf 11879702695) (lf 11879702695)) (node (lf 16443482325) (lf 135801498501152) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 990869989521752078) (lf 8121131093) (lf 8121131093))) (node (node (lf 12147957907) (lf 1135014318951071772) (lf 12147957907) (lf 12147957907)) (node (lf 2023615) (lf 9297942726354516951070) (lf 2023615) (lf 2023615)) (node (lf 68725987057693) (lf 140754065784960) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719037) (lf 103365905481760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1286173) (lf 1080971125838446656) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 9298276011418640646208) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 1153057309192093790) (lf 15369789603) (lf 15369789603)) (node (lf 141304224686305) (lf 140749300564038) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88521357631633) (lf 963857191340261406) (lf 88521357631633) (lf 88521357631633)) (node (lf 44535120453641) (lf 1112473779482869768) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091621) (lf 1071931485487415304) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408183) (lf 120952453726278) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188989885655097350) (lf 3441023) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 97318524493969) (lf 8412471988117571960860) (lf 97318524493969) (lf 97318524493969)) (node (lf 14967038103) (lf 1153057305031344160) (lf 14967038103) (lf 14967038103)) (node (lf 16443547829) (lf 7231844337501482516506) (lf 16443547829) (lf 16443547829))) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 8486403086197690269736) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1112519962998456388) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 1153024869438324768) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 990895282853224602) (lf 1026937276360065108) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115691421873) (lf 9371981927318366765128) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024071) (lf 5903651732698609958920) (lf 6913024071) (lf 6913024071)) (node (lf 3318163) (lf 107764756561988) (lf 3318163) (lf 3318163))) (node (node (lf 7084274890716363292816) (lf 1116988374764159022) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1925327) (lf 135798813491208) (lf 1925327) (lf 1925327)) (node (lf 69826438324271) (lf 9445804897225986129928) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195205) (lf 129757136781392) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2195484) (lf 125357412974692) (lf 2195484) (lf 2195484)) (node (lf 434227) (lf 9150422815860589019164) (lf 434227) (lf 434227)) (node (lf 14295834777) (lf 122057602613299) (lf 14295834777) (lf 14295834777)) (node (lf 17249018041) (lf 882808891392950298) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780631) (lf 1026927929101942830) (lf 10805780631) (lf 10805780631)) (node (lf 16845873339) (lf 9150620980841263448104) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161129118) (lf 135805658841158) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023841393) (lf 129753110151200) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88521357582479) (lf 1117015865977405536) (lf 88521357582479) (lf 88521357582479)) (node (lf 9445602264933595545760) (lf 9372081013107238862932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584145449) (lf 8117288043145546956808) (lf 7584145449) (lf 7584145449)) (node (lf 3293453) (lf 140750105870416) (lf 3293453) (lf 3293453))) (node (node (lf 6912598055) (lf 1144019868133081152) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 1112496869630050318) (lf 7449862223) (lf 7449862223)) (node (lf 8657969263) (lf 8781370833098833657870) (lf 8657969263) (lf 8657969263)) (node (lf 3293521) (lf 9445804944504986124382) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 828759099802173576) (lf 1144037460319125600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12544308438262509879364) (lf 135800021368858) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 882783597659455502) (lf 2007251) (lf 2007251))) (node (node (lf 96766755192968) (lf 878288799225069596) (lf 96766755192968) (lf 96766755192968)) (node (lf 516119) (lf 9298185919634883772444) (lf 516119) (lf 516119)) (node (lf 16846135515) (lf 120958896275507) (lf 16846135515) (lf 16846135515)) (node (lf 1711438235534573684) (lf 999883785980477466) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10404368998033204142098) (lf 1008913531397734458) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362592315) (lf 9298113878533520130106) (lf 4362592315) (lf 4362592315)) (node (lf 17248821471) (lf 999920075568562268) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002353) (lf 107763951255620) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 35736342749213) (lf 1116976280136253464) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 9298276037806919712880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630370142700265570) (lf 1071960074534895624) (lf 1630370142700265570) (lf 1630370142700265570)) (node (lf 3490079) (lf 1071964470836330564) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 97318524477583) (lf 9150395792063801491480) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007253) (lf 135800424022048) (lf 2007253) (lf 2007253)) (node (lf 8389566517) (lf 1152999578523009038) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670937) (lf 878307491057238046) (lf 14295670937) (lf 14295670937)) (node (lf 9076653869361316282518) (lf 9298194927933650157598) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861148) (lf 107764152664132) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664527069) (lf 990888685782925344) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6241394717) (lf 954873085252239432) (lf 6241394717) (lf 6241394717)) (node (lf 17114325179) (lf 9150539933640156676168) (lf 17114325179) (lf 17114325179)) (node (lf 827461) (lf 1153052355081388083) (lf 827461) (lf 827461)) (node (lf 141303956250817) (lf 130853695766608) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 106113677910161) (lf 1134993977180651550) (lf 106113677910161) (lf 106113677910161)) (node (lf 4899512329) (lf 96766150467592) (lf 4899512329) (lf 4899512329)) (node (lf 1080994218402152652) (lf 129751499538440) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3359035) (lf 140746078945350) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325703) (lf 107212853870620) (lf 92919001325703) (lf 92919001325703)) (node (lf 132503030849681) (lf 9297915703657241051164) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711868629) (lf 107764153450564) (lf 16711868629) (lf 16711868629)) (node (lf 974951) (lf 8191075029336124031002) (lf 974951) (lf 974951))) (node (node (lf 10671546503) (lf 963877533915988008) (lf 10671546503) (lf 10671546503)) (node (lf 12953526441) (lf 9371846801737359360040) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 12013142086) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358985951) (lf 8191237162221244547104) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 18144022421519) (lf 1135023667417153620) (lf 18144022421519) (lf 18144022421519)) (node (lf 141300197744817) (lf 9298276015816687157320) (lf 141300197744817) (lf 141300197744817)) (node (lf 108203214782563297027211302) (lf 693629114103578632) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 1071964476071067716) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671490523280) (lf 1035926880006225972) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1053962173398220994) (lf 999873890375589896) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 132507192058063) (lf 7231817309306648477710) (lf 132507192058063) (lf 132507192058063)) (node (lf 3162439) (lf 1071978764487606352) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1216014783430770703) (lf 138551552508028) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1482931) (lf 9150485866255372320796) (lf 1482931) (lf 1482931)) (node (lf 16711950489) (lf 15839133815) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 999902481704796186) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780631) (lf 1135014320159031342) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 9298239969427482083368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690051153) (lf 120958292295760) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023808609) (lf 1062970469076664352) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 122608365609119) (lf 1080989267981631588) (lf 122608365609119) (lf 122608365609119)) (node (lf 1597507) (lf 9298185957018279116896) (lf 1597507) (lf 1597507)) (node (lf 8121098341) (lf 9445453616455050592264) (lf 8121098341) (lf 8121098341)) (node (lf 3244303) (lf 1153042463503417436) (lf 3244303) (lf 3244303))) (node (node (lf 15503532199) (lf 1080973871396290632) (lf 15503532199) (lf 15503532199)) (node (lf 14966972559) (lf 135799216144398) (lf 14966972559) (lf 14966972559)) (node (lf 141303419363565) (lf 96766553276430) (lf 141303419363565) (lf 141303419363565)) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 15704998062) (lf 1144039659342381156) (lf 15704998062) (lf 15704998062)) (node (lf 1531287651155091524) (lf 990890334647713818) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2056419) (lf 8781532962685419290638) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 878307490923020316) (lf 1204243) (lf 1204243)) (node (lf 1515687) (lf 9371981903129110954012) (lf 1515687) (lf 1515687)) (node (lf 14967070875) (lf 122058408616030) (lf 14967070875) (lf 14967070875)) (node (lf 1711438235534524508) (lf 8191345245313766752282) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 102815008792731) (lf 1135014320964337722) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 9371846814931498893376) (lf 4228341807) (lf 4228341807)) (node (lf 15101304993) (lf 1071977664975962163) (lf 15101304993) (lf 15101304993)) (node (lf 141304358969569) (lf 129755526856772) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 53330676293663) (lf 900805697045331996) (lf 53330676293663) (lf 53330676293663)) (node (lf 98530627489893313900199942) (lf 135799215906830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941739) (lf 8117450172732132589576) (lf 1941739) (lf 1941739)) (node (lf 3408175) (lf 8781641078763290329156) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79187223900077411688054791) (lf 3391869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 16040452263) (lf 7895918118056491204636) (lf 16040452263) (lf 16040452263)) (node (lf 16443416773) (lf 1112510064977739808) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 9445723835731228196878) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087519273106) (lf 1008913529518686238) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218653) (lf 999906881429028932) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345131228) (lf 1153018272368558112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682651) (lf 1035937878545055816) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 792711608869699592) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 9482770506747171700928) (lf 1071977669405294684) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 106113677893785) (lf 954855489643642920) (lf 106113677893785) (lf 106113677893785)) (node (lf 745551) (lf 103366106611720) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 1062970467466051592) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 1153042459476590662) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110512261177481) (lf 107214464483380) (lf 110512261177481) (lf 110512261177481)) (node (lf 132504104607889) (lf 9297942725255005323292) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101255833) (lf 16577331270) (lf 15101255833) (lf 15101255833)) (node (lf 2023655) (lf 103365905432602) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1080971124227833896) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9371900844932887904296) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 135804450734150) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204578824415) (lf 87966299504672) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52228882882575) (lf 1035945575126450262) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557105825) (lf 9298185950421209350228) (lf 106115557105825) (lf 106115557105825)) (node (lf 135255904018598) (lf 1062934183581794312) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178761) (lf 122058407919686) (lf 3178761) (lf 3178761))) (node (node (lf 335907) (lf 1116994971833925690) (lf 335907) (lf 335907)) (node (lf 1695823) (lf 1071955126732570632) (lf 1695823) (lf 1695823)) (node (lf 140203773255855) (lf 1062934183984447502) (lf 140203773255855) (lf 140203773255855)) (node (lf 3162443) (lf 1153052355081388112) (lf 3162443) (lf 3162443)))) (node (node (node (lf 113811198713999) (lf 878300893584719896) (lf 113811198713999) (lf 113811198713999)) (node (lf 1482805) (lf 8855392004271011168284) (lf 1482805) (lf 1482805)) (node (lf 1117015867253227672) (lf 140749502283904) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8255266875) (lf 882790194058133530) (lf 8255266875) (lf 8255266875))) (node (node (lf 1319065) (lf 963877534721294388) (lf 1319065) (lf 1319065)) (node (lf 103916399665309) (lf 8855392014166615818286) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332689952801) (lf 135804584968272) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023611969) (lf 8781650066171335786528) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 122606218076303) (lf 1080990367493259366) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 9372026976508780085344) (lf 1728707) (lf 1728707)) (node (lf 8120999977) (lf 96766150705160) (lf 8120999977) (lf 8120999977)) (node (lf 3375385) (lf 130857722937454) (lf 3375385) (lf 3375385))) (node (node (lf 15503581351) (lf 1008922874427998292) (lf 15503581351) (lf 15503581351)) (node (lf 12396716473473078771784) (lf 129754385727502) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140753663541484) (lf 129754184400910) (lf 140753663541484) (lf 140753663541484)) (lf 3424599))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 335881) (lf 1117010364996714582) (lf 335881) (lf 335881)) (node (lf 5839167571) (lf 806232304564568090) (lf 5839167571) (lf 5839167571)) (node (lf 958563) (lf 103363623125006) (lf 958563) (lf 958563))) (node (node (lf 927837191354318991) (lf 1008913529116033048) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925874) (lf 8412724189696705167388) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376104027) (lf 12617039923) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 84667764621338) (lf 17114816747) (lf 17114816747))) (node (node (lf 10805780617) (lf 1116999922052169780) (lf 10805780617) (lf 10805780617)) (node (lf 139101174472861) (lf 8486403092794760036404) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010214945) (lf 130849266335795) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889525313) (lf 12617908294) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 8191075032088930599054) (lf 1135039060579942512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1459221259681833026) (lf 9298194966416557129828) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 8120770601) (lf 1153018270757945352) (lf 8120770601) (lf 8120770601)) (node (lf 3162395) (lf 999906875724578884) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 3539315) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585039) (lf 1117024658647875696) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832804051) (lf 1112519960179884058) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 129751902109710) (lf 2007157) (lf 2007157))) (node (node (lf 1269907) (lf 1026927927893983260) (lf 1269907) (lf 1269907)) (node (lf 1466519) (lf 9372062967922403770396) (lf 1466519) (lf 1466519)) (node (lf 53332555816989) (lf 130854501072947) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180221) (lf 1071986464021921818) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981886983952629915) (lf 1008913531800387648) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341855) (lf 9150666030031676768320) (lf 8523341855) (lf 8523341855)) (node (lf 7181475939) (lf 135805525540958) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751857) (lf 122057602613318) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 10625756967207516225564) (lf 1134992877669023772) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4899528773) (lf 1112467182413004808) (lf 4899528773) (lf 4899528773)) (node (lf 2056427) (lf 990866690986786824) (lf 2056427) (lf 2056427)) (node (lf 3506485) (lf 1071986466840494148) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 131404458745999) (lf 7379454319987958022172) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104419007622332438) (lf 135805525032992) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549845) (lf 9445804900524521013262) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 1135014319085289502) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 7822320299542938452008) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811278492) (lf 135805525327940) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872510601273245884) (lf 999902482107449376) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14832378013) (lf 1144024269602144328) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320480) (lf 9371972920119112007752) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 134156258156740) (lf 1062927586511929352) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162371) (lf 130857722839150) (lf 3162371) (lf 3162371))) (node (node (lf 123705863905425) (lf 1134999474738790440) (lf 123705863905425) (lf 123705863905425)) (node (lf 1925325) (lf 135798813409288) (lf 1925325) (lf 1925325)) (node (lf 69826572574799) (lf 9445732839631948070920) (lf 69826572574799) (lf 69826572574799)) (node (lf 3522881) (lf 140753327095878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7379454317793297612932) (lf 116561319952468) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8855301943827497287824) (lf 7379535384781250838556) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711950549) (lf 120958090969139) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515448) (lf 999895884635029530) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1261038683667218440) (lf 900827139535339566) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12819341499) (lf 8855464068462118993960) (lf 12819341499) (lf 12819341499)) (node (lf 9371954918371161194702) (lf 15838666822) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9408965512754617893054) (lf 1153009474127577120) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357615247) (lf 1026943873429831776) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197630113) (lf 9372026969911710318676) (lf 141300197630113) (lf 141300197630113)) (node (lf 6913040425) (lf 7231844327605877866504) (lf 6913040425) (lf 6913040425)) (node (lf 3195149) (lf 122058407919696) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1080969473349779520) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1112477078420455438) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 720654011073822734) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3211601) (lf 1153051261743923292) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 101166882300070) (lf 1080987065535823968) (lf 101166882300070) (lf 101166882300070)) (node (lf 8043744303020015894674) (lf 103364428193818) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 1071960074937548814) (lf 2023669) (lf 2023669))) (node (node (lf 97317584773263) (lf 1116999920173121560) (lf 97317584773263) (lf 97317584773263)) (node (lf 516147) (lf 8486529180390187106332) (lf 516147) (lf 516147)) (node (lf 6376087579) (lf 12617932880) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 1071941381092065306) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 17044376608787) (lf 900827140340645946) (lf 17044376608787) (lf 17044376608787)) (node (lf 1135012671898730652) (lf 9371846811632964010042) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15101321437) (lf 140746078945331) (lf 15101321437) (lf 15101321437)) (node (lf 70926620958785) (lf 15839232176) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8191210140077751713934) (lf 1144052856904466556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 9298240003512342544486) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605658472488) (lf 990895281242079240) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3490077) (lf 990899676335702084) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543577607) (lf 3424633) (lf 1543577607) (lf 1543577607)) (node (lf 12819243183) (lf 1144050654458658936) (lf 12819243183) (lf 12819243183)) (node (lf 1810645) (lf 103364830847008) (lf 1810645) (lf 1810645)) (node (lf 8121131061) (lf 999877188910710798) (lf 8121131061) (lf 8121131061))) (node (node (lf 12147990681) (lf 1144021518205829148) (lf 12147990681) (lf 12147990681)) (node (lf 1368215) (lf 9371846796239801221150) (lf 1368215) (lf 1368215)) (node (lf 68725718556701) (lf 107756837699635) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 882802294725836832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214830107) (lf 1116999922857476160) (lf 2214830107) (lf 2214830107)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 130857722298419) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686273) (lf 120958090969168) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 106113677910173) (lf 1008893187614048286) (lf 106113677910173) (lf 106113677910173)) (node (lf 4899528713) (lf 720650710592782344) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590605) (lf 1152996279988043784) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424567) (lf 122052099571782) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1188989886728839174) (lf 3506559) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 132503030849705) (lf 8486258964412544385052) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108007568553951382) (lf 12617908275) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443416757) (lf 720660607472500762) (lf 16443416757) (lf 16443416757))) (node (node (lf 14429659287) (lf 878307491728326696) (lf 14429659287) (lf 14429659287)) (node (lf 12416622761) (lf 8855337967672552390696) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 1153029268759904324) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711704186634747966) (lf 882793492593016864) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1302559) (lf 1035944475614822484) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 9150666034429723279432) (lf 106115691421857) (lf 106115691421857)) (node (lf 7449927751) (lf 792718205939564552) (lf 7449927751) (lf 7449927751)) (node (lf 3326211) (lf 107764756643908) (lf 3326211) (lf 3326211))) (node (node (lf 8264866511433774596240) (lf 864790094165835828) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1794243) (lf 990866690986631176) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 5903651735997144842254) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227973) (lf 1071977664975962192) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1171471) (lf 126456924602470) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 8412616103305648078876) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 122057804611678) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 103364428349466) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 1035935128356700206) (lf 10268893321) (lf 10268893321)) (node (lf 138001394393243) (lf 9298194933431208296488) (lf 138001394393243) (lf 138001394393243)) (node (lf 9371954918370892693662) (lf 140749501890630) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023841377) (lf 1071944679627030560) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 122606352326807) (lf 1135030264486920288) (lf 122606352326807) (lf 122606352326807)) (node (lf 9445602264933595480224) (lf 8855473100950141190230) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121016393) (lf 8191075019440519381000) (lf 8121016393) (lf 8121016393)) (node (lf 3326221) (lf 999920076172542044) (lf 3326221) (lf 3326221))) (node (node (lf 11342766243) (lf 1008916277358231624) (lf 11342766243) (lf 11342766243)) (node (lf 6375989263) (lf 135799216062478) (lf 6375989263) (lf 6375989263)) (node (lf 7584211025) (lf 9445453619753585475598) (lf 7584211025) (lf 7584211025)) (node (lf 3342673) (lf 1153052362329292910) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 101166882300040) (lf 1080989264559079524) (lf 101166882300040) (lf 101166882300040)) (node (lf 1531274456545771588) (lf 84667764465690) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2007219) (lf 8117450176030667472910) (lf 2007219) (lf 2007219))) (node (node (lf 96767761850510) (lf 878294296783290396) (lf 96767761850510) (lf 96767761850510)) (node (lf 93696104730989123072213014) (lf 8855473069064303984668) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832853147) (lf 120958896988252) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227619420) (lf 129752707498010) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10404369013426501156891) (lf 1026927929907249210) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362592303) (lf 9298239979323086733370) (lf 4362592303) (lf 4362592303)) (node (lf 15101321377) (lf 1112511168515915868) (lf 15101321377) (lf 15101321377)) (node (lf 141304359002337) (lf 107763951337540) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 53328528793629) (lf 711654512695427100) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687899719) (lf 9372063014101892137072) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040960235) (lf 1153024867827712008) (lf 16040960235) (lf 16040960235)) (node (lf 3277089) (lf 1153029265336959044) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155279) (lf 9371846792941266337816) (lf 105015240155279) (lf 105015240155279)) (node (lf 134705007206597) (lf 87966299349024) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 8191345238716696985614) (lf 7852564565) (lf 7852564565))) (node (node (lf 14295670941) (lf 900827138461597726) (lf 14295670941) (lf 14295670941)) (node (lf 1515577) (lf 9298239963929923944478) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 135802840023108) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 999895885037682720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1279072873855819802) (lf 963880284506996808) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12819226783) (lf 9298113886230101524552) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 1153057310265835630) (lf 7852564549) (lf 7852564549)) (node (lf 141303956119745) (lf 140749300564048) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 123705863954577) (lf 1144001176435408926) (lf 123705863954577) (lf 123705863954577)) (node (lf 5436416009) (lf 98418102960136) (lf 5436416009) (lf 5436416009)) (node (lf 1135039063399416012) (lf 1071931485487497224) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3391803) (lf 999920069864292422) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110512261111943) (lf 107212988088350) (lf 110512261111943) (lf 110512261111943)) (node (lf 106114751733905) (lf 9371702679952213475356) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150809) (lf 135802840809540) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 1062937483324686362) (lf 974935) (lf 974935))) (node (node (lf 14429708439) (lf 1008913530189774888) (lf 14429708439) (lf 14429708439)) (node (lf 12953526425) (lf 8265096200508301541416) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 7986610246) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358985919) (lf 1062957274936934432) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 34636831121423) (lf 1144030866671910996) (lf 34636831121423) (lf 34636831121423)) (node (lf 141300197744801) (lf 9372062992111659581512) (lf 141300197744801) (lf 141300197744801)) (node (lf 135255904018658) (lf 693629114774667272) (lf 135255904018658) (lf 135255904018658)) (node (lf 3358983) (lf 1153029269363884100) (lf 3358983) (lf 3358983))) (node (node (lf 1335331) (lf 1116991673299042356) (lf 1335331) (lf 1335331)) (node (lf 14832738501) (lf 129754385678344) (lf 14832738501) (lf 14832738501)) (node (lf 132507192058031) (lf 693632412638461966) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211591) (lf 1153043558988234832) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9961593105864873598982) (lf 139651064135806) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1532083) (lf 9371846795140289593372) (lf 1532083) (lf 1532083)) (node (lf 16711753881) (lf 130853695766579) (lf 16711753881) (lf 16711753881)) (node (lf 8389615707) (lf 129754989805594) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893321) (lf 1144021519413788718) (lf 10268893321) (lf 10268893321)) (node (lf 106115557187765) (lf 9372026945722454507560) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 135804450734160) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023808577) (lf 8781641058972081029152) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 87421577519247) (lf 1117018065000661092) (lf 87421577519247) (lf 87421577519247)) (node (lf 565315) (lf 8855473106447699329120) (lf 565315) (lf 565315)) (node (lf 7584129097) (lf 103365905285128) (lf 7584129097) (lf 7584129097)) (node (lf 3260687) (lf 129757271785566) (lf 3260687) (lf 3260687))) (node (node (lf 11745419427) (lf 1117002668415320136) (lf 11745419427) (lf 11745419427)) (node (lf 16040714383) (lf 990869989521514510) (lf 16040714383) (lf 16040714383)) (node (lf 132507192107185) (lf 96766553358350) (lf 132507192107185) (lf 132507192107185)) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 15704998050) (lf 1080990364070707302) (lf 15704998050) (lf 15704998050)) (node (lf 14832804051) (lf 1112510064575086618) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 9445615749340171108366) (lf 2056403) (lf 2056403))) (node (node (lf 1812127763) (lf 900827138327379996) (lf 1812127763) (lf 1812127763)) (node (lf 1515671) (lf 9150666010240467468316) (lf 1515671) (lf 1515671)) (node (lf 14698569883) (lf 122058408124510) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768237) (lf 1062970468674011162) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 102815008776339) (lf 1144021520219095098) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 8855446067257749012544) (lf 4228341791) (lf 4228341791)) (node (lf 141302345474209) (lf 1071977669606621276) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304358969537) (lf 1071964475265761348) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 53328528777241) (lf 954848892573876252) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 16576462899) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943843) (lf 1062957273326321672) (lf 16040943843) (lf 16040943843)) (node (lf 3440943) (lf 9445723865418042146884) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 12819226767) (lf 8264852999531353325596) (lf 12819226767) (lf 12819226767)) (node (lf 1761367) (lf 1112511164489383968) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8781650056275731136526) (lf 16712114405) (lf 16712114405))) (node (node (lf 954862087250788484) (lf 1026927928028200990) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8120639541) (lf 9297942731852075089960) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 1112511166905303108) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131196) (lf 882808891795603488) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12684861595) (lf 1080973874818842696) (lf 12684861595) (lf 12684861595)) (node (lf 70922862534689) (lf 9371954905720602493000) (lf 70922862534689) (lf 70922862534689)) (node (lf 134156258156770) (lf 846754804398145544) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506747171569856) (lf 1153042462698111068) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 106113677893777) (lf 1008898685172187176) (lf 106113677893777) (lf 106113677893777)) (node (lf 1486246157188972610) (lf 135802303610888) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 69826572574827) (lf 8781641045777941495816) (lf 69826572574827) (lf 69826572574827)) (node (lf 3350935) (lf 129757271015494) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 102264245608506) (lf 110512261243017) (lf 110512261243017)) (node (lf 864788446912512144) (lf 9371729701549977747484) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16711868617) (lf 11811815475) (lf 16711868617) (lf 16711868617)) (node (lf 2023639) (lf 882802294323183642) (lf 2023639) (lf 2023639))) (node (node (lf 18143619768329) (lf 1116999921246863400) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622809) (lf 8855446054063609479208) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862871) (lf 122052099489843) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106334) (lf 990879885126320160) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 86441664369572614550798358) (lf 1080981571400237142) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197728433) (lf 8855473099850629562452) (lf 141300197728433) (lf 141300197728433)) (node (lf 1108016365720846502) (lf 8781343808202534502408) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211529) (lf 15839232070) (lf 3211529) (lf 3211529))) (node (node (lf 434217) (lf 1135009370343440442) (lf 434217) (lf 434217)) (node (lf 5436465223) (lf 1112519958971924488) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017742) (lf 8781343811501069385742) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3195211) (lf 1062971572614840412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113811198828687) (lf 878307490654584856) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387172460663054386) (lf 9150539909450900865052) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1117010369560772760) (lf 140749300564087) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114833147) (lf 882790194729222170) (lf 17114833147) (lf 17114833147))) (node (node (lf 12416393353) (lf 1008913530995081268) (lf 12416393353) (lf 12416393353)) (node (lf 139100906021045) (lf 9150539919346505515054) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329633) (lf 15838347315) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889590897) (lf 9445732852826087604256) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 122608365592731) (lf 1117019164512288870) (lf 122608365592731) (lf 122608365592731)) (node (lf 1859779) (lf 9298276029010826690656) (lf 1859779) (lf 1859779)) (node (lf 6778593321) (lf 990888684172312584) (lf 6778593321) (lf 6778593321)) (node (lf 3408153) (lf 140753327587456) (lf 3408153) (lf 3408153))) (node (node (lf 15503515783) (lf 1035944472192270420) (lf 15503515783) (lf 15503515783)) (node (lf 1513262256791076936) (lf 135805524885518) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507124990128) (lf 1071953477867782158) (lf 132507124990128) (lf 132507124990128)) (lf 3490135))))) (node (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 1144031962760986710) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107619411) (lf 1112477079225761818) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 990895281644732430) (lf 958547) (lf 958547))) (node (node (lf 927837191354310790) (lf 1026927927625547800) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 466995) (lf 8855446047466539712540) (lf 466995) (lf 466995)) (node (lf 6241869907) (lf 12617932870) (lf 6241869907) (lf 6241869907)) (node (lf 17114816731) (lf 990876586591436826) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416458905) (lf 1135014320561684532) (lf 12416458905) (lf 12416458905)) (node (lf 139100905971869) (lf 9371846808334429126708) (lf 139100905971869) (lf 139100905971869)) (node (lf 12987084341976450695200) (lf 130853897093200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889394241) (lf 12617908304) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 8191210140627843104918) (lf 1144046259834699888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459221260487139394) (lf 9371981942711529554020) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13282196226605658701896) (lf 882808890184990728) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3195163) (lf 129755525988420) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1613957) (lf 3252619) (lf 1613957) (lf 1613957)) (node (lf 1360147564766552102) (lf 1135039057157390448) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 14295916741) (lf 96767761080352) (lf 14295916741) (lf 14295916741)) (node (lf 8389599349) (lf 1071934784022298638) (lf 8389599349) (lf 8389599349))) (node (node (lf 1728659) (lf 1080971123422527516) (lf 1728659) (lf 1728659)) (node (lf 1564839) (lf 9372080982320913285148) (lf 1564839) (lf 1564839)) (node (lf 68725987057749) (lf 135805659480174) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 1153051257314738202) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 981886983818403986) (lf 1026927930309902400) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953575611) (lf 9298239982621621616704) (lf 12953575611) (lf 12953575611)) (node (lf 15504023779) (lf 1071978764487606323) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751841) (lf 15839133766) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10625756967207516209176) (lf 756691608480841758) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 40136939708425) (lf 693629112828510216) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 999873890375745544) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522869) (lf 1153051260133310532) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715618958) (lf 7822176177757792567324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104422856248573974) (lf 1071944679626792992) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549813) (lf 792721505682456602) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 1144021518340046878) (lf 5838675991) (lf 5838675991)) (node (lf 8120639529) (lf 8265042157312772997160) (lf 8120639529) (lf 8120639529)) (node (lf 9298154428528259072156) (lf 1071964470836232243) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2089087) (lf 129754989854752) (lf 2089087) (lf 2089087))) (node (node (lf 121508719763613) (lf 963886881576763476) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705568800) (lf 8855473093253559795784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 8781289765007005958152) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 140753327489152) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454617) (lf 1008901983707070510) (lf 123708011454617) (lf 123708011454617)) (node (lf 1695939) (lf 74772159815688) (lf 1695939) (lf 1695939)) (node (lf 69826572574767) (lf 1071986462813962248) (lf 69826572574767) (lf 69826572574767)) (node (lf 3547567) (lf 1153052355081388102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7379454317793767399558) (lf 117660831580246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1080969475564830864) (lf 8486340029205837201436) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101239449) (lf 120958292983900) (lf 15101239449) (lf 15101239449)) (node (lf 17249018101) (lf 129754184499226) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598984) (lf 954870335063883822) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 105016045559963) (lf 9150611973642008690728) (lf 105016045559963) (lf 105016045559963)) (node (lf 8265145767599913156766) (lf 16577822790) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2105473) (lf 990879885126402080) (lf 2105473) (lf 2105473))) (node (node (lf 105014166282395) (lf 1035951072684589152) (lf 105014166282395) (lf 105014166282395)) (node (lf 7121298999747529801888) (lf 9298276022413756923988) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121098343) (lf 720650711867850760) (lf 8121098343) (lf 8121098343)) (node (lf 3244301) (lf 15839232080) (lf 3244301) (lf 3244301))) (node (node (lf 3154452519) (lf 1116998270368809024) (lf 3154452519) (lf 3154452519)) (node (lf 7449731143) (lf 96766553120782) (lf 7449731143) (lf 7449731143)) (node (lf 9372022478413690945710) (lf 8117288046444081840142) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3244369) (lf 9445804943405474496604) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 96768366002312) (lf 1117015862554853472) (lf 96768366002312) (lf 96768366002312)) (node (lf 1744981) (lf 882803943590625306) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 1153024868230365198) (lf 2056437) (lf 2056437))) (node (node (lf 97317584773257) (lf 1135014318682636312) (lf 97317584773257) (lf 97317584773257)) (node (lf 417831) (lf 8855464061865049227292) (lf 417831) (lf 417831)) (node (lf 14967087323) (lf 12617441360) (lf 14967087323) (lf 14967087323)) (node (lf 2072701) (lf 1153006175592693786) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 954870335869190202) (lf 32437673631771) (lf 32437673631771)) (node (lf 1135011022429913244) (lf 8855392020763685584954) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 141302345490653) (lf 140749501890640) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926084087873) (lf 130854501613678) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1318945) (lf 1026904287588679704) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 9298276032309361573990) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282196226605524254760) (lf 999902480496836616) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3359007) (lf 999906875724660804) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3449251) (lf 2617319431) (lf 2617319431)) (node (lf 11879702671) (lf 1144052853481914492) (lf 11879702671) (lf 11879702671)) (node (lf 16443416773) (lf 135802303807520) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 129751902191630) (lf 8389566565) (lf 8389566565))) (node (node (lf 14295474329) (lf 878294296917508126) (lf 14295474329) (lf 14295474329)) (node (lf 2023591) (lf 8855392005370522796062) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861204) (lf 107764152582212) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224653501) (lf 96767761236000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51129505521691) (lf 1135014321366990912) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819325103) (lf 9372081002112122585152) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 130857722863726) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224555201) (lf 122057602613328) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88521357598865) (lf 1026907586123563038) (lf 88521357598865) (lf 88521357598865)) (node (lf 5436416069) (lf 806232303356608520) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007368016167116) (lf 990866690986868744) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506487) (lf 15838347334) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152083657170950) (lf 3539327) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106114751783057) (lf 8855193845887406506012) (lf 106114751783057) (lf 106114751783057)) (node (lf 15101255893) (lf 12617932976) (lf 15101255893) (lf 15101255893)) (node (lf 991351) (lf 720660608143589402) (lf 991351) (lf 991351))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 9150485872852442087464) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 1153057307447263300) (lf 53332690001951) (lf 53332690001951)) (node (lf 115457138711704186634616894) (lf 882793493264105504) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 18144022454287) (lf 1080980471888609364) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197744829) (lf 9298239987019668127816) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927719) (lf 846761401468010504) (lf 7449927719) (lf 7449927719)) (node (lf 3416479) (lf 999906882033008708) (lf 3416479) (lf 3416479))) (node (node (lf 8265006124671624773784) (lf 900818891184865332) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1925315) (lf 990890333439754248) (lf 1925315) (lf 1925315)) (node (lf 140203907735787) (lf 792718206342217742) (lf 140203907735787) (lf 140203907735787)) (node (lf 3293509) (lf 1153042459476590672) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1216014782356905990) (lf 131954482741360) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417827) (lf 8486403079600620503068) (lf 417827) (lf 417827)) (node (lf 16711950537) (lf 15839133747) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 103364428431386) (lf 2056315) (lf 2056315))) (node (node (lf 1253527) (lf 1080971124630487086) (lf 1253527) (lf 1253527)) (node (lf 12819325083) (lf 9371981909726180720680) (lf 12819325083) (lf 12819325083)) (node (lf 9371950412022486253726) (lf 140754065293382) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023841345) (lf 1153009474127659040) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 105014166282383) (lf 1144037463741677664) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933327044768) (lf 9150621006130030886998) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8121016361) (lf 1062937482116726792) (lf 8121016361) (lf 8121016361)) (node (lf 3162383) (lf 129757137567836) (lf 3162383) (lf 3162383))) (node (node (lf 11745435815) (lf 1026930675867746376) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 78070694699022) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202577) (lf 103365905334286) (lf 70926084202577) (lf 70926084202577)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12483674274) (lf 1117018061578109028) (lf 12483674274) (lf 12483674274)) (node (lf 1531287651155091538) (lf 135800021450778) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056439) (lf 8191237152325639897102) (lf 2056439) (lf 2056439))) (node (node (lf 792721505079378056) (lf 878297595318222876) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1515699) (lf 9150620974244193681436) (lf 1515699) (lf 1515699)) (node (lf 14967070931) (lf 135804451520604) (lf 14967070931) (lf 14967070931)) (node (lf 1711438235534573660) (lf 1071941381092147226) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 10404369013426366930962) (lf 1080971125435793466) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4362592287) (lf 9298276008120105762874) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490593) (lf 129757137494108) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002305) (lf 990899681972944964) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 35736342749209) (lf 756690508969213980) (lf 35736342749209) (lf 35736342749209)) (node (lf 56630687883271) (lf 9372081028500401651824) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726115) (lf 882780298453483528) (lf 15906726115) (lf 15906726115)) (node (lf 3195173) (lf 8191345268403510935620) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 8855473066865280729112) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832804037) (lf 135800424103968) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 1062970467868704782) (lf 7852564533) (lf 7852564533))) (node (node (lf 810733705035399300) (lf 954870333990141982) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 4362543157) (lf 9372026940224896368670) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218709) (lf 990899676335603763) (lf 139103322218709) (lf 139103322218709)) (node (lf 139104664395965) (lf 129754184548384) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10805813403) (lf 1008916280780783688) (lf 10805813403) (lf 10805813403)) (node (lf 17114325167) (lf 9371900862525073948744) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 5682236760618164142088) (lf 130307497681093) (lf 130307497681093)) (node (lf 141303419248833) (lf 999920075367235676) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 123708011454623) (lf 837761899331797032) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490495625) (lf 135801498304520) (lf 13490495625) (lf 13490495625)) (node (lf 1135037413930598604) (lf 1152996279988125704) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3440955) (lf 129757136781382) (lf 3440955) (lf 3440955)))) (node (node (node (lf 92919001391241) (lf 107213659177000) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607913) (lf 8855220867485170778140) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101255881) (lf 11811733555) (lf 15101255881) (lf 15101255881)) (node (lf 2040055) (lf 8781370839695903424538) (lf 2040055) (lf 2040055))) (node (node (lf 14429642887) (lf 1026927928699289640) (lf 14429642887) (lf 14429642887)) (node (lf 16711688377) (lf 8855392010868080934952) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 16576544838) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304358887647) (lf 8781532972581023940640) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 52229017165839) (lf 1008923977362178134) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557171377) (lf 9372081006510169096264) (lf 106115557171377) (lf 106115557171377)) (node (lf 1108016365720846502) (lf 8117261021547782684680) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 12617121862) (lf 3383707) (lf 3383707))) (node (node (lf 1368227) (lf 864793392700719162) (lf 1368227) (lf 1368227)) (node (lf 15906480325) (lf 135805524836360) (lf 15906480325) (lf 15906480325)) (node (lf 140203907735727) (lf 693632413309550606) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227975) (lf 130857722298448) (lf 3227975) (lf 3227975)))) (node (node (node (lf 96217938927759) (lf 878287699444989976) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466531) (lf 8412670146501176623132) (lf 1466531) (lf 1466531)) (node (lf 1117015867253227720) (lf 130853897633902) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615675) (lf 1071960075742855194) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780617) (lf 878307492533633076) (lf 10805780617) (lf 10805780617)) (node (lf 106115557187741) (lf 9150485876150976970798) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 122052099571763) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023743073) (lf 9445723845626832846880) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122606218076311) (lf 1135032463510175844) (lf 122606218076311) (lf 122606218076311)) (node (lf 581699) (lf 9150666047623862812768) (lf 581699) (lf 581699)) (node (lf 7584129065) (lf 882802293115224072) (lf 7584129065) (lf 7584129065)) (node (lf 3326223) (lf 1071978769722228830) (lf 3326223) (lf 3326223))) (node (node (lf 15503515811) (lf 1135017066924834888) (lf 15503515811) (lf 15503515811)) (node (lf 130856783569038) (lf 999877188910473230) (lf 130856783569038) (lf 130856783569038)) (node (lf 141303419363505) (lf 990888684574965774) (lf 141303419363505) (lf 141303419363505)) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 128655344124066) (lf 1117019161089736806) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295916741) (lf 1112511164086730778) (lf 14295916741) (lf 14295916741)) (node (lf 2056371) (lf 78070694854670) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 954870333855924252) (lf 5570256915) (lf 5570256915)) (node (lf 2023609) (lf 9298239962830412316700) (lf 2023609) (lf 2023609)) (node (lf 16846119067) (lf 135804585738334) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768221) (lf 8781641055673546145818) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 120409073901723) (lf 900827140743299136) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 9150593972437638709312) (lf 8523341883) (lf 8523341883)) (node (lf 17248821409) (lf 1112519964609069148) (lf 17248821409) (lf 17248821409)) (node (lf 141304358904033) (lf 1153029268558577732) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 53330676293661) (lf 1008892088102420508) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 16576544819) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846282987) (lf 8781532959386884407304) (lf 16846282987) (lf 16846282987)) (node (lf 3375413) (lf 1062971571004227652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 16040583343) (lf 9371657643955939688476) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 129753109913632) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114389) (lf 9445732842930482954254) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087519223940) (lf 1035935127282958366) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4362543145) (lf 7822257249148155150376) (lf 4362543145) (lf 4362543145)) (node (lf 9298167940976811344076) (lf 129755525972019) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513900345000124) (lf 103364831002656) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14832345243) (lf 1117002671837872200) (lf 14832345243) (lf 14832345243)) (node (lf 1441187619047669792) (lf 8486529204579442917448) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 129757741859012) (lf 7231763262812585050120) (lf 129757741859012) (lf 129757741859012)) (node (lf 9482770506746634698944) (lf 129757271687262) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 123705863938193) (lf 1026913083681701928) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695949) (lf 882803942382665736) (lf 1695949) (lf 1695949)) (node (lf 62129856929839) (lf 9445723832432693313544) (lf 62129856929839) (lf 62129856929839)) (node (lf 3375425) (lf 1071978764487606342) (lf 3375425) (lf 3375425)))) (node (node (node (lf 6198790635083801870468) (lf 107214867136570) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1080969475564880040) (lf 8412526031313100505116) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14430052505) (lf 12013928528) (lf 14430052505) (lf 14430052505)) (node (lf 2039929) (lf 96767358582810) (lf 2039929) (lf 2039929))) (node (node (lf 31338296188937) (lf 1135014319756378152) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 140202833862815) (lf 135804584968262) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445881521099734106302) (lf 999887084515278880) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 86441664369572614550765582) (lf 1117010368419266646) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 141300197728417) (lf 9150621005030519259220) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584145509) (lf 9445426594857286320136) (lf 7584145509) (lf 7584145509)) (node (lf 3227913) (lf 130854501072966) (lf 3227913) (lf 3227913))) (node (node (lf 827433) (lf 1008911879311720512) (lf 827433) (lf 827433)) (node (lf 6376005711) (lf 693632411363393550) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017710) (lf 846764700405596174) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3244363) (lf 8781650099156684619868) (lf 3244363) (lf 3244363)))) (node (node (node (lf 783713206245908614) (lf 900827138058944536) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685090997) (lf 9298113862040845713436) (lf 12685090997) (lf 12685090997)) (node (lf 1117015867253129368) (lf 140754065686656) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599019) (lf 1062957274534281242) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253513) (lf 1026927929504596020) (lf 1253513) (lf 1253513)) (node (lf 139100906021021) (lf 9298194936729743179822) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010313297) (lf 15839158352) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590881) (lf 1071986464424575008) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606218043535) (lf 1135033563021803622) (lf 122606218043535) (lf 122606218043535)) (node (lf 1613893) (lf 9372063005305799114848) (lf 1613893) (lf 1613893)) (node (lf 8121098313) (lf 999895883427069960) (lf 8121098313) (lf 8121098313)) (node (lf 3424537) (lf 1153052359108067438) (lf 3424537) (lf 3424537))) (node (node (lf 8486285992611741450374) (lf 1117009265485086804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1513271052884099144) (lf 1071934784022142990) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140753663541424) (lf 1153018271160598542) (lf 140753663541424) (lf 140753663541424)) (lf 3539287))))) (node (node (node (node (node (lf 548883) (lf 3211615) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 1026943870007279712) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430150867) (lf 96767358427162) (lf 14430150867) (lf 14430150867)) (node (lf 1007699) (lf 999902480899489806) (lf 1007699) (lf 1007699))) (node (node (lf 88520417992841) (lf 1035935126880305176) (lf 88520417992841) (lf 88520417992841)) (node (lf 516153) (lf 9298167905236374257692) (lf 516153) (lf 516153)) (node (lf 6241869851) (lf 16577429574) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 999883785980395546) (lf 17114816699) (lf 17114816699))) (node (node (lf 12416393353) (lf 1144021519816441908) (lf 12416393353) (lf 12416393353)) (node (lf 864795044787683484) (lf 8855446060660679245876) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 12987084341976450596896) (lf 130849870561360) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926621089889) (lf 120958896963676) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 8191210140627843104910) (lf 1135043458626453624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 9150666049822886068324) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160192310947151912) (lf 103363220389896) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3277083) (lf 1071964470836248644) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 1144046256412147824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14832804037) (lf 98418103156768) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 1152999578522927118) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 1116999920441557020) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 7379454321087469649950) (lf 1564823) (lf 1564823)) (node (lf 53332555767837) (lf 140750106288256) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719085) (lf 9445804907121590779930) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 981886983952621714) (lf 1035935129564659776) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953575599) (lf 9372026958916594040896) (lf 12953575599) (lf 12953575599)) (node (lf 15772459235) (lf 1112519964743286878) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751809) (lf 130853695766598) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88521357631641) (lf 864777999537930270) (lf 88521357631641) (lf 88521357631641)) (node (lf 5436416071) (lf 806229004821676040) (lf 5436416071) (lf 5436416071)) (node (lf 139104127639781) (lf 129751499456520) (lf 139104127639781) (lf 139104127639781)) (node (lf 3359031) (lf 9445804930211334963268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783081) (lf 8264898035527627112476) (lf 106114751783081) (lf 106114751783081)) (node (lf 14967038163) (lf 1112519960582537248) (lf 14967038163) (lf 14967038163)) (node (lf 16443547861) (lf 846764701210902554) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838725143) (lf 878297596123529256) (lf 5838725143) (lf 5838725143)) (node (lf 8120639513) (lf 8412616109902717845544) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976408625308) (lf 1071964475467087940) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70927023726687) (lf 1071960076145508384) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 14832607389) (lf 1008922877850550356) (lf 14832607389) (lf 14832607389)) (node (lf 1441222253865271328) (lf 9150620998433449492552) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7449927779) (lf 9445372551661757775880) (lf 7449927779) (lf 7449927779)) (node (lf 3227907) (lf 1153052358302761070) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 1035923581471342638) (lf 123708011454609) (lf 123708011454609)) (node (lf 1794255) (lf 98415418146824) (lf 1794255) (lf 1794255)) (node (lf 61030076833839) (lf 1153051256106778632) (lf 61030076833839) (lf 61030076833839)) (node (lf 3178821) (lf 999920069864292432) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7379454317793767399556) (lf 123158389719136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466419) (lf 8855274910680699322396) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 135804451422300) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 1153018271965904922) (lf 16712114361) (lf 16712114361))) (node (node (lf 1261038684137005064) (lf 1008913530592428078) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 12685107355) (lf 8855473075661373751336) (lf 12685107355) (lf 12685107355)) (node (lf 9371954918371161194654) (lf 130849266253875) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023841401) (lf 999887084515360800) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 122606352326811) (lf 1080987068958376032) (lf 122606352326811) (lf 122606352326811)) (node (lf 9445602264933595545776) (lf 9372062998708729348180) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7584145481) (lf 720650712538939400) (lf 7584145481) (lf 7584145481)) (node (lf 3260685) (lf 130854501072976) (lf 3260685) (lf 3260685))) (node (node (lf 6912548903) (lf 1135012668878323776) (lf 6912548903) (lf 6912548903)) (node (lf 5302181903) (lf 103363622887438) (lf 5302181903) (lf 5302181903)) (node (lf 1974385) (lf 1062937482519379982) (lf 1974385) (lf 1974385)) (node (lf 3260753) (lf 1071986468585324638) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 101166412513416) (lf 1135030261064368224) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 84667093377050) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007267) (lf 882783596988366862) (lf 2007267) (lf 2007267))) (node (node (lf 87970662170760) (lf 1144021517937393688) (lf 87970662170760) (lf 87970662170760)) (node (lf 417815) (lf 9150611967044938924060) (lf 417815) (lf 417815)) (node (lf 14832853203) (lf 16577429584) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025499227619420) (lf 990876586591518746) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10404224882845128286226) (lf 963877535123947578) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1135012671898681500) (lf 9150539925943575281722) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 123710025212065) (lf 140754065293392) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002361) (lf 140750106263680) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 18144022470681) (lf 1035911486843437080) (lf 18144022470681) (lf 18144022470681)) (node (lf 8412670170696942895236) (lf 9372081023002843512934) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 129754989658120) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 129755526070340) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 16040468655) (lf 7379454317788934766616) (lf 16040468655) (lf 16040468655)) (node (lf 1745093) (lf 87965628260384) (lf 1745093) (lf 1745093)) (node (lf 8389566549) (lf 1071934784022380558) (lf 8389566549) (lf 8389566549))) (node (node (lf 12147957893) (lf 878297595452440606) (lf 12147957893) (lf 12147957893)) (node (lf 2023575) (lf 9298113863140357341214) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669852) (lf 135802839941188) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224522429) (lf 96767761317920) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6241361947) (lf 1144021520621748288) (lf 6241361947) (lf 6241361947)) (node (lf 12819325087) (lf 8855392028460266979400) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 135805659873390) (lf 1876069) (lf 1876069)) (node (lf 141303956250849) (lf 15839133776) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 106113677910169) (lf 1116979578671136798) (lf 106113677910169) (lf 106113677910169)) (node (lf 44535120437257) (lf 1112477078017802248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1135039063399416036) (lf 999873890375827464) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 130849266335814) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1188989886728962057) (lf 107212585435160) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 132504104607919) (lf 9150341751067296202780) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150857) (lf 16577429680) (lf 14430150857) (lf 14430150857)) (node (lf 1040503) (lf 8117288053041151606810) (lf 1040503) (lf 1040503))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 9298059825442386935848) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 5369282611) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985967) (lf 8117450185926272122912) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 52229017165851) (lf 1117009268907638868) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691323553) (lf 9372026963314640552008) (lf 106115691323553) (lf 106115691323553)) (node (lf 6912794663) (lf 7231817306008113594376) (lf 6912794663) (lf 6912794663)) (node (lf 3514795) (lf 129755526955076) (lf 3514795) (lf 3514795))) (node (node (lf 8265006124671624741008) (lf 1008905282241953844) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1925339) (lf 1112510063367127048) (lf 1925339) (lf 1925339)) (node (lf 140203907735783) (lf 846761401870663694) (lf 140203907735783) (lf 140203907735783)) (node (lf 3342661) (lf 129757271015504) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1216014783430647814) (lf 136352529252472) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 417811) (lf 8855337961075482624028) (lf 417811) (lf 417811)) (node (lf 15101141145) (lf 15839158448) (lf 15101141145) (lf 15101141145)) (node (lf 8523849851) (lf 990895282450038810) (lf 8523849851) (lf 8523849851))) (node (node (lf 88520954929289) (lf 1116999921649516590) (lf 88520954929289) (lf 88520954929289)) (node (lf 16845856923) (lf 9150666016837537234984) (lf 16845856923) (lf 16845856923)) (node (lf 1843297) (lf 120952453726259) (lf 1843297) (lf 1843297)) (node (lf 70927023808625) (lf 8191345248612301635616) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 122606352326799) (lf 1035953271707844708) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602263833815416992) (lf 9372026971011221946454) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6912811049) (lf 8781370829800298774536) (lf 6912811049) (lf 6912811049)) (node (lf 3211535) (lf 1071977670210601052) (lf 3211535) (lf 3211535))) (node (node (lf 11342766215) (lf 1035937875122503752) (lf 11342766215) (lf 11342766215)) (node (lf 16040845519) (lf 98415820800014) (lf 16040845519) (lf 16040845519)) (node (lf 8657969233) (lf 882802293517877262) (lf 8657969233) (lf 8657969233)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 15704899746) (lf 1135032460087623780) (lf 15704899746) (lf 15704899746)) (node (lf 1531287650685304900) (lf 990876586591281178) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023651) (lf 1062957273728974862) (lf 2023651) (lf 2023651))) (node (node (lf 96767761850504) (lf 878300893853155356) (lf 96767761850504) (lf 96767761850504)) (node (lf 1564857) (lf 9298194926834138529820) (lf 1564857) (lf 1564857)) (node (lf 16846151899) (lf 122058407919667) (lf 16846151899) (lf 16846151899)) (node (lf 1711436586065756252) (lf 1153006175592775706) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10404369013426501148690) (lf 1116999922454822970) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523358271) (lf 8855337980866691924032) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 135805525524572) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969585) (lf 999906881227702340) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 53328528793625) (lf 810733704497758236) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821735768226848834) (lf 9372081032898448162936) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 882780299124572168) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 1062970471492583492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (node (lf 11745419407) (lf 9372026936926361485336) (lf 11745419407) (lf 11745419407)) (node (lf 16443482325) (lf 990879885126164512) (lf 16443482325) (lf 16443482325)) (node (lf 7852433461) (lf 8781641049076476379150) (lf 7852433461) (lf 7852433461))) (node (node (lf 954848893111255172) (lf 963877533244899358) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 3825639465) (lf 9372080983420424912926) (lf 3825639465) (lf 3825639465)) (node (lf 123709890928797) (lf 990899682174271556) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104127525053) (lf 1071953479075741728) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914654638235) (lf 1026930679290298440) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325151) (lf 9371909869724328706120) (lf 17114325151) (lf 17114325151)) (node (lf 134706081079493) (lf 5903597689503081414664) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506747171700960) (lf 129757137469532) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 88521223381137) (lf 900812294115098664) (lf 88521223381137) (lf 88521223381137)) (node (lf 13490487432) (lf 103363220234248) (lf 13490487432) (lf 13490487432)) (node (lf 1135039063399366860) (lf 8191345235418162102280) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3506491) (lf 1071977664975962182) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110511187435657) (lf 107214061830190) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030800529) (lf 9150368772665060474908) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711950551) (lf 12013928518) (lf 16711950551) (lf 16711950551)) (node (lf 2089207) (lf 9445453626350655242266) (lf 2089207) (lf 2089207))) (node (node (lf 7895918115861830975622) (lf 1035935127954047016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416524441) (lf 9298113868637915480104) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 120958292295750) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 9445615759235775758368) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 52228882915343) (lf 1026938375871692886) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171361) (lf 8412724220483030745172) (lf 106115557171361) (lf 106115557171361)) (node (lf 135255434215590) (lf 8191047997842755108872) (lf 135255434215590) (lf 135255434215590)) (node (lf 3424519) (lf 120958896275526) (lf 3424519) (lf 3424519))) (node (node (lf 1859747) (lf 1008908580776837178) (lf 1859747) (lf 1859747)) (node (lf 15906611405) (lf 1071931485487259656) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 8117261024846317568014) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260743) (lf 140753327095888) (lf 3260743) (lf 3260743)))) (node (node (node (lf 113810124972175) (lf 878294296514854936) (lf 113810124972175) (lf 113810124972175)) (node (lf 1466515) (lf 8486457122796149047324) (lf 1466515) (lf 1466515)) (node (lf 1008923978503880856) (lf 140749300564019) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833403) (lf 1153024869035671578) (lf 8523833403) (lf 8523833403))) (node (node (lf 12416458905) (lf 900827139937992756) (lf 12416458905) (lf 12416458905)) (node (lf 139101174472891) (lf 9371846805035894243374) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010329681) (lf 122057803939920) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023743041) (lf 1062971568588308512) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 105014032031887) (lf 1144039662764933220) (lf 105014032031887) (lf 105014032031887)) (node (lf 1614019) (lf 9298240000213807661152) (lf 1614019) (lf 1614019)) (node (lf 8121000009) (lf 96766150623240) (lf 8121000009) (lf 8121000009)) (node (lf 3391763) (lf 1153043563015045214) (lf 3391763) (lf 3391763))) (node (node (lf 11745419399) (lf 1144024266179592264) (lf 11745419399) (lf 11745419399)) (node (lf 62128917192777) (lf 1112511163281424398) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347121) (lf 999895883829723150) (lf 141303419347121) (lf 141303419347121)) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1433647) (lf 1135033559599251558) (lf 1433647) (lf 1433647)) (node (lf 1745107) (lf 129754385825818) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 990869989521670158) (lf 1859795) (lf 1859795))) (node (node (lf 10109185075051814371347) (lf 963877533110681628) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1564851) (lf 9372026939125384740892) (lf 1564851) (lf 1564851)) (node (lf 9224371956933029675162) (lf 15839232179) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768189) (lf 9445723842328297963546) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 837756402579759250) (lf 954870336271843392) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228243487) (lf 9298167925027583557696) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564941984) (lf 1153042462899437660) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358904001) (lf 11811815494) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 53330676293657) (lf 1026906486611935260) (lf 53330676293657) (lf 53330676293657)) (node (lf 1646665) (lf 135804450734131) (lf 1646665) (lf 1646665)) (node (lf 1958123) (lf 9445615746041636225032) (lf 1958123) (lf 1958123)) (node (lf 3391797) (lf 8781650085962545086532) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 16040452239) (lf 6641584557038233780252) (lf 16040452239) (lf 16040452239)) (node (lf 52232641372183) (lf 129754385874976) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 1071986463216615438) (lf 16712114357) (lf 16712114357))) (node (node (lf 954862087519273092) (lf 1080971123556745246) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4362543129) (lf 9297996775047603634216) (lf 4362543129) (lf 4362543129)) (node (lf 8265136760400524181660) (lf 129755526881348) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872513899808129212) (lf 103364831084576) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121508719730843) (lf 1135017070347386952) (lf 121508719730843) (lf 121508719730843)) (node (lf 1441222253865320504) (lf 8855464086054305038408) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 134155788370116) (lf 639585919246123016) (lf 134155788370116) (lf 134155788370116)) (node (lf 9482770504547611443392) (lf 1071978768916922462) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 123708011454621) (lf 1035920282936459304) (lf 123708011454621) (lf 123708011454621)) (node (lf 1679555) (lf 74771488727048) (lf 1679555) (lf 1679555)) (node (lf 69826572574823) (lf 1062971566977695752) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408193) (lf 1153043558988234822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7379382255801213173892) (lf 107215269789760) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1080961229026295952) (lf 8855247889082935050268) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711868569) (lf 11812134992) (lf 16711868569) (lf 16711868569)) (node (lf 8658034805) (lf 96767358664730) (lf 8658034805) (lf 8658034805))) (node (node (lf 1261025489527685128) (lf 1144021519011135528) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1414197357364863026) (lf 9371954888128416448552) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 140202699612319) (lf 15838265395) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099733975230) (lf 129753110069280) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86441664369572064459407374) (lf 1135024766928781398) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115288670369) (lf 9298194957620464107604) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121016421) (lf 792721504474497032) (lf 8121016421) (lf 8121016421)) (node (lf 3326217) (lf 140750105870406) (lf 3326217) (lf 3326217))) (node (node (lf 827445) (lf 1026926277821235264) (lf 827445) (lf 827445)) (node (lf 7449747535) (lf 720654009127665678) (lf 7449747535) (lf 7449747535)) (node (lf 8855513644349823500462) (lf 7231844330904412749838) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 9445732885811436437596) (lf 3260747) (lf 3260747)))) (node (node (node (lf 927828394321764486) (lf 954870333587488792) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443187381) (lf 8265105201110486532124) (lf 16443187381) (lf 16443187381)) (node (lf 1117015867118911640) (lf 107764757454916) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599003) (lf 8781532969282489057306) (lf 16980599003) (lf 16980599003))) (node (node (lf 1515673) (lf 1035935128759353396) (lf 1515673) (lf 1515673)) (node (lf 106115557138589) (lf 9298239972726016966702) (lf 106115557138589) (lf 106115557138589)) (node (lf 53332555735073) (lf 15838666832) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889590849) (lf 1153051257717391392) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122608365592719) (lf 1144040762276560998) (lf 122608365592719) (lf 122608365592719)) (node (lf 55531042054213) (lf 8855473108646722584676) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121098281) (lf 129754184351752) (lf 8121098281) (lf 8121098281)) (node (lf 3490073) (lf 107757508804676) (lf 3490073) (lf 3490073))) (node (node (lf 1384489) (lf 1135023663994601556) (lf 1384489) (lf 1384489)) (node (lf 1513271053890756686) (lf 1112519959374577678) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663525040) (lf 882808890587643918) (lf 140753663525040) (lf 140753663525040)) (lf 3195229))))))
set_option maxRecDepth 524288 in
private def p33706 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac28b4c2930f5620b43cd8224a2cf0e848b183fc8ebf1eec3af5165a2c64572851c37721451afe09c86bea2c71f8c8b0c76300d1457e1d383fca2bb0ea41fe4067840640d2032c0650016019a8adc59f22b308bc10b50198526182480c87a88483010c1208080a2af0b248aac2d30169454e0b982b0a2a3123c3105125a24a0f8c1f28fd08f5f0a4c3e287ae8f0b20d43c2511d8b4244728a5c2b1008608dc0424ec1893205e48a54e6f9d8204ac0988e6e9d833b040978e468ec720d43b1514f86f20f427ffc2731ffd4536491892f0de224aa8a5c121002601fa8a4c16321f9451e34286dea28b00ec010805c85e309cc19782f0a28708fc7fe459d8c3216742ab85e4a28309cc178513f847e44f62cf8216a277168c3105139880e1882410c8210c1144de13c80bc8f2320543c85133a266188289ac435072143d60bc90f4a2571034262442187a60ddc21084bc88671d9c0d2c79303491086219842122551e0e3c188330f8d1fe641687f8a2670dec2d083d0a263168c2d08620a25f005410a512d847e441a880c6d5220142de24690b6a2570f442cdc59d0b361882894c435098d449e1bb8023076a0e32892c81f1f5e0fa47d5481f87be0f747de47ef903e1fba891c143097d448600d83d0a23f1264091511d83ae087286ec51521b9446e36a85e0a0870f4c821511987a2445e1bd8620a22b0b4c1b2511389e612c2888c2d106cd443e1e7821c8ed71eec3b5510d84f2036405a510b802a02023c9c81d0f2544262cf82188fff20d43ff51078b3e1782882c8010961440e2cf83d0a203144427450ff891a1b5428684e8a1fb028c35f50fb8076021c03f50f985ba43de2cf821ca1eb028c24c8120a1e7196c32b84eca1e3196c32b84e2a1df0f0c11b81d5042d05fe0bf83350109206640c8382a1db01a43b08763106620d43c1875b0222000402550eb885e11da874c14503a1439e04590e5846a0202867c16f219d438e05b82ff01751e1e40e8786a1c310ac0a384c0a1bf17d42f050dd8daa13a234fc69f0d52188286dc76900d1436607c90d7885e02da86ac0f9085e028c01280b6a1a709dc13a801ea1a303f404b50cf847e0212866c7410baa1cea865c23f010143267d084fd1f29431e3348478a18b1fac40183fb077212ba851c02507a6428a817c3d7205d430e0b4816d056113ae27f840089cf13ac1e384e6a1830f241e784e4a0bb195c198905c8dbf195c36f50bf80460ed41c750bd8cde193c37485c50d9542ee0978eb0a1730a6c14b818aa16f143c26150b58f921f8a859c76b0f761faa858c12f1e0d42be19583668ebb20943ae47bf8f7e09ea856c32b0e3e0db2855c1311cc10b86135810d05c142a613582e090872114421466b8caa0b6433550a78916055c08850a583760daa3e4c8350f91428e213838aa143402c3b0509f80d20e0484ec76b0f761f3a84dc7d5104a1dc284cc80510661f8284bc04501c91f0e3e187c51081425607e805e8f4320b43d047b1908a1ec2849c12f1a91424607c80b68f3f13b428f474d8e9a1e7c13d508f8cae136c36f82a70895419e833827aa11b1954335508b8206017a82bc65520ad422608181cca10f19042d486b8a10b03e405a50838caa0b6482b47a585a20cac12a83668ea31d443d2427b84d209ea840c6570cf61b6a83fc82920fb20ec3f7507ba0e6038a830c65920c141e63e0882b905a20aa83bc6410d7941d607290738e9e20ba838c67b0d75061e82f88288307060c1538186a0df191435e506d8ea21f0a82cd05901c91df6416877ca0d7195431d9061053219aa834c6550c7e0b3c3355067a0c6038240fc83b0ef51d563aa881f0c1141963fa8778a0c7417c3bd50618a4a155a3dfc7bf20bf20ec3cf505d8d0e1b7a3d3c7550f4e0a4a40bc845102d416e0709015852640543bc50598efa20b43e050578c7219aa82ac61d0561414e33d8620a0a31ef419e477f81ae0ac23a7c74f0efd413e13986570d0e1882141c2710505413607e8062a0970c6433a82de8feb21143fa50498cf61b72361c51901f2050c0e846bf892604822a1c6c30c1a1afa1a2c313068a0a4c80a87bc8a7b19640fa852b0aa90dbe29e860f0a850dae1b7829706d5411e5908b790e122df2822cb2317221bb45c950438286410621a84bea07f059c81ec0a3024140ee323853886a30d841a882b090331f342c3c5870e931d2440c47cb904a1f2a81cc2a506cd11163298444844f089c149879b105a1eaa109c1f10ab108361068299042540de0fc85250aa940d61d59020a06708bc2ef4801903a2002818c203009540be2cc83d0a05b164c1e8502b83ae1882814c0f50169202e3e6879790161e5a813c4950c4140961728165023d408e24c83d0a04300bc025501f845a020280ec2d70415406e169836ca03320ec41047d190661f4280bc2930f3a405642287a6a02700d40375003866e19ec80150118ec2403e419876ca01b03bc158500b90661e0a804c4a50c5e1a4a409c8151025401e18882df84d60b7a802c4030881400e32b84dd0e261b7a800c65903e20ac27ffc3310d0e0bc27fec3f301093fee18a819906893fe632b85d70ab707e42ad4ff79fee2e242ba8ae89fef15742b18aee9feb15742b08b4a9fe707c42aa4ff18896032c23f4fef83e2155a5b6c6510ca62db27f6c2b5067d28c615a82bf1461) (ReplayFast.packedGroup 6 0x462402552158d421882909c3d50a6a14dc1c39151098a169c1e8520b89361882901d2031c06482c1db521187ae16b48a7c6b10d4245448a78620a41b058c8d0520b9eca0f541bb8f55073e3624101920b1ece164c1f983d1241a3c14907c3f30b26022c86e85f3046a09040b781630bbe17842ab86850c3e127a906cf650b260ddc1ea83f307a2161c6458c8f084e146426386b122a214d48bd800b21ce3c12905c02f237f0f942a591bea413161c3f8858f045a086410b82dd002a01f40a581631cda04bc0895205a40a01a2901c3b724063d846c48f55005e0e7c2c3820300961d6c3b18069025e43547365207804a4362902c7650eba0122901cf5507ce3624017839f0b0e080c8c3804b091a124c3ac8f631cda403c8c252018b3216c28ffc2d9041547f6010908aa3f71d943e591f9874647d20d3c0870076069c0b6816923ef20ec02e51f58a620e0a371c7410e7e19ec37151f386621a1c371514987ca45228f8c3bd079216c28f7c07f00820ac28f5c42f072147a62c985f30b611af6081805c8b0f161c35e8e031eca3c148eec599045a022c10c8217002a075c03e808102c60bc41de860d23d5045604c81148f130fc427445878d7a380c0948f651916323c1ea8f050b32022c1168219042e0b7400a81d500fa02040a581ab02de058c86182f107e6098412d8f631cda1a047b38f550bce07fc103848b0b6a152c6c481130a5e0eac2c38788a31b107421686208d7b04a47b28c8b191e1af47a591e90b263c148ad85f3045e006400a81d703aa08648ee808d04be0984103834f03560d8c0dc82b101ae46342ef85dd07de41728f6c487022947a635e91e8a01b120c2574101820240328f5c6810a7e16d28f4cf4b1ece477c7aa51e7870604a48f2c7cf23c71dac03451e1873e422a8efc3ed006a472e29883a3239547766c491db80d247663b287cb23af14c41d88382a3ab0e9481081dd0705472e1c1854b0f8e1f441cd46bd82523d941ea91cb0b263c14117915b0be6086400785b3239e1af4130825d011a07fc6c480691eaa1d943ae90348d7b1a041a78363228204e435e51d387da152c8e051d1865a45028e7c3d50a6e16d43218390a39b14d431051cb9eaa3d9c1f68f650a9647048e4c3d52359471e2c581dd0b0946b6011842f235947168b087d2a387190c35e51c1806a362410183ab237f012c1cd91bd8fa21d628ddc6d509c546e634482f0a36f403c03651b58a32130a8d9c2a5041546c6009805ea0470fbc81151af885e0e2a8d6c3b5071546ae8c48382a35319241668282a34f040c03247f1890e120c73687f11ec546961b1808d039d468e2b985750095468609a903ca33f144c272519d890e044a8cdc4250c41466623081d0a32f1ee44265195804a0e428c9c1351fd9464624c8820a2ef18ec292853aa2e71b5439e40ef81de20ea8b2cf5522bf1d943ae8066a2bb192c14151498a960e6a89ad03d1cd944ce1a79172a25b0f4c0129134a25302348bb5125805201b287fc0e901ee0ac286ec08b046a0fcc04150a7805201ba802c3c9042d3fd61e991289fe31f0c3494fed814602da760c157214e2116000806c9077081410382b090731d84807806e906b09cc899481986e620622cec6150b3920ce32d8ff0905b0f6c8b2482587b6457a411c3db22b920861f790dc8aa319442a8438186e60e021c2c37307090e0e1b983828883194c220481f8ca64012331c64d0cc5110e32984428d9b193c36646c98c9e1b22365c64f0d950e761ba839c872f0dd41cb439b86ea0e6a40dc55f1fe90e661ba8398902b0c447f64805826a45223e2c7c522491fee1f9912c8fe30fc476047c587b6207a3ddc3ef21fd1ee63e287b88f031f143c04757905a1d5a3a2c82d0e891d2e3dd874a8eeb1eec3ba47a9906a1ea2004c83500111e5641a87948fbf20543fd47dd902a1fc23c5c8150f151f6e41d88208b2320ec2c8409f9076027a3ecc83b10711ece41d87b28073211401c478d908a1e323a3c8250e8d1f5641287d48eef20cc3bb474390661d0a3d6c8331009182641186088b23206c2c843bb8fbe0eea3d5c7dd07751ea63ed83ba8eef1f641dd42938f5a0a4a3abc7ab05251d4e3d48292813f1ddc04f40398ea600e23a2c757007100263a280088e971d2c00447478e8e00223a1c7430011404e1f39012a31f008c1c650bf86ee42fa85ec32121793fbe32c8feea093195c82447a58e3e1e9281bc659206d084e32c82128db7195c36d4a31858228c2371c6570dc51b7632b86dc88170de4205438b86ee0e2a370c6570dc1155e32c85568ab719642ad45538cb2154a7f9c6591fe5155632c85548ab319642ac452d86f614b21c4c37707110e461bb8390871f0ddc1c7438d86ee0e328c6c65b1fdd112e32d844a84830fcc120518b8e46420a5b6c64d16d9207620684be9013207440451898f921d6a8c3c519208145462489150a30b055c036518382c20ac2820c3d3208146060a590fca2f3022c07a9145040e08148619179039108c604585190d8603e4215835f0396430c0218231010245fe1de83c7097d45f611882b0a2f70f4c89ac377226943961f990e4a2f3430c045834f048e0ac4020807ca2ef040c0e8517580460f4c1bb8427076a0e2a3b6c76d10661d64033517386be45aa8b8c681043545be06c916d8296072a8b5c03d007e)) (q (ReplayFast.packedGroup 6 0x9c03f52958e8e1d9203fc3f102de01fa3ddc14b0f754a4e1b18264a5231dd43f5528f8eee1f82946c14d00d94a2e27f83faa513019c41292878ebe1faa942c6d509cd49e693c839aa4fb0f6c93e882ca5071a842058e6ca5031aac25e527f8bce20923eac7d50fc948862c985f3046a0fcc12092210b6149f601780690ec21d943e8875d073649ee2b490208f1305bc3c452798ac640d293bc64b0c4149d61f5815500e1202e4058382a4e7004c03152718932062203bc3c700ee40f2937c649050549b6237904081ff03fc05b526b8d024502934c319044d45968b2817d00fd499e24b84951cd948fe01a83e700d93d9e83484789ec71dc43ea91489ec31d2c3e783829eab10341c04f4b8d0e0cc436e4f05865e049275fc49d093639b629a85370c41161e3ac87d12291027e80691fb0eea200a03dc07b0b0e3afc04f8129025604c473692571ec1380e0108435225a02dc05e864901f60a0a647c50b0979322e1eb85b0813f027c91f8f0482ef052c81e409f813e380c1e2807b004200ec6458c8f1e96028c00f81d502ee3c127a5cf55013e380c1f98f6707e23d8c9338f4b0b0e3afc73691f924461f1c000900b226905de01d8089045a01f40b9c17302ee20ec15880fb2289499e1de91ad00f548fe04f8e0300f6362601d8d88a2bf008c1bb83d5231e0e2c29a909b22be4632083c107247d4466350922b22314996246902ea4330fa43bb516580fe4594040517d884648aa8b2c33322f9403627a900ca2bf12741e84d898112407a646c13d014604923edd1610eb501ee6c487db1b1201ec6468f54a2a7080c0275135829e122c0884c8d875632327b2c517097932360178f612146486203dcd890fb601ea41ac04100860ac23edc5871d7e04c48b28068895f05dc8a9407b80f63d52207d22b07a101ee7b0809f1c06161c75f8c8f1eca0f5c2078129025639b424980a3207a10ac92484bf024a131423784550d4202dc20588350b32003c03d8216881f36248af806881bb100c220841520fa1fda04fcf55226a3d847b280dd095e161c75f813100d21d848078c8b1912323464783e7006a494403691fb1cda05447b18499004203f405192631e960e8c1ba80690eca1f2c3b087d107320e6c84f83830876100c40f85450a421034207852f0fee11ec20580bb0fb6027c31f866d0e8648ac31081d30a5912be2c38ebf026201a43b287cb076a3d2c8fc8f5481bb3d5489a8f611eca36242c38ebf026201a43b0900f0fa21d943ae8767100212bc6448c8d01ba0e947a58485804a498a06ec0290096012401483e700da054406e8484a4c70f548d744af8b0e3afc0148131191232341cf80490096036c06e8f55090b47ec1f39013073201b40f28153032e1ebc3fe8441103e1214257526181f645aa92fc0ff24bb03b41585135a26a3d5292dc0fd1fd94136010904ca4b304f47f652418146490291fc0eb056147ee1f5815500d944d62c38ebf1eca48fc7a592511cda47ec89a83a51b12495e0519255804249062159240a4a70084920c0fd016d44d61f38035226a161c75f92511cda124c1eb8c8b191e0e0c1c0852f081a131425f86b10d42494c3b887d507320e6c21d85450146102c92052538b0e3afc03681550a163d8a89ac7c7201e44d28fdc12923f601a2926c37b2421492e223840aa47f3d941bb924d247e1d64033924aa4a300d41f3924f829a04ac808c06d202201a2926c3ab249745d46c4524987ae1ac421b84c4a48f164c811524580d2490e3b287cb23e9490691587f10c4148fe1eb923ea45b00a4024521fa45a01a289ac5871d7e487c036814b029a44d291fc03507ce161c75f900f0fa201b41cd814d02aa152c7368f631ece48ee2cf90228fe3075c29645878fe2040c2c351c18452085a2c3cf0523821fc42c3808d004248ec02f80130c9702d432580b6a47b1a04178523b811a019402f820700260a0c05a523982de0fc487d5237810e00ec865c3f3219547068e08f04a46b10ac05c52338a36130a918c2cb050547063f891c10b0e322c6479178a1cf0fcc873522f87ca152c1cb51c1a3823c12916d09d070548ae2cb85958b2a18828e5c0b522ba02da8e0c39f23823d2c29883830f8e1f447018f651eaa0f9c01a91cb07363d9c2a285f30b2648ac1de9032a45717cc2c992010b6619048ad922983ae14fa913c5f70d5616ca901c39b043e15142ef51c1876a1fc284dc5970b2a46323f8d1c12406362484d87f11e0948962bb8a4ea41f1ea440347f181163d842c38f651eaa00bc1d587f11ece164c1f990dd046a17cc120920f2412058c2ef8f4b1cda4184097853114d548261bb83d507a11fc61ba858701161fc41f2854b07361f4c3c292090f51426e7aa8d892406426c0179225243348647a55225a406428a911c3e52395488683085dea3a712741778124a39b0ec490c50d7804a435a8e0ce03239a3d547b083e71b1200a47b283ab0406474c8e090211ece15143ad87590b261d8c8078069202601b4097821f02963c1473685f323420f1c2ef521f891a124c7b18e6d230b0fac8c251cd9c06480c6c491cd21373d941eb85871916323c1d8909aa39b36247b283d70052161c6458c8f2432426e7a58519230e109c2638491091e0e2435891cc817f0e6c84d9012817302fc00680b8a43b166410b521b8052486610191d7242f) (ReplayFast.packedGroup 6 0xf3c2d284c4a70b00bc1cd481d825220729c1d0172585478e09888038962478c4015381a14201a29bfc6ad0b5d4a06246841987ae4a02209c4190c0a104a9bec2b901c14dee063881e81cf1294317841881bf039c14480dea6f319bc36453778576198a9bac63f059e0a0a9b9cec10ec144461299110a67f0ebc01483e10ec21d94807875d00de01b4025933f01860c7c0f293718586416a9b7c02907c24a7694e8048a6db03f423f4833906611d29b5c3e507314da600c800f01754d9e2018414a6cb093410b45218a4240629b1c12b00d14d861698368a6bf17bc200535d9342267c2bc8994a2434484092535b875e0fea9acc3d307214d5e1f392f8a6ab0f841fd535382ae44924ccc99913360dfc4cf535193d627e41bf8a06a69f051c05c534d8c52198a9a5c4b50c861ae29a4c4dd066e1b829a3c5311c2d4d1632682c701861d5a98cd319159a1594564534380524a6402540dd899a03729a0d1ab267f0ebc024533d87c201ba99dc3ad07662ef211ec239047a0ac299cc145266f1abc2604ec1a016403c1f58ec0a66b0eb41c153338be23212998c52f075a487a997c65b0caa11e2067c0cf003d4cb633792c50d261f64423532b88524542994c4cb103d4c9e421880ea64b0f840385323a6424c8c6cb83a31b414c8e1d883ab1efd4c861d683a707663652985c3e107f94c269859308a63f18c413d86990ea2210298ec56d15254c6e3d88836a63315fc2b48b46a62f159c2be858115d14c561ed83fca627196432b85daa62300a4025530f801e086a986c42b09814c2e985930d0b0215cc572530da6162bbc2bd8b86a61715f42c1857715c54c26984930b167e15e45a5530b8aea15fc5a0530995962b342b88ac6a60f003400580d6a36f00a48db8760a1bf1b5486f5305826e4ba2981c14b09c94c061ae81cca2530d8c894510587c24492263c0350735130626083c1098d0bbe17682ef0db90eee88283baa5ff1b1c26b52fd8f5a1f1a97dc2d7041d4be601a8398a5ef13bc8b652f58b32086a87dc3f321f54bce28e835d03a14bc607a8021069e0d641af91cb22d602848fb52ef87424a2a976c0fb25d709f405a51f7811a47da974c3c307824b9e173812525cb006410d52e3805e0e62970d0b507014b7e0978068a5bb028c2dbc2e7024916be2d783c30b6d156e2e9855aa5b707b410552d9818a0ae407087790ef61fd482f84410c0a09ea96bc01f21a607cc158467f8186065c072467d8cfa19fc1e852d586421b2a121c24302da020a969c3a107f54b461bb83d307a14b3e33d87130d714b3633b90a8a5970c948a052c98c5e12ac34952c7837e0bfc1b452c58cde1b2a961c62f057e09ea960c711066a175482452bf8c5203848398662a57b19143409141052e0a0a95dc6ed25730c5c1a052b38b9e1b82956c31506814a9631486f325134a94331528381860382178c11905e148ee91d8acd1592157c563523ba47615e42b68b3ca4772d1c2b18b40a2f70c54889c6ff0582198c83cd079068132162c985b2977719ec36f4bb98906444a410c48d07de0f423cac7951ae6361c1db839f00f632146c58d8f10421f8c3b18069025204bc0988d4d21aa3582410c59907b62ee45dd8377251620941fd8d610bce17ac2f784f10b6616c46c88d931b1a08bc34d923b24ce20841788218990b01ec1db84271772361c5dd839f1b1e166464288250fc61f843b187d100d204a49568d91229248bc01a843b1a7608b410b8019001e075c8bd91cf22a24a0c2624c858bce17bc95985b28f2b0edc1cf807b0f2a3c0c6428f5725723d6c1019288a57301a494f8129025e3af486a8e6aa51316643b287630eba1f8c02580291c0208b410b81d503ae155c95c91378be60fcc2ef4c85876e109c6428c87073e01ec10191372512012c3ad876300d204a47ad92ad25733d7495bc3df0bd60ff2956c59906ee4aea944c427190a321c1bb80291c0208b47ad8599042e003c0eb91cf22a240bc94083d91ebe17bc1fe513784061f8c3f287630eba01a4025804f025200a406c8f5b1c02166411682172163006400780b68f2b0edc1cf8795216143669489012a16301ec1ed927d256a04a478690d91e0e42c49508e5921aa3aa286cc59f00f64a2478585e70bde16cc3558f0e8f2b0edc1cf807b255a4a241ed802f00ce1d643e8839b0aba15143ad87950bce080c93e812921b208bc2cf915b0bba086400c81d3001e09d40eb86570d0e07848c69136a1b300941ed92b521b249f286ec22d0b3e0fcc87390dd07a200540b192b6a1b304a47b792a1025e3b1c73a80a321b14ab61db839f00f64ae41cf8427005e0f6c9448067256a179c2f787590eba1f443f2839b07f615142779041098e0f1c1e79033255a3de295dc22f0be647a48ad82190b66484c0ea86ab07de418482e85dca56b00bc8a485eb25694ae6094927d00f54ade8dc90f6a56b1f5441152b38d56364a958c40b0b294a0628b9280a55f102c91552ad8d563df2926c593249a0f42782cf052079036e01783730eb61f4c3f1804907320fec06d84f9033601a484f876501ba1f2c3198382a557022c0b781cea553050c11852a7879e16c2952d079067d4a8e20d842924554a8694f90b325154a7e0988068a53b4a1c1fd529b892604928ddc3ef23754a668db8758a07f04d481f45958b6e16c433e8594a52f))) (q (q (ReplayFast.packedGroup 6 0x4e142a285871d9232a4653928d1c1a0fcc9688491091e39b4896528da01e4a349dd8e770273124c09c9186a51b123428783ef2605161e3ae87e50eb21eb480783db07aa4a2c7b885871efa164c9f78e7727e24a3470653f1a5163dc41bb83f310424b447bb848109f2053c20084d70bce1b142ed53ef86ee124c81192d11eee0fcc8fd8e0c931b080c4c651b98432021408ec11d23714fb627c83fa8ba305541f584f5090617429f5c3e125154eee0358f7727764fa61f5806ca433120c90c53e7874e45229f2c3ab22914f8e01d808921c94f861d98f68a7bf06bc9b045e3863a19dc16f91970d9517762f183c90bb94f76051811ea7b714fc1ea853aa7b3112427253d78dc24174195830aa7ab19d434953d38c5a19d434846358c6a09ea9e8c4cd26f54f3e2539366a0b3030c15f905925594f3606280e08f7b1ef43d887c10f4209ec30082dea79718c413d53c986821f0c34853c785924f163228282a6ef18ac9bb53c38cea42a29e0c3350dc14efe37693bd8cde1b329ddce0d02ae3dda9dcc16b02e247da9dbc3e1236f46dc03451138c4a444a9dac52f081a0e129d9c6af09854ec633b86cc8fb700a43ed804aa75f087c2f3825ca75b17bc98553ab8a5e487a9d4c575243d4e9e1948368a74b18fc141537187ce480a9a9c5f725bb1ab42d952a58d6e16ca94dc867003d42be16a871b215d42560109094a5331b5c0b884e89ec700d47b151a78c7619aa2e8c5d109a945be41293030fc100de01b8f18a1b3436441245b7892616da661c6b50c413306173811e997b04ec96e4a198d5e4e72501c3eb26a527ee27f83fe93d70f342f2411585ba04524f0c55f1381277e8b183fe931f167c2f24037806e263c7c749c9811a469a113c035229105461e1821a806f3e3c2f38cc1197a054470b83e107fa1f8c3f087e50ec6403c3ae8227006e366c2c689c7a14e0794014806d0092030c18f9370806f089c7698f8f07c200dc65f8cc3101b023401080f500ba009c037821f2266096a1cac3cd003d05467c785e7072a022c769822702a21d8c1ef87e31f4610042fa85031f490e567c785e7101a0e524d6c22d00f920364d684ef101a3e3c01b85e708021f8c3f087630f5a01a409489c7029606d40b1816f04b639f47ce8235025e122c1ee8fa31f2e135c28d86c71f49271e23789c9039126b67c785e7135a271c20087e30fca1d8c3ae806913be0364024802f1f09277e09481d113930d647a749c79f1e271c4d6cd9b020600dc8a2480d901a3e3c2f3839582a20f6c7c24151872a0ff2018c03102a201b24c8d299009120364068f8f006e179c4c889eb135a385c8d38d9b138f27244ef89c71f39277e0b792ab07e2093c04149c993223e3c2f380d913923e7403f80271f0a01249439314939326447c789c789ee4e947d28f9706c61b0a4d6c3e107fa1f8c3f087e50ec6403c3ae89ad234e366a4d6c3e1005201a40368049025245ba4c8cf8f0bce0964045808d1c2e366c1f0802907fa1f8c3f087e50ec6403c3ae806900da0124094814b01b20732406cf8f09de179c20087e30ec620346cd8991011a089c7694991806e26dc4068d9b00ca11c44f9857906de27b2406c80d1c2e00a47c784ef0bce10043f2875d206120362f38f8f09de203401b8203136d20360458401072b0e5476947758a4a154a01bc0371f1d1746406877500d901368de804c806f00dc769825504ae17443618f968ba3330c65f80371da6095c12585d11b364e8c70b83e10bce263c1fe87e30ec601a4094812f1e9e39f49c582e701460f3c092498f874e3e122e8c0371da60954125825703fe179c2e88e171f0a0dd41ed83a9005e263c1fe87e30fc21f943e887ad0eba4e142a2899109de26b40e4814b02de058c7ce8e7d09161ea426b91490b1e1b147d183f30bc926b67c283a901b2013a4c8c1ff03a20364026498f9f0a179c094882c8ba307fc2f3898c8b1b0f8401485d0806f3e3c2f381ff006e16346cd498d87c200a41d985d187fa4a1c025458d9f0a162e1d48823250e40821cac7e30ec6089e0348129026204ac7a78f971cfa0b9c051929a806f0dbc7c782550496095c2f38cc1197a3e141d383db13f616e42fa8fa50a0610043f487e10e92403c3e880370a8a17441cd8027006a020470b40378bce00dc4f789ed03be157c4e6906913e500de0ff805b006e162c2c6854f044e41a423681df139d089e50689c913ca264422a83130676065450180c5072a01b411340378cc200dc2af8a0713be263437f86f3032a285c50c9003135900de1cb839b138e27844c780c5006a00dc189822693f73e3c7c283a71f4617e4109854b138e27844f7831300b6263c0cf82bf141211b438e8461143a288495289faa37f00bc1d591bea74b13c47c753a38076081c10290c300f943a61ac90e8a74305940e4411180020442053c0a702c20482880c3ef22014e7e09d90f4a73b05041ae830ea737028407580baa73313c49cbc3dd07fd4e561ae83590bf94e4e1ef83dd1f3d036e1ed80daa54f0f04953539180460e3a9c7c26b06361eba9c6c155268549e63f187e10fca1f243e8875d24f20e0a9c5c2e70431448624e82eb22414c0e1f39302a7130f7c1fe5203806a403c3e8920300dd04b6243812d02214e1e1d78380a6071f44807803525f201b421d9302a4370ec490d45a587ae) (ReplayFast.packedGroup 6 0x304c0519241025204c46448c331cee040467a83eb09062e745e280290e8e1dc43d5806f0b1e2e825cecb9d04ce0084976916b23fa023462d524180120dcc81f8069004e00a43b48bc50f2e09b4134853103c207fc8265043825e4b7c85090fc99b700848fe80f5026a03bc89993a08013410c9208131025e04a41cf837304de09b49268cdb0702103425393550fc6002401a8c0f24b7008492d4cdb873e09bc13687c70f961d0c3f280352682303c0518c83185e39dc66d524da0864904098812f073e0dcc6198c1319124a348d78cf5081a0fac24183810f8e1ddc62d858f248708bc9c55241826204bc1cf837304de09b492087430eb21f1c3f083810706129c9aa8bc503ba012a920c39f00522f145d58ba5251a2f448f6d34123cf1f8c3e491f4a0870e7c1b99043207e01a401487610ec62f1480587e307c24d0494590fd17a22eac9468ba4a087410c1cf91e7253e1d8c3f193eb199d479e1cf8373213e01a42068761201643f46078c2f235f008407a9192a1fb09bc13591eca0870dcc01a903f84de09b494a8068a04b0e8c7b04d318f8e0e0a42dc85b1a0534ae2928ff299cf028c6604ba1843e4e2a42dc85b1a320f8467387610f8e1f846988c2117424d8c6224ba19742099c0a18519204a33141bb912d086a428c8bf92131a55409665183ad0702103426086b71a5534c609e80a309264094622903f1a4a14648218cc51a624d6c92a8bd69a6313dc698842b2672328a812c13d204a13bc2818d31085613043578ca2a04b0fec1cf90a3198a01a49ad902517ad422e28784be99cf09bc1368ce706ea00d43a150258252495a053c0a3024a40f4197802101ea029c8fb485b84de09b442d8cc506e640943a1803519cd4096695859919462e8413387610fc201a496f90250252308497480a3205732f417385b30b62474c24d821b0c8240aa42dc85b0fc60f846958ca307aa40942cc85b30d5a34c42f78c7389fa0ffa42dcc7304de09b43b1908b17ae00a40348009025204bc6108ca3014600945d0826704d634ac1ea8599197a0b9c8e9938b239e126c42d82511cda1652845c0251742099c0348d2b194604a409781310b323084622938b01460b9c080822925da460c9ee50258bce4c2c1d38ce69fdb0504187481d870220740344f7d86e6427a7bdc14309813dde01291ae9ee304f487e4f69892239b27afc3db07524e12647c48d191d3d4e249813f09893c3e1ef85eb23f242d41fc4101826e4092077c10100be03bc0304101807e00f4080883b00c939de0b38e769d930b8c11582149cef126409b81209c1b166417182189b270e8c90f423184623da2654c03b010e422a118c231074e3d7a653c54b103108c68f38ec90462364c73b87e3194e3d4c6548e0d010e00ec03f8f7726823dc2654ce770fc64c2c2f383e107f61f4c3b785eb1efa3dec2c98f5f006a404c97c84c700da087c2a284cd0bbe0fbc7bb4ca79cee1f8c8f38ec90462364c6548ca71e1e02347f68e0d2616490c2f38069025217ac7be822f25e209827f6c2311b2639dc3f193e3280139de3e48e7723ea3d4a73bc2311b2639dc7b8d1751ee139de1188d9323ce3b2407a8e771ea608c46c991c91ef539de1188d930ec600843e4806925be0e040948e77081a3fb28f3d1e71ee204c48b191e71ee208c46c9928b07c20f7c78792411c19479e1188d930042479a920d3e31ef9479e7bd91e70fc61d8c1188d9300d204a409592411ced479e78794010462364c9f18e0d07c249348f383faa49b08c46c993e31c1a164c1eb87e30fc2403c9268f531ebe00d492893ef1ced49363e483830a5e47a28f3d3ed1eee12341eb82311b2613bc8ba8f53249a10ac29791e7097d49369f68f7727fe179c1f7848d07ae32a4653924c8b0f007410b42318b0e3d4c1d88230a303087c85342319ed208c47af51058152007a118c5871ea608c4402c7e30f921f943ae91d4846308c40178f5e846308c41ed8f5e846308c44028e7707fa46047b885e70a5e32a46538f7b07ae441421184370b2944168828231100a39dc1fe91811ee23dec1eb8ec90286179c1fd84ef0a5e4a9c25f5181a5be1d943ae91a2900b08c48828ec9026a460470690f5100a3ddc7b8934187ba13c41fd5181a20a3b2429783e126160fec2f38f7b254e40fc7bb84f11ee2322e2cc8c8a8463161c7a983830f9e1d7c02587c7201e487c09491051d920dcc6548ca726823ddc1ee83fb09e23dc478782311c1a4ff403691811ced4d062c38f5307061f3c3b591051d924d049dd8f70a683161c7a9934107061f3c3af804b01b2487c09487c7220a3b241b9850f091a40fc73b93fd1c1a05bc0e5808b1e1d4ff680783e100da042c0ec874aa20b161c7a9807b075e4ff41c1921f0f8e1f2c09481310256403c3f28f711cee4fb4249903d1eee052c0bc91051c19500695b8f7ca7ff4c547af53fd8b0e14c47a953ed87ba4fb29fdc02923f54fe624184b0a22f0de488b53f78ac64e129fad3710eb14fce2a589ee8b0f161c7bd53f189ba1b7a2c3cf5f0b0e019a9f0c3d523d700948f553bb80d204bc73b928d893240fa2c3cf5f27c200bc3ac87d10b0e45247be4587a7c23d7c03d83db0eb21f449c285450eba1f942c985871ee20fec41184f10bce3ddc1f792030bbe383411a8f0e8b0f164c7af802f27c201ec1ed87590fa2)) (q (ReplayFast.packedGroup 6 0x320c04290db05e2297452f8575147d2e964058599045a085c0ea81d7001e005400c8219014e0df410782cb05ae0b645d2853f0c8e02ea5d2c2690b6216bc1de83d70d02021486d82f114ba29842b88a5e901716641168217002a202c66780809017029c0458ba5175630cc1d782030a62202a5d2c08b045a16649c5821703aa075c10c826906fa2e9412e82f705ea0bcc2d785b30a5e14fc1eb863b182e28fc5308583243d2e9605381ff041e0b2c16c8c0b0a5e2e92605c2690b6216bc1eb82fd182e29749d0857114c101de81780771815436e0988c90974b09b41348ba503c230cc60987970256436a5d2c26d04d207844058797075e1da45d59363174930de6009043186d305e098812b182d202e136826910154f3e2cc922904354e8617e82fb14bd34661eb86b7028a42da405c80b03c1340e320853e999f0ef49eb40a78012029c5f380a7199e36241ec8a0980f614c45044ccfa7c6029c6514bc58d8e289a504c5eb17be4ff2053c0a707ae002435b8a090be6333c5fe8bed177e0eb45cd87e30a5e1d8c3e485b500d20e041e78bc4999f28242fb85f30bce029c35b83d7011236241ec83c707920fc42da852f27fa333c5ef8d0b19ea0e8c363921f0252130c26293c708c227da667cd0317bf20941d092f894130584053c009014e34645ef85f30bee2f9c821803b011236241e283c707e2328c9d08c131a16333c67a920d01460084279854b0a3e007c29e8a08a743410c5df83ad0fc61d8c3e4929f0702103460591af18552f7e053800917ce346482180a7279e0df49f18d89078a0f242d885b30a5e190465193a1007600840519229003d029e0048d1917be14c40534bdfa79e34645ef85f3208636241e48bf4984304c490f4bf5845a4e2c610853127412f7e9ef800917be14bc053d04317ba029c5f68499075a2fd4a00c38327ff42d49a04bdf80124a9c5ef502b814604ec2cc902aa7bf02249eb4d1980122fcc9f18d19252a33ba9ebc599045a16cc10c82f704c14f3e00483bd279e36245f353cf80124f3a5efc531014d0b9694f90b313f5029e821826717da2e645ee813b01460eb409292ed243e0b94098916b014e2f7a9e7c3c1077a36245f99043197a2f7266dc08d19b503be04680eea3730f1c8dc53a3810e4e8a9e3d08127ad4efe31b93cea71b18b43485059832a416298cc3eb27194bbe1ed92eea57f0b1c95f528385724a0a8bdc62522f54ad61d992b4a533145494c5317a62e4c62976c02125d94b1e16492c6a7630b6496d5137846a44da9cdc32927bd4ce6010939aa59b0c5c9df44c787ce131a95ec31d2761492e28d9338a3230bec95e512b863a4b32121c3f30485409624a924a9ec3059c8c8417f87e205fa641c301278d1fc62d087f097fb216c5fe4bcb879216ca5e2c1292255203627784c28013320c0048599101a2f1463183d70d6e16d4297837304de09b47b08bb0978b2034641859906e609bc1368bcb07ae1adc2da85b30a5e17cc42d8b9b178a3d8601483b11ec120364068c5527fe0f5c2cc8c830d6e16d4297837304de09b401a9024a7ff20340048c62998314bc5cd480d9906166440683d70d6e16cc2da85f70be614bc42d93ff274233045cd8c331a1602341ac8145216e0c3c67a93d720d21b1c516ca2b13d21bfc51653ff827e0b9c9c5824f06154ff666793ef875a2e7e97c83fc901b320c2cc8009173e4fbc60b8cc1186e33bc1f083ad04ce09b4134853107061f343e38797201e07840ff880ca7df4e2c117853110b62e6c67752a587ae4a92660c26f04d604ac6604bcb8012486c5e553bb8be6456c8f48c8503ae1ac429f53a19736304a97cd0b5070549360948176990749346415295875a479c95b524d86e609bc13680350e8649063e391f8a14304f492b4cc1829a01a4850810e991314bc2da4c2f8d6e3d4a5cec5990d6e16d25cdc3ad070642d495b416187ae1adc080c5990b6500261b9826f04da00243e38743006a402c73b8c0f01462e7401080090f9e1dac0348129253e0dcc137826d0f8e1d0c01a802704ce30bc62a8b9b190603d40468359020247dc0b081c8977f0eb495b45c98b92135a3a3c2e725ca047a004cbb7173a002442d83ed06e609bc13680fd199e00d43a3903f0ee204a4098806d191230cc62d814b06b202340e44bb7875a47d25cecbb72086002442d83ed06e609bc136802919821d1c81f8c130ee204a4051806d173a32225dbcbc5176e2efa8f6c0a302020d6409a8cbd05ce0f3c9ee821b060e08640b08015001e09f496b50fd89e64bfa73bc12f21f91eae32485388013410c3d58bb70012303a5e8c3ad23d900263d58bb700120eb45e880690ec61f8c9f58c2e97a304c46174bb787c20dcc137826d006a0e843a1903f0f8e1f841c084a707f500265db87ab001246bc946840d17a2009c8fe808d075a0e043e587e5268231a25e8c37304de09b43a187c7075a0e025dbc7ab1982410c5e88bb7174933061f0837304de09b40148743207e1f1c3f08cc097a31eac1f0837304de09b45e88743207e1f1c3f08131175633069c384a726b52f4601a8029177d2ede3d58bb7251a2f425dbd28d06e609bc136874319821f845db8c97075e4d025e8c3e100522f4427883ad23ce0fea660c13501460f841b9826f04da1d1c3b8806d173b052c66047aba08600241b9826f04da) (q (ReplayFast.packedGroup 6 0x3cba9fec51d0e7940661889018a61b1464986538181f214640a184c1039a320c05c521181f210ac908513582564e0489a52858a224a129fbc3a31f5d4c9e0fc8558a26b04ac89a530788924c1a1cbc3ad072d49ee3208540a3471b3499385049ceb03f4215847e872f0e5c6bf8f251cea468c1c187c70f9e1f443af927b1ebd468e01791a30aba1d643e88f5e9ceb39d479253df828a13029ebc5a3042d4e8616482b0872f0e5c043803b21964a547a143979d6a3c941ed93a122ce0e5c2f58f42a74304a409581311cca495c79b439787b63ad4034921f22ce1d843b187d10fc60fec97793ed09de140c79b8f3d1e8a12348dd843b0aba0e5a9cbc43b08e94cd613e80b8a6630fc40b78084a657196c32b84e6a4a7021c8655211828602da8f7c6df0bc947465fa9340a373479c1fe50cf87e2433a824c71520911afe0b186bea2cb05041ab827d03a2118405c5145864e0d9a89bc65508f9446e9e280b8a04b0cac370441f883e409287cc7e309d5436e9f68f34a16f087c2ee504388a21cda812c0a5204940fe22391baa057052c0894fdf8806406273ac3db005e49e4411498f87e6195c32c823f131d045e00c8099022d35c613b82710175349601080eb014202da685c13b024933d606482b099df03ac05080d6823702041e283c907e2007c10e807d019a046a0c3c18726ed339e270873a999f0eb41d18cd48ff71b543fd4117a1f2045a651c3a319a13246276845909d1323624984c498c7053c24584d48ea71ecc3a949d38932274a62ac2e70615046e197811b0309312e1d183b11b411ad662284bf0d6a4542622c4c32656130261bc493191930ce4e981488963121c09784b098570edc430430f86b20c3a612c3c1079e16ca60bce75025e3dba2d2c3d70b5e16942da416d811608cc0b6807c98270f7c1ed8da8981f13c427e8dc2848703d48a240d1811608d404182430b260fcc2f985e101a2098430e83630dbd302e35b85ae82fb35c427e8d68808301040be8449014203b406b4c0789e213f477d4c0187ae16b41e784bc97970ef45e54bfd87be17ac1fc43e587ca4b8a5fac3db17e700bc93c4bed8bee0fc411a859322352f9e97c93ec97cb0f745eec48b0eed2f5e9fb90209777121c2418e909773022407e9145040e0fc401d808922c92ec6245814f02252eae2cc822d04312e962cc822d27150c36138827306192e7613b827302492e6627c85031fbd29861d083fc8e8f14bc908407787424c5201cc51d0399002603b800900722f923a2c493197905de09d817680731d1c03b803918b50a2e01d808723f900e63a280390a5e01dc14583d70d6e051485b8c6907ba0eb435b83d707061f2c3f283fd07f6179c27792a5079e130a145c0770e8a0a3c14547458e8e1d1401c807718b61adc1eb852f00ee30945308c070256487c1d08c5494c310ac7a94745807201dc5308c5b192214bc5cc874494c300e45308c37182e4cc467790431825298601c807718b614bc03b8a6097331d943e5933494c3318c612929f0262028c09d8765243e1f2c1d78385176210349294a5f8436474410b4a5d82f23dc251fc4f9272d1d1e03b8c4a807301dc01c8c4a8e8b4a7c615403982be00e21dcc381050b42d42004039850a00e2147c13702c60a362cc8746850b01dc142828b980e410c63142858282058c67340398072057e1eb8b9c807300e40af8cef1866410c94f813118261d9c09d880121ea33d427a848309621a3465e8267878206861e785b482bf179c0af90430342300494f87630fc64bbc60741a180ee309409d929f21ea1d8c63487e32731057e03b8c62807301dc00492a70b5e1a340af8c8b034200e462d41a184ce324201cc0391921057e2d7815f254e01dc0d08267a086483460341a184ce16ba0afc6ad0d6e1a340af8d0b19de30cc821929f0262304c3b3813b100243d45dc8cf482bf1a3403b800904ce00e6612929f026213fc01c8767075e4a8440083b9096100e6821828f050a0a341458373253e04c427f87670ec640fc3c988010fc612c497784830e8a00e43c7877902be038c0d042678d6e318a03bc00900ee2f9c03b800904ce17cc5fe929517d9099e03b80091732099c2cc92a517e6410c5ee813b25d240aa041c3f102de020a504c3f10109274e051812693a30ef41e485b48c33183430c853e939b430c8f740d1846a0fcc2c9913721ca178412f82610106034419b82d12001265e066840a87b31f949a042f18cb6034c158410f8d5a2eea053c2c9274d01de053837d0b3208b410b801505e217cc03b807d01020edc1ec83bd078e0fc40878a091945043e2cc8219042e14f40ea81d7014e0df49c5810f04d228fc1ac825b041e0b2c16c89d1139a15ac4e9410f865e09a40c681850536083c12d82f705ea0bcc2da853f0c8e131460b899680ef0bc42f98599045a085c00e8015014e022c51f810f17ea46e403b80690eca1d8c3e587e314ba2efc03d4a5da3ae2f5a03bc12900ee436a51fcc33252a3112087c26f04d604ac03487610ec6402c3f1810f226a052c04283f11a4a2efc67a42f18b3208b410b81d5014e0bc412f826110170b4410742f19016022c615880b0b3208b410b81d7002a0864134837d174a097452e853f0c1a190431d86490b660ef41eb808521b60bc452f8a610afe28fa52ec2690b6216bc1de83d70d02) (ReplayFast.packedGroup 6 0xeb41d18faca79f152c2989404a2830fc46c44d23804236245d590050032075c9e78d22a00b08b490e4d0386f60efc1e685b31a0616c2696c785100e135a691d34713a1330e098945285a70b4c01d80890486081c80282050042330c0b6923924ae4f8c6c4822d078a01f48698169274634b46918d00a00b507488d4d2399ca348c68b84f11e1d096e116825a9a5b34b469782b09987330c04482d301ea00848a0814128b6118405b80192009500e2f79422a3ef058c4d6514185a6040c01d816d011208b42cc921d00fa08cc10c800f02d2058c8a0861523ed4bbe23c848f08954696081851d23494aae0a39254a39730fc62182b0994f1adc1eb8ca68b4b1d8c3e4806907060e0409485a4994f3d4c23093368f0750d497744af8bee4aaa169ccc324ae0df401d808927c6362411683bd07920fc403e90050432006400781d503ae0b7419782d303fe081c02d93cf095e329ca0387830a624a545f38fe68f07515474991f51f9e1e0c5d84ca7843204649c591ca895f08b410c832f095e500c6539407a68e16d2653c531194d500e7748eeb0a623b64a019200a80b17ac40c44af846612bc9c58c2ca807152c2f38818994f3bf46538ede85a70864197823304be096c02e82d301920614158938b273617dc65053478d024d1a9e7c53f0c92191c9b45347a322450417e80b4a00b36241169004994f17ac65353378d6e501292bc39f198700ec04490948d4b1a946614b9989fe2e62891c5011f8d415630a905494db29bc536856514e14436a2e8e048847108c05280b6a127424c098812b1aa92b2e98b8b4b168a15b45654ea587ae448a739c1410d6e4c325fdce73025e3db25ead4031ce521169388124825b0534422812c94333b140988f6c942735b40988db881d7284c50c80eb0a622f5490f8ec50252500c0988e7324ae3db2075ca13143214c490f80eb288e3ba2075d1f50f961f943e7876b0a62487c5fd83e126aa0ff42f78ea501d64b7c94f93411ca6513477b40eb825203ac7784ea589de443409587451c823a92886ceff1c8310ac99b4bfba43614c46b68991243d28665098a1917aa0234298921f00f604a494a941722b63de25ead21b1b1d28665098a19248a2fec04680f528b613bc0978bd51c8142d68f68e889c8334048f68e9297f7023407a945b06b213bc3618fc917ab42d48fa4a19a48a284c50c812f24362f5250cca131432486c6dc4a199426486c6d891f50f961f943e687970a620d6494a930b1b8a179c2f7915b2842371c0e981ff143209e40f04a13a80e284c1be9347243e510c7044a13a80e4f3c5fd8bf906fa050c886808d01ea4bc40e88e2d0a360dbc9a38e410bde284a886c1431a8638b41be9347040647d494a91cd0f9a1f3c71f80030f2e1d7c8ad81e1009e0064007910ca79f4f3c716540786fa519ca038de6a79f179c9e75467a68e487a9e7c37d268e2f7c7115305a60a4f3c2d845a58a5e10342d2546587b64b4aa31d2d703ee0ac28c0d00f23014eae1eb85af184a4eac2615461a09e1772916c0290f8e1f3c3e5900f0ebe1f9491653cf8b324f3aa2fd17114bd416e1618029214e01b40f2905a9b7b303c6db84f71b794a9e2ca80a5254d322e2978c8aa11712340a1908aa8bb04c46ee545b82820d640e85459879e1312a2bc24b042d5156a23807aa0b7030c18f905a901b0f849aa880d00d9501ea038e08a75704a49d553cf85ce16cc35993cea8a704ac74d5451826a02d2958cef1025e394a93bc1d7019249da953d2a7256103ae010812b02623a6c68a8d17014632f4a1682e723a64bb41e7849b045608a410d82b103ae03ac93b544f84563832a26c499197942d685a9354a8971dbc80787c90fc20e042539354850b0a141c1544987c250a40c9935aa88f04ac0988e930e8a3f224c8c12b026235643a28db88327064c0cd8990a80f04ac0988dd90e8a38d2038d00f00e148b691683e126aa01b406c880d89de501a1dcc6b707ae302ca22943f0bce0f3c206880d0771511635b83d70b69424e8498d6897ab2f548f68d58a163166405c91912162086aa21cbfb1c6a47b40978dd8a88317b49c44adf87da122c0ab92fe95832b6c56f86f7158150fe35b85a4a4c30084030926100c942de2a290b6a87b0cac2f0543ba6ea02eaa1cc13b207940ce2cf903280e3087c0385437a7d650d6859929ea86707fc13245b7827e16daa18d0130b82131aa17c1311b154e8613893a0a20f1b5411791069ffb456c00a8ffca85b32f41e7938aa857210c366542987c21f8c3f087e50ec6403c3ae8069224a063c91652ab86b60982651c3ad189527361d68ca286bf0ec41d18daa846709cc13a821c80ff022c04182330a2605bc995807f00860fc487f89cd06be4aaaa13c08b284b08b4041542389ee0fe2a10c22f04b9507e00a800f00bd427e2068129213d507628c8103011a43a2a0dc143261926460148990a833195c2ee44ad890612b28f6ccbd079647b2a0bc00f002a006407a805d040e472aa0ac4ef03a1504e28c93dea23703e40a1842b22364c32a08c40d2325503e0a081d0a81b195432b873ea23f059c09b82e7223d502e20692e1a5c20ff2a04c12f0fb5501e0a581cc903b1d8c3e4881c932f034c4cb5405892604fc2614c8d827a323289dc21d223a44ea9fcc4f527f1500e0958ec4a66f051c99b4397872e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ac003809d013601a43b087670ec6402c3d68bdd0f261f8c5d88c6309ae19e40d193ed147e0c4437b86cb075221243fc8442976709d48028c1e8f7b13e40d38bd88f4318743de87a113960f7495049cf846a0fcc2c985f30bbd272e1cf89a707520ebc656848519c1269e044827504e62f042c28bd9105b08d487b47bd84e630da3d0c61d04ea3624649461d98ae18741d483a11766314421787bc8c3b315c4e58c6b184e09c413b861d176600843d08c6526821ef407e87e3081a02d43ff812920191e8621587bc8c3b272c63587a1184e187414f8295054609cc02289cf18ca30dc6048185029e145c1b68c790dbe025c095882d134e1bdc4d949cf939631ac1ee92a1184d272e61389cb18ca273c5d98c57140f0f6c1d492a093ab0ecca1b49cf9396319461387bd18ae10bc3c18c509397142c3d047bd804203f46b847a1984e0a7c14a8d230f7a0d941b687a109fe13e44ea8c648f7f18c49ea47a1853e0a541b686e506ca309c139827113ae273c3df8a0f0cea18c4348883d106e1e843d8827b050e0b7a3dfc6af06063194098899c8f7b309c691827304e2272c63a8c6509fe275c4e78311056a1efc5078a071fa61ef440a4fd38c3a184c13a82730dca1ae42d3821a940f309c63a8c6509fe348c13889cf03be281a3dfc271139e0ad413989d70c260a543df903110291efe31887be98eb309c69189cb189a09cc13884a118ea275c4e78fd30cea18c484e8ff110294276309829520631b9437f908d14193f4e50786b718dd31d6626850309f231e44eacc6b0d5e123487049cb989a09cc13889d51396277428184ff09f231e46328c6b0d5e279c33a86310d2620f441b882b10864ddc95e89e513d21b5438b8c750bd6278a691cfd318ca309c04980970076348c628878318ad3f4e613903118d613e4626829f05463f4c1eb933718120614095814f028e28ea818cc4d091a025c7e9917507ae1adc6288c57097a130c1b983a1213d3f4e04b917518a23a161cb80929a1704ac7424c4b876640c25d6c761253d0bae05182eb1a15284e324862093233f3427a8fd290330d4437147878b0a02240b68baf175a1e1c40c8d6d07aa47ac1168bab200a166470682e903aa39b4212925d05f2497c9b448198b0a02240b68d608f0f1614044816d1ace4a546b1458582da16143c383a7073e02242428db08f0f16140b680890f0e206495b87e30ec601a4a178a13174a424a40cc02506ee428c1e992b70fc61f843b187d12292009c869806902561e544c8874517524f8a3c3c58502da02243c38089178e2f246d893e300f516160448585074e312a2c2c58502da022440c92951b3250d495b4c87a13a321a2c2c16d011220642c285eb104a36143f187450ec64d8c6a74585874e0edc8fc854b0bd614c478787cd0f8e13bc3a487d10b0a48bc215865d272d510e116925ca4cb0fc493253e5828e1adc18693e387aa0ddc0a386b7214610d4896921327470f1c262525d842e086400c800f03aa0b8c05e80b704fa4972932c48d0a1643c488cc48d07ae10ac20f8c8f0d624462625cc4b0756365a92bc4e9089a13b28dfc4ef0d5630028bcc5170d560f5c60092a30b59450621385170bee1aac20c8c011ed3123c7b451278d5616ba885c02f27c9362611682e70429337616e8baa994b0fc49324c4789f2069a1e4c2e7271608541e4910a9607140c2f683fe9033311c40c811b1605321e1c18c870a5e0bf42d74c8787060e04297840d0b5e464405e4b038112359c3c3cdb11b5a04c403d822d175640145d282dd002a354c58187870ece4a7a581cbb1233a36bc0a58a089033311c08d8c47011236c403d85b9011240142cc81d503ae511495285550a5e179c1db8c4b0a7e152c324881903b62c0a623c08902da365a611c17913a50b4e0518d0a82db080c8df411b805e488a026c3ab005e080c026914881130b4c9f1811b011233240b68a21188d05b608d808927c60b4c6648d0919d20f6c1d3816d0ec61f8c94591751a3905b6034812b194a2f94611408982da0224510c023076a32a2044ca21023602246188c8722823372643c4f9034e30446728ba5190d0226510816d0112046c1d3854b0cb20ed44f74a21823628848a08cf8944305b408d84c9011200ec15482af1b1208b41de807d030a28845d582e700f5288630b860b0a76449a50dc6c7153105b608d82d302da450465d416d82360b4c6598caf0cae1964044854b0bd6288450d86c7006e17dc666411b85a600ec9f1811b02da348c6634bb9807605ca0b6c089007605cc08d816d27c60b4c76a8bb91f3e3e4416993e324ae4fb43f1876300d204ac7a88be51cfd046e08d803b0042434c1e28d889a470ddc01190d2823705b45dc82d30076022408d9095076a3dfc7658f8309f2069c73c8f4917cb08b4a1641a78916053c09583e9226a01a400387610ec61eb45f287e309ae16ec51f416d804200ec044816d01ea47f4121917910764e8c0d3824719de11540e7411b8076022408d8173876a425208dc03b011208b403e8021023607540b993e303ae155416980fd2886348c2a585eb006e286a691c0fd011200ec116807d1a462eaaa21c03b011208b403e8d8907920b4c10c8f8f1a470cbc6914173811205caa11c023076a03baa0bc5f7240134b63638d2ca44f0f241de9226a80f4c543ea9148a80b) (ReplayFast.packedGroup 6 0x32766918d8f075e3c2c0758c9f1d8a3d6c3c180db1eda32743b1836100d229745ea4c9f9a46363c78583af01d6022c64f942506c1327e6918d8f075e327c7b6934122e63d6a64fcd231b1e3c2c1d780eb1942327c9544e078932052c0904d8d81462f52691c30d075a03ac7854cd7899a0d8205fc0350daa0fbc2f085db043e151405f4c9d80f60ea41f18ec509f232747a78bf526b532761e9804514131e54851400587d6403c3bb800523f5274e1f790de82f705ec17689d282f308fc0bc8a0899270d8c9fe43619ee6324c7a691c906c1324e1b08c931c0e02247844c9380f60eb46498c99a3ce4c2a649cf5900f60d8478480891c0e17bc1188f73075a324c7ba8c9700d204a46068f6b0f064b7c76191491ce1325e3b087650fa21f2c263855d0705324e7ac807b0bd601ec1d3807b06c23c240448e07006a501a406c7e319261f823c7cc0d04610d866c6807b07661e3c7038361101a325c7b5929f1d86022c7844c9799321f943ae8d8d192e40d47ac4c999ee60f5c69190d51eea164c64c85b30be63c2264cc78f1c0e0fcc7b9859307ae327464c86410d42445c1e8849319ae454286ad2b700f5348e7b983d700f6348c7ba93892882179c89382309a473dcc8f48f0899370f7c9c4944107f6179c8df8230992f080c6c6480d9b1a20340178f58901b1d943ae807b189636323c7c06b06c2023c0c6807b1b1a3c247b991e500520f8464b8c9b2362483440687e30fc21f943b1900f0eba429c036804b00920c7c0f280c305861d5c3c7815b25be3dac6918231131a00a402583e1214e079402482c300da030c18f87570f3617b41124d238bee348a406c07b1b1a0d84784806b011e3dcc8d8920d23ca00a41f083fd0bce476411883631a463dac86a876101f2403c4064d238d56309469150d59b1a01ec034806b06c2023c78491b1241a47641188363245a4d5496f84a71ce243549c38f4ca41b0f8409481bb00d21f6c3b0876303fe403c3f190a7275e0ff2902c78f02b547666c691b1275a01ea1b0cd8d06c247647038f7323cb00a403d83e10782325c64d83d707aa3dac7a683af25424cfc03492df025239c481e814b289601b28ecd1d91eea3dcc1eb8f6b1e1201ec7ac80d1140e3b0a8eccf7300f60f7c1e083d707aa3dac7a683af25423b0c9068e7125be1d8c3f18bbe86c3363403d8f091ee60d8470392211eea4ad47ac43619b1a01ec1b08f75237717ac4c6436180f63dcc7848d8d0be6164c4c685ef045e085c118826104be07541b0820ea3630ecc03d51898fca1d74625517987b60ea494e517387b62fce1d28bf2a2930f8494680f5235e10348b990d51e9a45249698035228a0e8427e87c70462403c40683631e1145ce8d7840d251a1f8c3e490d51e9a45147ac51499eb24a3475e514587420e02887c023076a017a870c00d2361434e07a81410391427e17a821aa13b175419a86dca05340348228b29a01a40a2592cb29208a40345924b298dde1bdc3748b28a0630ccc12250298e062e5a806c7090de64032592c6ef0dce2c92806c6ff17293fc619982f09fa7091c1689144870b47941c24d8984964b6a4e3c9c700951276249813d097d0bae24e82ea9a471aac9194d1f889611e268dc6c302862f74641930c8833109c8bc85370a6a454420c453b8046463c1c586470a7534561f785e50bbe1b542ff4d11872e0242670c3ef0bbd335e2948a5e99271e14807812c8fa71dbc3e987e3192532e621a908a992750c498545a18b3214ee2d0853a98eb0fbc8834c6f8a2a45ca635c8410d21282601d8a088a5707d4295855698cb053491f4c63885e0ed423d9391234e019262bc27b02661e2c3d14c518e62423261fcbcb0bc130de54f8a9b0de22a125becc37187e2c7437b8b7c987f1bd43868b2a986f1c2438386ef1641309e37389e6984746248fa4c1f86ee0f4c4104c198cee0b7a606c3d70d564cca604c02927d12fe619583250d152f760a180f924692f66010827104ee03d4a284bd384e209dc8424bcd804240a25e0c6b727bd09ce30e827284eb164c1eb882084e709d465f827317a60c3441c8c6e861b02241cb427398de09d465f83af04e603aa13ac02500e203e4186427384ea09cc11682148137109c25e40718136269c30e807090730eb4075407197f20f8441c814d025609d413980690ec201c410a4bbd874203aa41ccce1006a0f8413a8273183e2ecc0948215043e20e40344127a21e049a04ec14701392ece14f82a304e609dc08f92711739272e1cf8484934f30fc30ec27504e64bd204dc61d013609d48028c3e8137187404d89cb134e0ddc01290d3004e00941388277085e02ec05e80d902524812186c42f1ae1027635b830c8137026c30e8273013a30dc5d98cb9181a123409580690ec21d8c3e887e3195a02245de858507b600bc1d48399198e0fec21d84ef0a0646ec6654bb384e6027461b808909422ecc6708bd3183e0e84095916101b52ece13a9004813b022404e8bbd196e13fc94f87630fc632b41ed83a907f50276044809d179a4a7c3b287cb267647d204ec09d105b476494f409d875e09cc6888d151846306409580690ec61f8c04e8bed1a3e1ef6281935e8f430d6c33cc6d50a221cf204dc61d0f42026a04ecd1b0b0a335a04dc0891766001c3de827504e620b2003c48b029e13e41ee81a7226a)) (q (ReplayFast.packedGroup 6 0x45d450447479d52024c1ed8c4f189a3c041cb83a1206a39640958b6b22ce487c1e2837b079a179c3a3503581262974754809706c240b69f687e30ec64d8c806d0a11cb13df68ba8f011e0600d47548f0906c212342858f7d1e1a0fbc2c993031e8e1f8493f4f7d844e1f545df4f7b9e060eb401a8f091d521464850828a99370f6c78148058d5608c2145c07b074201ec72c828b081a3df40978804851703d472c8c9b1e0e4b7c09787630ba21f8c1458dec9937050c8588f7a97eb00d41d393e70bd640325b5c069243e3df43b1852f081a1f8c64d93ed06c209d4786480588563c1a06dc0db1ae6201403d83db074a0fec27793150bce2dac6278c4d17ea1d6c3ac87c90fa245141c192e3081a14bc21d8f7b00da0f5c35892a697eb00bc1d2804b00f60f6c98a8bf507061f1c3e8856927092fd601783a5009615d498a4b6b80f60e9478391d1074a0f6c1b0928d1cb24b7c0978b6a81b735cc754807b074a036c3b1806926c604a4a248e591bda43d41b08bf527d93dce2b4903488674a7c098843285170a2c91c839f26820d827b6c3e10f8e1f2c80787d10fca48fc9ab84cd07f53dae2f594069ecf41742ee4f4787b60e9c1f780bf26e208c43f085ef10493d0611791089e7707ac00f4f338d061b6a794c147287d3c761eb848d0d564a04261840d1d7304a47be4e67885e4db24e4c1ed04890bc61f9902c840f040c4e48207040a399c0b8816b05e244dc41d4e679392040c046932b039e44cc1a7805f260e20ea066d05d066e060c0c49147019a04926fec4b90606150a6c1c59904312ade1018d7a95532acc55485c5156d32a62b48ae495c732a46c18ae30abe2b9a6c1c5790ada2dfa654c57f0aca15c45704c7d8a623b4a63cc2a5052e08225ebc1572685103e1bb9267081d20361f0880d27d52dae90f87610eca1f443ae8bd68ba30f6c7b992de834f3ccc0d38f3b16d6174478e8f6b2489069e0d383d71e89069e7948f33034e3d04215908b1d72174478e8c791bfa49447338f71093a052c2778c7ba47e4a44a324c798ba23c740d38f4118f231f41cb83f122312dce215908a96d7069c7a081311d7204bc9468e6680931f6c3b08765201e1d7482d80488ba32dac79d8b730ba23ae263bd1c5098d17462e88f33034e3d049468e67025e46b46c18ca11e51318e2c983ef24112dce7a283d5235a2dac79d8d831e66281c7944b6b9e8a31e463e93e3046128d60958a34834f069c7944a359d821d849b146c3a0d211fa0d3c1a71e65084e3d88c18834f13240d3821301f228d478e83a10d86360c0108b6b1e762f7421581430a323494211844b1ecd2dae9a087e30ec61f2496f83812822399a361ca351e3a0e840d38dfd0426063463d8c77008a4cfc034809102521b0c8e88f3a8d8703e45ee941b0a321b0c0e5830105920ca41b34a35834e37f410980f9004a10bc8c98e6702ae48fc3b7876325be3ceca0d82310d6e3d122e8c3d51e89084e6fe80351d72024c78483a107523c746c1917501fa318c79d843b0ba1069e0d38d83075200bc1098eb909f2001c50393ed22f2399c79d87e30fca0364051813d0f921d7486b91d51e39084e0d38d8307520f8c51a8f1d16d60fec1098f4496d703e4012842f2326399c1d487e30fc21d8c3e8806925be4b8c0948f3b087602e4118851908f20a0413e908c946b069c6c1802f07520f8c1cb821307620fea109c4f11e7639cc11841a7834e13e42788eb91e76021c68d41a78076069c92981a70076132475c82131e3a1e0c1d0839717ce3cec2c9852f1ed9084e07e8a34834f03f401d84c91e8e084c75c81a71e3a28d62179175076a42fc28f904d234e11fa0d3c7831e76069c8508e6684273d1c07e8021031a32a412185fd042617ac2a58b73146a1154236846116d62e245ad843f257d40363ea930a9ec73d8c6324ffd8b36307a7f8d3031ef30f3c9b84f7580d23dce64b91669edb51141184f6b87423ca27adc429191d3d6696f812f26e51f0e381833f0f864f4a7a7c6750d224c6c854469583da3fc22ebc6950c021a621a3c5d7206d0d0e1a3828706853d3638b909c9e172c94822900d164d2ff65fe8f0c9e134fb494891fa947f47ec9488a3e99730f4c65c4b258d8a2c922c2c18d0b09340e1bb8d029e0b08fc7fe4ec588564e02603c4ff180d314616a8c509d87028c7824c19863a3062738c5f726fd33be01e8cee8487021c1214e098b3e490a67ec27319f9380e1bb921287630ec493c40db8f06036a036c06d00f5363e34183d09b1b0ec40754d23874603aa64ec3dd17ab0ecc9504399a5be1d8c3f183b3268101b67ad8bd500da0e646914bfb88b213b21cccc9d1e9e0ed48ba8023085e03f485f8399029202dc05c80130c9248c40314399993a3d3c21790bf01fa0ed401183db014602ec3249375050611ec1658069087641343b080270fa20e9c1cc406d97aa3d6c5fd8f6d074e32846c78c9d1e9e28847048069006a0f6c3b08763201e1f443f187d300da0e641fd83fd26823de40a5843b09de179c1b083ef2182480a5fdcbd51eb62fec691cd8f19430ea493e4bfb993a45d47a74bd5993a3d3c5ea8d8f194245d464f8bfa994304a46c68e0314312f565ea8ec5008a32747a78c9f17f628261e98a08993f009407c842f23252f560948c9d1e9e06346c68bd51432435c851849324d9) (ReplayFast.packedGroup 6 0x2a2e2b68579151527ae1e289ea96a3070404b4b47a23a155a5a2c3d523292d06314862f15412a36162934c94d72924535858115192cfe1a88b39967215ec9124b39951e160c5244ac989ea13c47574a3d8aae0a0a1a8c35114d5281651e8329133604a49ee8a0483fb07f45644a05940a01bc0e2836b0e5a2cc44cd80b116712cf607e8208967304a47378acb04312b4e1de93a2940b04a451e8329133602c416680f927ba39bc9e284c093f327e425384a916b127e65ab84ab16e1090e09489f90485280656984ab15b926ce1de83c109d126a65008a051366132c4d44a05899a133c5024a3d80de28f2598c06f059a0c9c51d4af5835e2bbe194818495db0c9c0fb93a095d306bc0c04ae7845207541ca821c95cb0f0c10c4ae3877e0f2c25f4ae18e6241a2567c7871ac92b2e1e19458957313449bd4a8990764982500ca11140213444d54a87986e2a1c38086e915112a1e5508707150d290e1e8837b14852a061bb85389037206c56593170ad6160c5734a4f949e29c45258565149929c62bf931c949f293c54d8569152929962d98c25255d0606194818094c7298c2b58a648f3f0e2c85183bd07821e7a521c40b0d16188250ec377142b16a429c49e18cae0cac9d04845864e19640fc93a090372b2c98b8b890ade2bba0c0c11f030107f640d81fd168e15c45a245738a5e2ae45404351948615e45384283959e48ea037c2cd0506183c3058c8326ea49bc4cd827100de4e841a8832b0ae621147a08554908b29fc12c89e1108a2e045c18b850dce08c2422c845142927861188a1d0ac6278250eca1d0af22bac3738aec959f2b3c2b0857b0aee2ba2567cacf0ad615bc5724acf95c2160c5c04573859a0a0c307937524de0954129820f0aae016c2b98ac995922b3c5bf857d17012b3e2b58567170d2b265a08b3d0aca2cfa2b9c81b13de07f62b98577171101be16680a9015e4dd4937899b03fa014c0fa8a7f049e44bc166926f26ea266c0fe81d500dd28e654a8563149d21162b689bc823f211408f41f583ea28e20fec01d079a07f4123821c83fb007400b8ac903fa093c53f4ac983f20f3400e821c957315e42b888d89503236c4c0857512e5266e166832524de0a0c9ba8c830c1618349d092cb03aa28f4114899b079a085a4cdc22903aa02ac05480af01620b34138806f00a645ac0fd8a7f04b2085c1e183cf207a46549cd86e50e3e1cd41db899a94ff2b8c7fb8b8719522e0251ec2cd147703e41b24a3983f601ba4fcc4ab095227e24cdc99b147215bc2b68a7115ea2d4c5988b3916a212a419085cb0c5e4cb251cc9ef0b0628724cdc9c1137e15ac55c8ac514862b3c5688ac30642172c2538625265920362b1857b16891d1e3a3880d0ad2160459e480d8e8e2b1c2b38ae08e8f15742ba85731591187e64a81311859174661d8d1317ee33e47aa8cba8a1f143c2e88a7f09a22a222e8c4cf099a2a02287ca3b1472132c51e439984862674252899a8487268c4ff84a7141d01be057910480a707bc79d403f83da01d4818403d80a63c0462780531e0200fc1b0803d1ae601bc75480f9004a10bc8c9807b07323962029c03d0e8d00fe01e8f7b00f600f46b9806f1d524a3472c8cb91e0e04bc845403d8ba201bc754803d247237b4121807b0a1e040c887803f076a3c0c0298f470b2601b22e8c06f1d52101e01e92391bda090c03d83b51e06144c08185e7051610ec875428b874e20943ea9356848701ec780806f1d5200f491c8ded1e060e84946828b1cb23c1c028c12f0ba100f60378ea9007a01441218dec80a300f40378ea90a1e014478080db82060ed40324051807a0d840378ea90a1e040c032839f00a201ea01ec36100f6036c1cf84071e0200f46f6805180a23c0a01ecf03080e3c0406d839f00f60d8401e806f1d52143c8fc87cb0fca346c78384f121962ff2203c3b501b7143c01e806f23fa3aa2029cf0d1e06143c2ac83a727e500f601d8ded1e060d8401e8f0100f6036c028cf6d23f100f6029803d0016014422584070c22187c9c893db07150146217805300a200fc8ff847a81b70e84781406f9e06203478080db1772143c0378ded00764252037c80d1e023c0c06d806f1e0e49448064bb9901a3c0478180db00f60e7c0378f07031a31340368f7d1bda40b49328360901b01bc78383d322ea1e5403790a31e0d01be03d806f19363c02037c13100de422c6b9406f80de37b42878bb880df01bc1cf943680df0f840378bd51ae501be7aa8f01004a143c07e805f004e3c0c7aa8f0107c20e9c9f5880d1e121f8472c8361201e1f4424c806f098e4f9c10f85451e1a318c2cf8d149eab0eb48f393ea8a1f143c7814c9ba53e1d8c3f18c9b075a4a2a287d0d51e0241142878f071eaa37b40438ea90f0601ea7aac07b07ce435478083a11eaa1d843b287630fa21f2c3f184c7070615745304f55a1aa3c042878f07074201ac0498783208a4b7c0348e59025245248d78f6d1ea9437e01a93e6a1ab43541ea806ca1ab46b4822c07b1ae64114845cca11e05411604b850f1e0e04a40978e59014603e486b8f7aa06b00bc8c44bd7a39e1882504c20317ad143e2878a091ef71d1c780450f8a1e01ea627ca091e0d2dae3ca84848e8f036c781450f9e0628247808747010e37b414583611ef601b2145cf01251a143c145806c9413))) (q (q (ReplayFast.packedGroup 6 0x1bc18084650dca1a46162846f0cc618a4312858316650c66390873500de0d3437289a105fe0bcc18082cd04e2276c18c8a9b153a2a7c3128213104e1a4452a85e30b962a4c80089b914991a4603782ff06b61cd44d08319153621145388a4d03da2a3a18cc9d704e20b34037830105e60bfc4d084650dca0d3439a872113b61a445508aa50632209c4f98a51200211bc4f043198cee0c743d8884306321b2c52c85bf108a2a5a348c6750d222d043128a7a93af09c4166806f05e60bfc4d0834d0e6a276c41e883710561ec44eb81ff13e619d42bf831913b2295a4f9c06f0dca11944d082ff06022a845468a7c93af20dc4218271059a01bc18082f305fe2684372834d0e6a1c844ed89d714a22a94800831d0cee1b2c2df8a9693af20dc3d88271059a01bc17982ff13420d3439a872113b6275c41b884304e20b3403782f305fe2684372834d0e6a1c844ed900108de278454a8aa3063a16fc96249e18afa29b24edca6714d215fc520900108de298a4ecc845149d275e60c8a5286330c6416f49c380de0c0418e867705c244ac95e86cb0212132457a8aa9156621142df8ab093730b1433149ab8cee1ec442182e122564af44d58aae935f01bc1a6835b05e602bc054851703ee319c9d049ab8212132457a49a99a163b6a4d0c9a100de054405880a908be02bc23982f315ca0c043248c510caa0bcc1388a65071644742a049a386561b7a4d0c27100de0c040a886490caa314405880a908be266c05782cd064e2bb496b499b86ee0dec1df8a650a81266653b84a5152d0e66195871b06d90b4e53c8a85094a2a7210ac593187d0546058815083df0ca4195834d135d069666192b083430154129820c82a305441cc821500de0bfc17982cd034202bc0548b3f00aa094c0f741a18382268c0e0899b034201bc17f82f30152267c9ee82d315d20f3c03a821882a308544cd81a100de0bfc1798339059a03644d084ef038a054405780a9071e0694098899f27ba0ca40fb91ca834b26640348767034a3b4a4cfc131256105464d081c500de0bfc0a8899f1347266c0d0806f05fe0bcc77889a902560ca49ee8e9a82a301bc17982150732266c0d089a313e627f41bf8150934708544d0899b0342268c2bb857113e21cd47f149a3842a15dc037830113ea1b9c4d4832b13ed268603782ff0602090c4d041519f2e0e3c1c4800f02a126864d08215133606847cb80af071d26861cc82151336068403782ff06024d444cc89a313420ca44d4c99b034201bc1798d1727422036057880c93430bfc17993dd05fe0bcc74d812b13423bc437e835906ba3d121ccc06f06020bfc23883990486117c32a806f015202bc4cd82f303ee27849d083290692139c4d48f348733195403782f3015e02a41cc834913550856239806f05fe0c0423789b904860854057806f01520d244cd81a105e607dc68b93a093730854057806f01520bcc1a4825304b226ac32c8a7e935707dc9d0480d815207da10ac0f9015e01bc180846f1336068417f82f3059a203402280a91e6e08540ee81ef13552036406846f072e26e46bd8095048526e6237805704863cda406c46f101a35d478a80570485203685f8d7e872b0e5c78c421593f220320fbc39503aa07dc10a41ef841207bc1ca49ab937226ac25484a5148926e656b8add094e29424dac2d305d6482a1cac1d5072a086a4d5ca01148d268e4ff8a1706fe27d24cdc0fd00de07ac0e281a1059a09c423784710a2e266c4d185ff2611268e037830105fe07ac0e2846515a60b3423782f308e2142c13880a908b2145c4cd834905022b2c4d182ad05064c240fa92b3077e0f2c52149a3a7421964141499b932a0d2412a900103f9265663c836c83d701bc17f8301016213020d0c0fd03d62784037830104ce0bfc1798995038a07040d7834b06ba048c0d093a10caa196c4d48c1d1a52268c4d0499580de0c042d782ff01623ca44cd89950486096404b499583d6278403783010b5e0bcc16689ab132a28124d5c5af0e6a099c4e889b4933726ac03780b11e5207ac4f0830104ce27442d78735133626d619489ae933701bc180846f08e207ac2d793a11336185c51e49ab80de0bcc180826705a602c479481eb13c2274417f89ab2742196c61c8c1b21e204ac57a850f1a2526c64d5836c935f2fec28f49ab864e38320f5c06f060207ac2d782f3132b093c6c141eb83d60e660e090d083d707ac037830114ea27442d782ff05e60b3457080fd016250fc05780a907322ba40218a6a873316bc1528a0504862adc4ca89c3137227044dd89b5134a18a437e831b021a3d3a121c2430731268e4d589af021a267437e89a2935f276c37e89d6935726ac37e89b0934326844ec810d135d29ae15282ad14d52a0e777812b1d3129d61df83cd0b6929ae96b808094770f541c841a193a226cc0d084e883d701bc0f681eb05e60852502c1c50e6a0db24cdc255041920365488a75094a2a0a3a3c3bf00a50d4633784cf0646468a170c31b05c108462678323277902ae2e285c1153101be166806f01560a9451d40ab80de266c1668b31140a02ac1a88ae108e603f49378211168e29ac3a3880d14990d460378351151f0b3410548a39146007a545c89b003d0d460558a0500de46a459c835126ba292602b8b509473292451c8a8e94932a2c524855f1495) (ReplayFast.packedGroup 6 0x37821fcc3771bbe0e0c3e587e51bc2378c1fc8a4d0d43179c98a43f99bc20f6c1bd837917c62f8452086411bd6188435085ef1bca13f41fc4a4d879a0efc2d94a47947a16ca522c3770a62377a521c2f90435290634d86a7222d28f635186b3222d08de0ea82372439287e1d99152942f032c225415b863642a40ad87918f221eda507c3290311283618991128d7f022c35f8163002601f2304c1370519148e31686710a461822502c3b5040f144c10347e78fce4d02500c3ef0f8e3de44ed49ff8ec643e24fec13d09263dc4761818893f308ac90e49f5874e3daa176d227205d049e176822b024d27ce38d86dc93c319d417049db87421f1c3e593030fca13bca3249d9842e08640eb82e92319275e1cb809493870b9c10d81d7136926fe1e7924922f914362868f1c83e707cc1224679a3564c421fece450cf235241fe8e49076a121472943fd9c96270c33c8d490112372c72691f50f8e1f4426385450f961f9480789bf244639541f08f6d20260ff47298e51043e179c2c98ce0938739341d38e4a8cf3392c72692b51942395433c8e531c8e27062c985f3254926fe01a802f1b9602246a4499f805e4fd402546799c9e267c33c8e491cde0f542cc89c11c8a26fc6e5898d235a424a4e0c5e70bde16cc3568e56937f19e47248e6f180a300c094842f137e1664a2149bf933e393a33cce4f075a39148fa87cb0fca4d0472881a51cde2efc72a85f3137a395c1ad86ad0cf126f627e935e9373309465e4351894a065c3758350936303848399376935f12a43d949ab864a1cb417b836883230b040c892ac93430b0431481952506418c13d49998e1626624cdc2d521192666160819d20f24d324cac33319e9212e20184168c031804303841481cb031407240a785fe029a180c4d106462ae49de87df1095035638a830106cd033e06a80ce93270c0439383669233030c0cb937c81c703140714845818a100c221906501c5203617e926a8f6718bc13d87a30ea21f7442084150c0e1a4a3cfcf33210216ca3a3c3b3256d1a461ef85ed18e519de1b18c6e8c3714fc2d6450182aa264a270c12b029a264a26ac56510d910ce59290291659103e30e8cfc84ef09c413b8bcc85a721cc121c6f310dd08261398c5c83ef27044df855f137907be2b5897283d70f7427b83ff213213520a8c4e1066e034c36f861b089502be18f80c30f4d02ae29b840e815313f42808ecc80df01bc0a889a103de082405780b1015202ac0fb865b149211d2055c209038202c40f581ef00de0bfc180833901b20d6c12c824d04861a4432c8657189234842ee8131086634cc16989990b7e02ac52d42438412093412c806f0692070405480af03d607bc4d0815105fe0bcc18081f70cb2195c2ee8a87048630e40958c1b0cee047a121c1311b06310a104c1eb03de268403782ff060203e4058820906b6090c3488657187234846798503141a283c3738a108d2301bc05780a903ee0542104c06f05fe02bc05480b103d607bc0a883010486319c0fbc64905e607dc9d08327041107ae0f781ea8a833acc5648eb0859b0ddc1bd853e8413168410c41f58d16445a0f7c0fd03de05440fa80a9015e11bc23282090e8e0e2c1b74209859a07d40378151038a08244ca8349048e02bc179846f03de119432493a10c2e1a420f7c06f06020bfc0e28465059a08240fa85410bc630945e582f303de0db41238d828cef30e468e858519b1150612a91b306d907d6166806f038a08240fa83190a820bcc6c14541815e01bc16681c508ca08240fa831902a21924179846f223a1a420fac46f015e08240e284651342054432482cd0f6607d41b68329065619dc292880d0a8211643cf480d859a08240e2806f13421ecc0fa89b08f67196440d41f580de02a4138830102a21924232834908b24e844cd81f50ced1c861bb83bf0b661502348c2190a820f0c1c546779342206a2f1cacb25490d36193824d06d90c66193824f06d9082610489af06320d3425586770e4201bc372846513420bcc09785e3157a15fc58745e38d2218945b385e322562d743d98845108e42f457d46919e9e0c745b3857f15b1082639a806f06b611940a8864906020b3413880af015203f41048459055a266c02945e3863a16fc895919725890d3633b872100de0d34372846505e60c041668271101a2c445b4869115ae40045af85bf0bc51a46037830108ca1b9418c880d05e62c443908b691356209c4d0869116c9203633b806f13420bcc180880d162a24642bf8abe923301bc18082f3101a24641ad82cd015e02a40298b3c901b19dc390806f069a268418089b9172e20349d086590aca2e3a406c06f05e620324dcc67706321c8439a806f069a0d6c37289b9104e178c4d0806f060217142df89c3151a2c044228b8c938701bc18082cd13862bf457581ed0412015450f49c384e221148008aba93731ec442189c28cef0c644d787210e6a1b9423289a100de0bcc18089d71372209c3d888430cee12ac5ca89c3162519de5b18b0d0cee44ac95e82e10212132457a8aac93af2e442558b6093730c644d787210e6a01bc1a686e508ca0bcc18082cd04e226e44eb884513b212ac5ad846f0ad62cba4ecc735171611bc2b58b4c93af27642558af115fe2e54589900113ae2e2a4eccad515f22d8c586900116b6275e2e585e29373)) (q (ReplayFast.packedGroup 6 0x20f600e821a884703e4215814308451fbe1ee94028f7f17bc0d347b3932a41842ed47a787de176a35fcd9f19423e2234cc65508e907ee0fd855685af08b435f426785ae099a34bc67b0c721c3c35d42918996210c3fa93bd05224ca2333c4bb238518de19481ab06c918d616882552159183e373866f25911816193824d0c03070488a45238d021b0220bc63b0a71105647886ff11dd0bfe31291130cc60a4483a421581860c543d340dd8806038c3f78416815f189437e866280eb02bc03a899a812b0c9c123836c80eb10543938731169e148c03a89f700da01ec01e85eb049a085476340758a461ccc59d872716aa1b9420a80dd14660d6c3008b0505fe0bcc5398b0b095219d42eb883d106e20fc3be87b1102627848258aab15ee141426489f700ea02540c18287021242a204ac5050992283c04a80c1212d180606e86011465148e3998b3b01ba28cc0cd8a730a460bfc582860185721812291c73316760374519819715560ca44fb8731169e1c9c20a82d506ca094c1268ad100da16bc10a87750ad22d2220ac0af1336037451989f703622aac061818d0e4e0d745aa81f926ea2c120fcc2b90c62419a06ec0dd160a03b403740dd81ba02bc4cd40dd8e4e2d5431886e508e22cec22f846b166e2cd420184a5082a1f7441f869881931c9c4cd40af8c7a2cd431c8665019203740578b1881bb18fc58280c914660ae431e8b350cca09a431d8b430c722d5431b92c30f3a1e8c3a887f50fba148c22b8b3b094a1c143d940c98c7a2cd40648aab0c722d542388b3b094a117c59b8623154a0372064c6650cce18fc582863d166a188c06481f916320ca40d7836d04f60adc54c41f98c7a2cd4064863f160a18ec5a182b50c690326064845f166e18e45aa847116761294333863b168618fc58286130caa1e743d187510f621f7442093bf14e6183c3008af703f2099c5a4856315a1183e332863f160a18e45aa8329065e2c645858aa10f7d1806332863916aa180458c8aa10bad18069cd82f5153502be5518af70c7e2c14134863b16862d543178a33057209ec3ce87a30ea21fd43a787dd108202bc29184571676129430086968a4728cc317840d12822cdc23b86530806031440f844326ce13bc29183e30906483c26b40af8c7e2c1415c82690c1e29ec48c8b491676115c59b8653015e078c2ab4637a0d22c1455281950c6e2cd4231845116762cdc26692d88c6f41a458282b90c6e419a552c0c3018e28cc22f8b3695470b544cd860f0c762a8c568824725b52a8e5a185750ac62d3c2ad8b4895430b6c238905716761c145aa480d82320cbc4064a9d8a3a41a254dd04b16151ee60dc91148c0b0d6c37287330e4e2cec5aa860515ee076c9d88ad08c0b18c43028a7305ea2c2c82586750f7231aa302c4a9263d0cfe189833e8323031c266870b03220b043e0882b0ff2181254ccad104a627da54bd1a70b5d2a5631d8c508c570b1c37880c5279a1de43c087f51062181622086050cc5061e31586f1030e09ea549d3c302661e2c3db4a9194f61de433f4a8f8c7a266a546c65305261f7c222415b821a056a41ac83501092a1e15c93ca93a304344e84a7f8036004405a4a7b8ca229ea53ec60d133529ee0f480ae94f3070480d4a7790564dda4e8c0c302b526fe12c871f0bfd07e632c81f9056126562ed81f90bc11f9e1ea838a8d1314ac2ab837b003d178e0648af4884b196c89b43b989e2120c1ee823507e60ee426b814b010a009c1cd87d526810ee640487e681d303a46a9426783da26520f5c6b704cd03a609480e9212607ac6a64267a54a26fc2f141eb83d6353c6ac83ad1a961adc1eb8a5b077233046ad41eb97522e9c9f18d5881ef124426240e9825207ac6aa8d4d1ab203a407b842504ce1a2429f8281061e352a344c529200a352a212c26717522e9c01286890d4639b421289d08d13099c012842f0d12274605290908d1314dc1ea8ba9174e39b491586890b660fcc9ca82e906151a265d48537174e48ac73692090d120c2c1ac8d4a84cf2ea45d380f713a2099c53b8d4f2412426c5a24a779a9639c40688d5d1ab613f41d68f0f1aa103de5d48ba7046e352c5d580f705c643fa07bd0051756006400782e3268d03a66ac81eb1aaa35340948d3507c229dc53d8d5d09fa0ffc3f087d11a9603a46a7853103d6355469a83e1025235346ac8a7714f6357427e83ff0fc21f446a58a7901d32ea45d383d527c214d40748a5b1ab6437c6a840e9804a16648e783770d46188421280a5216202f407480f723220864115946294f735346ac8a771a6a0f846a585991ce24d4c29783d514f34fbc6a74a779ab2353453b85ef1ab929de35685eb1a96356c1ae85f528424e7413e915b14e3075410741eb9ab20f5c07c851917ba506c2158b731d4a1aac6ab84811aba41a42f78479087607ac0a58ec494db2dd45bb86ff163529ae213941294d3146c9d946b586ba31ba20dcc450d6a106c3524a679ed2099a532c6ad1909298e2d287e294b717cc642418985360a5c0c44a59894e315a52bc6fd094a1efa52ac2d705b211f22d3c5a70b560f42211cd7122a20f5c21192150989294e35b85e294a31ab49994a4fa4ce318a522c37706dd0fe61fc8de68d430c94193821c87f30ddc6ef8de1074629146f183cd077e0fe42d883771bbe0e0c3e587e50d42) (q (ReplayFast.packedGroup 6 0x420c0ed88d6952b08e44be8d03079a0efc5878927152a16d2587d06906be004400d870512ca2c36238846301752b664bd857112dd2a8e5518ad913012c2e2ae856311b108e611c8d02960b09cc6584b018cae19ec88b4aff92562be62af89248f4b3f4c3d289ea8473060457c820d04722bfc0f7805910d22b862af886e83df2b840f7893695c315845704aff95f208e41e683bf231616d257ec9310ac2252257cc23915f223542af88db20d22bee0ef88c895f3158c2b6897320d22b260ed88fc847308e45768aa904722bb42d4837b06ee004400d853f0c32188c324864715922bac57bc3b715eb015c05d4ac98a8a0d7c1bb88dd11b62af446786e70dfa15ac33088df11a62b2419586df09b60edc02b88d1008a037443b4aeb8ada15bc49e441586ee01641db4239830210541bb837b0a7e191c32483cd003a004400d82170472407405d4ab7927a24fc3738942882b06042fe42ef882a23820c0c2ef156e06045754abd957a2372554caa910a92bae1bb8f490a963d42177cd0305de16a41bd8ab70aa60074575921c95e30edc237805c95db0dec1bb8ae895d70d7c1bd8377049e2aec574c63b0a7d0bbe681837b156e154c0c0835f079a0074574896f14ea517c10b821b05de092c127897f11ae249c37c86f30af625944bd846d12712ba61e683bf0b6a340c1af83cd003a085c128824b049e4b0457488d5124a25dc2b6856f0df225cc49b846d12c52ba61bb8011002e15842af8563119a236c1db8ae588e60172570c55f12792b764c0897915b315b446c4ad791da23bc37d88f08b2b0efc1bd837706f214fc2ca4ad5852a184c8464ad3927a2b2e2bf88cc956f060420783c5079a17cc9898acb15a62adc3d94ad3877e47a2565c5f314992ade1e683bf06f60f148a7867b20ed06061af83cd06ee0f1455b8181199217cc989418186ee32bc32b8655055e19641e583c50036152c4bd897f0dce1bcc363897d124e32ec1ac82f7060643cc3c38180956f0f3400e8ab728ae2b2a55dcabb12f92b2e1e68ab706ee0074008801715960e7c991806115a3094410b4acb879a0efc55b840f147a16d41bb837b0a7e18ec2f9855315920edc20783cd003a004400b82171d9208a4128810700b92b264668abf927a15b449c4abd91961bfc46d4abb92f61bfc4934ab9923a24f437f893e956f103c52346798cf226144c086f3125102a60548f8b0a063b3a559c3cd07960b545fc8368886f10dc4c189810dfe24a2557caaf12d225ac37d8966956322a445286fb114d2abe55789830e0e261a557c7010dfa26024a0c935127e1c0449d46798cf21bdc38489888d7f1afc37b870313151afe4c286ed130519e649786ef125510de21b892d0df624aa21bc7090e06261a1d8c70912d10d7e118837706be0ec421b86bf1f250d7e0d383b10cf20d7c4a08dc686bf340c55785e707620d7c33c837b156217cc2a989390a963f645308dc895633f5c6e38a6187b62fcc5304aaf86ee0ec41db49fb82aa404233ccfc3034e33b467589fb147a08c21d8c1a70cf23f0c33c83771f120ec477183c5077e33ac1bd83cd19da27ec8a78fb90112389c7aa8fb093f70ddc7c483cd077e16d452d852f1f8a2e6c7d8467984620ec400d89fb0cf24aac77a467995620ec44fd867906ee3b5c62483db00e20f341df8aaf07fa04bc0289167243e2acc6f549fb80364aac55889fb0f060e841ed83b100e20f341df8d21155e3a7c095925122ce487c71c8ab38bce14bc2d8830c93f72ac41ed83b100e20ddc00d8ccd086e2abc74092ab1f36121c27f83cd077e0ddc03488030ec61a343f189fb0bce16cc7d24ab1834e0ec477680891c62494474b8d0d1a1e08c4557c011003603f409d82eb0c96445a556c01d0022005c00d929a95573fbc4354aa98ada21ba48cc3cb078a32420cbc1971172067c458443786ee33341d88ed719960efc098812b15523e6c7409117123210dc7a94aa986ee0ec476b83cd077e0f14094812b22423a02552d00f0fa250c2551c5650ad2236a550c55d124d2a6e7f785de953316049d44a7b9fde232a519c86b0b7e21ca17ec2fd043521064b888d50afe25ca41ec5631271065e0cb819512451af61e6883c8cf30ec41bb8ee307423b5a1d8c8410d7a28cc0d3808d0762486c6d543b194f60ddc35e81a7011a28cc035884106be0edc07583cd078a00d44fa8679076237242f9937112761f1c2ba8382876300d41f083b11046179c681467986ee1af40d3808d146621041af83b7079a0dec1e288cd1fde095c12489391276177c2ae86791b9129ee35e81a7011a28cc420921b1b6929ce1d083e71ee928ce0d388410d7a02340458d471c4e250601791cc9083069c1bb8f930d7a02340458d9f1c360ddc7c483a9079a0f1495a8203131a3e9c2f3899e8d7b0ddc35e8f93146630ac1bb86bd1f12069c0448e1b006a3e4c4fa8fa714e63e9235eca7b1466069c00880171532250435e808903fe2a6c64c85e710812a6e72193cf1c4d2a6653d8a33034e005c8738a7301d5291e1e683bf148d29ee0d38fd71f6225040448e31006a488c7ec8a738be6340a519c37714660d7c7c483a91b3d28ce008801723c127de1bb9323185525061bb835f185524661bd837706f2332c66686a49083340c07540ab87aa02aa41fc0c5058e41ec331453b878614ea304c14b0c11) (ReplayFast.packedGroup 6 0x22ec1bf88b48f230dec4f542df86be1bfc19c8b5884971a1c84e8586848b09142e785d5157607a4177424583c60d7c21b837b0aaa2aec0f481e705de2af419a93c104961324122806b02ba1e4416f4ad1866e4fc2521c47100c526861bf8962913b25c41bf894c896b2cb4497892d0dd6248a0c0c18120d2060425a81291083004400d80bd08d602d2352c6390d2f2b5458042398472260c386896a84731c0c382896683031af425a8129108206041af8011003608e42e986a50d2e1eaa352c35f108208e42e984b502520604008801b125624bc373892d0d2f1a0435289a08ba71a5c8a6423990820d7c1bd8379209e227452182391256174c4964a43896a04a40c0801100361a9432180bc913b1a1c25a81290302004400d88911ffe227417d89a1a69602f244ec3cd003a1a1c19886dd22b221040c0835f0bfe10da232c46510f522461e5801b024a2d1c09047ab962a1bfc379898a8d77195c33d840f222d1a96322868105f61aea25bc37b06ee1eaa25ac891096a12dc352814726e91a9625b889d112212d4420818106be0f3400e86a50dfe1bcc52184371342262a521c35f09720c1456846a5896e227444884b503020d7c52186a509722b4632290710d2d290e1e6801d14851a961af8377108210dc1e6801d10de2b4478044b7908206041af8377096e1a9401b843687632d6c1d8896696b71c3438589808d4b0d7c44e84b7096a224425c8b5b0d4a1c2c0ef89028d4b25a435288978af2234a352c37b1fde157c4b246978d2e25b437989688d2f1c2c37c8988896f227444884b503020d7c25b84b90c72225c35286970cd6234c37c88de8d4b1954448837b06f22b54352489796b614bc59744b796b6225c5ad862d113a0d7c38287031122128425a8b5f1202259c22b84b712b6253420184110fe61d44961847111112d6e44e8891096a06041af801100362d6c5b088a912ea1c144b184b716b92d861bb836f12ea1bfc4b94b5b86f60ddc25c8b5b24f6258c385897296b70dec1bc86551152258c37c8b5b12ed2d7623880ba9123224444ec84103020ddc1b78925006e24a42ae857514f5224625a889106be1c0c0c083cd003a2d745b082d9113a362410b489d915225c444e81df12012d860c088a916be23640ee897096bf06041bb803696bb0d7c37f868d10822d661e6801d086e268458a4891879a224425a81810a862d5e00e82fc912322441af89870de6262c420843715030f3400e89a1842e0f3400e909d0d0e086a454c37b06ee105a448c4b503020dec1bb889d082e224244ec3cd003a290c9ba4891912225d444bc1df120922460c083cd003a18e48b886b890eb0dec54044b5908206041af8899096a21d445388910e0a1be445488ab0c7219ec35c489190ea229c45084710036004423180b690eb12d4420889903020d7c00e8011002e006c37f870b0de61c2445488a11156229496790030cf6421c32186451122228c44e8897134221d42378577113512d6420889906be0f2c1bd837706f2005c1e2801b16ae2d64453870b0de61c2445088ab114a12d432b92c1200619ec207889d010a048444886a5222e191444b8e691bfe26840a6887510a2070c75d4b59908222645ab818106be0dec1bc865516b2228437c88ab16b7103c352869696b3210444c8b570022006c25a8471016d2d5e1af83cb077e130c45484c50dfe118c4534b5593022614373898296a71bc44c04b5186be004400d80b5017a07142358aae969b0f3400e88fe864f0f341e2832728792d2600e915a827b04ec09e8369274e0c946194587879a161a5a3c4dd20b92d06008801b016a119405e484190822d045a1c3cd003a093e127821696230dec5884b41830217fc4204b3b955221aa420c35f03020ddc59d884110d92cfe31d899a90830f3400e9365167d15ee46e893f0af625d22b9c57310812cfe0c083771e312b761bd829905a2155c56e4b3d86be0f3400e821704360d342ea82f705aa2ce259dc5ef1f1d2ce659c8b3b12da1b9c4b54b3b8de21bf44c54b39930e26243758968966f0bcc10d49d19172228448889d111052cd612282169667004400d80ba96630dec2ad4b2f83b6077447e4b2d965a262c37c896a965b1c14376896c847308e44c3870b12d52c661e683bf15d30dec1bb8ae90b592c564c486ed130d2c4e1af892d12561b9c37e892f2692248a54ac36711ff0bdc10d466191b20b4449445d38dfa248a11cc6ff0e0a25a20c0c2391a0623fc2e985a9030219824f5c9391fde2332330c37b12f625cc7f781dd11b5060668185d3081e08e40c086610af227ac32b8a3d15292c462e78552952b0ddc78049eb881e0d7c54a86f314f62c4446b8b1313d617f2589c2d11b112c461bd86590aae28f414c9038952b0dec4bf8fef11bd29ee1bd8a7b124d19862d4840f06be0dec4b786590aa6155c2e78a3d05320a944bb83670de6249232fc57b0b0625ca2e9c3cd003a0dec11c8d0311fe2a5432f85530ba6085a32fc35f06ee25ec4be86610cbe160c37e893912ca11bc1db846108aa221c022894b01ba256254ac8ff1a0608e40c0835f152a25ec55d897d11ae1b9c37e82d112fe259485681c710d52a561bd8a950aa52c3e1bd896f1fde235254ac37b1fde173c46d88dd0dce237a47fc3cd077e0dec47f855720d60a6482b85b491ff41a411c88ff152a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x854099815b02d507165768925030211ac48f837f08e624720b5caed0d7e24920adc13302b606fc231816a835f004405b416b803600440e280b682b7093c1e58379078a056c153832b06520d2c4b688c509d2112c66b896082b705ac099815b15da093c1e6801d043606bc125890703be25da0b5c15b02660b541b383cd003a086c17a83cd003a2cdc5a8415b82b60d7c1278b4302a20d3c09982d50022005c00d8b4913e61b840b58ae720a905ae1e583c502d64f620adc35f049e2d0c0a8801d22b63d2a0a8c9850e0225b2099c35f048a04cc16f81510dfa093c0ad8aac85bf09640e38aae826709141af81510dfa093c10a837b06ee10dc497892302662c4c56885cf0be6183455d853915f104ce10a815106be1bf44918133049e0854170892e848b0d7c0a886fd049e085416f892f12460914170c51320b909161af81510dfa085416f8923048a06cc42f4245842a0b7c1af81510dfa248c099c18d026606f442f4133842a22c4484867506be1bf4491889905c204343da87b70f1604cc255891f08ca0c6c135824f042a24bc1af8437018609149a242df86be054437e818d049e00740088017003607e4094815b16722abc94d832b036229e445c8883049624441358675063627844e887b509924d1481292b30baa25940f488e682b70d7c37e81f90df606340da81c7038a21b44298873109e056c125885c82b7030c195835f0df621b4135867506360b840ad87b509924d1481292b30baa21ac0f4885683f307e40df81c710a107e600e8011002e006c45081bb253506be19282c905e60d9a0a8c24f042a0f3400e892b13120cac0a882c9035e2cdc1b341af842a24ac1af890512262aba0a8c2151256240c4898151035e2a1c44541af86be2abc4b482151256093c4c4818d035e06e446088a70952092c48b831b021a2a4a0a8c35f042a24ac127898912262abc1e6801d0f3a1ec40a8888b035e06e446088a713c2245c343909d042d0546127898903f2030c06288c102a225720fcc903031a07e2127c21506be1b1416f8b39116a2d5447486e71256093c4868913838e21ba486c35f0dce241435e83250022006c1b5836d05ea4552127c2df042a0d7c47486e712561b1445a8b5516720f3400e82c9049e0c64478821c920b096443748f185920c941798368849f0b241af86e7079a00740c681b5038a06fc460888b114e030c4788917064a0bcc127836691e319bc170810d02b61edc268878b12ba04cc255844d129d07d61e683cb05520c940fa48e9842a24b41af82df0d8a22d45aa8b3911e223a448248f191e225f416f89870ada2372482c215125a0d7c16f86c5116a2d541688255041523c616f8215125a0d7c36288b516aa2ce41bd855711d321c4152829904b2071c1b648b58dde1ba44c347ab88c609c43d544b5808e0e4c42242df8022006c16f847308ce41a405d42df95da12d416f893e896b2bb420784b50d8a0d7c37586bf12c6118c3d5847108c62cca3d5c655079a0f2c008801b08e218fc88b868b064a4b1c05b46bf8a62060225ac6c5042a06041af84b508c6247c290caed08da24941bf891c842b06041af8339042a1b1437684b50f5611b42318aed127e08e64a8837f12e9085610a8239130e0d7c19c852115721afc2c18abc907b10dc0f381e515762cc417746bf930e0d7c55c837b1fde15ee2b58aba8a43085411c898706be0ce421b898b16222aec2b68abd082a21c211ccaed042a06041af89750a4215ec11c4521842a25d40c0852112d615ee236893f06fe118c4a84521842a262c588897d0ca241a44828269056a0b7c49f85210cd6116c239860d12be22347a680c5033e23c49be831303d24052290c9750ac6237216fc97503020e7c1bf89510c7a19ac2bd421586be1c1416f82150a422cb411c909d0c1a19ac4744521842a0b7c0c0846315da1afc2368b3111fa115c19a85d5213a4d24370860d0cda1a1c26484710cd6148445a83151226233c4a5887f128a20f4486491386fe23544b7888512ae244c41ec2bd03ce03141c9826b151914864668931126e21f4499890b12720af40f3862f018a194c201826b0622148235fcaed06be1c0c0c0889d15a9085616f8181042a1afc2318ac9107a11b457688fc907b0d7c3818181269211b45768afd1276233449b85cf10792bf644e85cf15fa0dfc46a856f12dd2bf657e894a959306048d3846d11fa2b44306866a91fb250c4bb837f12a51afe1af870503020dec59688e702a20c4c4aa86530d7e469c834866b1fde258c47d863d12ca09a415a894703d20dfc49a8473110603149c146bf86be08e44748b2c842b0b7c1af8705042a2cb411c88e711721afc474c8e915da258a474c8d31622158c4b246bf86260d7c382818106f6469c834866b1fde258c47d863d12ca09a415a89470ca207a41bf893508e61afc441421585be06041bd846d15da29d4231821520d23fbc23888e9280a077c47b48e9929223a445d896f11fa2214189865103d209a415a86bfa586030c80b4215842a0b7c576846d0302004400b847120d2018c35f8ca312862334588883c8d7f2b2446a421585be0d7c381837b06f21afc47688bf08c6115c189894d12b6194c58a8971234e18ec46c8471209e0af40f28889122a0654135821520a12c561af870303020dfc56ac46d127527ae1bb9322916b) (ReplayFast.packedGroup 6 0x1b94277871908c211bc63d886f10c6213c0ac92be80b7016c43840d386f2034c225463587960f140b384e88c630b1c3314393858e0afc495405f8c621894481405b80ea1b9400e8011002e006c31a86c50cee017c02d818d0a3a1cec233845b2536218c43284cb094a0a44407850480b7017c02d86770c6a1b1403a83cb077e00740088017078a006c1c9873b25361934233845b097a218c43284e3094a132c777439380be016c4278377076e011403a86e50e5e1154437886504cf189441f405f8c6a0dec7f7840f0d8a0f341bb8011002e0f14435886113ee017c330839304ce179442b85cb02a21bae7c383a71f210e4e43586c506ee0de44298919142e21941c984d11f060eb47d546618caa198233bc07506f63fbc39886eb0ced1d360f78b0f127215dc4bd46eb80ea1cd439882d10c6a19bc372837b1fde103c2b08377003a004400b801b076e016c022886b10de4a6c42782c7015e209c41788430e9e084435f885310ae0ca434a88650996039495e818d033621741b282f510a11afe2e592d48c6b01d431a807506f63fbc35f88730e2e1c74326867700b70ddc02d464d803a004400b801b0c99016e02d83b68d7f21cc03a83770e2e1c7435f83b700b6011400e8011002e006c437885f2536213c16080af105e1d3c06f46bf80ea1c5c1bd8fef0cef21ac43086618ad621ba326c85f2536067c42746358e3e21ca2eac21506f2034c225851119cd085610a80751259093e03a824f131515861bd85611fde21ac2b7886d0af715942ae886f15da21a22b7c3cd003a515a2b0c56110de13764fb8011002e13722b0c87100ea2154290857f10d9148632e837b0bea154c59d44dd95ca018226dc4cd12c112d62e0897e895716fc475446592e215a44b7429385262a8c2bf897884ef09dc97841f5865607d2222c59925cd0a463758290886f051453440d5865603521ccc2cf13250db62fa8676863f0964524431b876a399a0c7c6f7031d08463758210814f06ac053431985aa0e6201fc249007d0bbe3968dfc819318e406442e18656412203ac68d00e908ce119925c817f0f9c05f42df8746325a15bc3b522bd09161ed9166831f179c594415b87be2c0a0a8c3ad27ed04ce07c9164821b2f6466d40cd86f63fba04ac87100eb056c1af8075012a2abc0868259019904361af8075012a2abc59c815b02660f3400e836b021a2cf47a5821a821b0d7c03a8095019b00740088017003621bc37e929a812b025423780cd02b604cc1278011003604340a8836b0d7a23c417a80b482a30964439410d9502033604a807502b604cc127835f002e0914195845502a2193437d895b056e0b7c48088f1258e2454558889104d611bc44482c7018a043445f934909ba16e4066806b21ca08d41298ad711b20794934410d831e04341fe42df82a202541af86fb05be11bc44442df82a202541af824f00ea091422a86fb12b6195c0c0840f02b604cc19582df06d2291c1bd8377018a2a1c3ce87f508c2253440f84c9134614c4306853912e10b7e0a8835f00ea1bec56e815a856f0d7c37d815b049e01d4122832b02662b741b6429386f62a8c2ab897a82a3161c03a815b02a20934437415180ea056c1af824f048a0cac099836d06f63fe44bd82d11545025603a8151012a24f40c083cd077e16cca02409586be054437d893b012a160c46c409582b604cc1af82150df624ec14983cd003a025410b42938b061982122c9890df626120a8c07502b604cc127835f06f6054431a8fef13122adc2b5897e82a301d40a88b11048a236c466856b11ad09165888abf1622160c2b7897a82a301d4127835f13122adc2c188de80eb056c099824f03020b540a8846300ea2bb423688fd215a09640b5407582a2118c0ad82d50caa04cc127818100ea2acc1b4829f0656445c31d846d11f901d60a8846d00e9077e5978afb11a901d60a8846302b6093c0c081df0f5601d447e8953120e469c835845708e2237c4bf8961111e0adc25a41df8266056c0a882d5073219540c0840f148e077c1228463052622a40b542938266056c16a8151002e0f141a6808f010a29f456842458022005c52141df88c606048d3825302d721a4430837f10c505460ad8a8f06be05ac0ef89410266056c16a824f02a219541958369081e291c454818106be227438089a1128d077e239846706be05ac0ef906911f61c0448041df84f22cca0e2c473048905ae0ad82d502b604cc18c858682b7093c10a835f125e056c0ef89230e0224a45768b11124a249c2b0821502b607140b5801100362474122c4670175077e0ad821508c6247c290818082b70854495835f0266093c497816b11ea18c421b82bb0dfa248c0ef824502b62ae2125c15707f9091622a851f12421284230891f04f64d9c3ee87a283bf08541af892b0dfa248c0b588f50c62093c49784c909b6137449088b1018e077c55c824b103e0912125c21512560aec3a687f6848b118448f41df842a24ac13482bb03be2424063864d06be09143fe938f107a15ac53d4245818e06041d1844483bf031c10a892b0c9a0d7c21b824f125e0dec1bc8687209e3d2c84e85cf05de2aec18f81e905261f7c2af881f124a191c48f416ba0d208541af8437049e24bc0b5864916222bfc55d416b8cae09c488b843716222aec57f83770c31056e588857a8267)) (q (ReplayFast.packedGroup 6 0x4400b929b02120bbc1af805f10be21440ce805b07960dec1bc83c50d3e2c04878887304aa03e461d42ef80be217c02d86f9048f1aec439410980be217c02d86a90c720d7c385886e81ab017c02d83cb003a004400b801b01aa04245ce91d310be214494d819d048e216415a82ef0c46190c52c886285df007400d8011002e4a6c02d83cb06f60de41e28b010c4221cc878825506c1091e00e801b0022005c94d805b07960dec1bc83c5016219144318b010c42129c43990f104aa344a06ac0f901a904f649084cb125d025604a88de81ab39bc42840b38022006c8ab405f827a091c02d801d0022005c00d886300be063417780b301620b2406a884f10e60c941cc836710de1cac396886d253609543158865089e15f44304325827a016c05982c901aa21cc177824710c60f2c1bc83c5054e0ca492b8853089615ec43240b381660a5402f42ef969a016a14ac0110036421202fc05b048e218c32180b310a204f41e6801d11fe0dec1bc836b037e0ab4310829500bd0ab614e82a906c904f600880b3048e016c1e683cb06f600741bc8017078a006c09e872b0e2a1cb41b1835b081e218c94d887310a221b43218255037e188432c931321e20ab20dfc3cb00361a0434e81251cdd04f602d840f037e190c580887307f204f20fccc83016904f609e8866835706ac37a86ef12d106ae5a98966829318e4580413d8166016c6418b408167016c0088017060606ac0a4840f01660bbc09e936106d20b4423440b38166219a0a4c0b300b61cb4433413d86060f341e583bf06f60f1415483250652453c61940b383f212d40d5805b060606fc05984bb029204f4393886f109e21641638186827b0c0c1e5835f06d604f437a86f105aa24144c044b5848e02b4431446980ba27da0fcc05b0606091c43987150cf6199c43141bf848e218a0d5c1bf035506e63218b00835706ac0dc818d00b60c0c094824710c607e4427885310da02cc0618859057203843c0883108d21b9437a86670cf621ca234c05b06be4ddc393886e837f06ac0df805b060604a412383cb078a1cac43181f910a6199c33d887309d2133c1b0432786f60de43d585730cb20b84320905285eb1bbc383896c85c30dec2ed8552848f091c02d837b003a00441bc801700360bd41af83270cae19ec1708469253612d4436840f0e0e188426ec63910dd12d602d867b0cae07fc1bd8379081e173c310886b0c722aa2234c05b064e0bd4170824703fe1034234886d08ba173c59d446980b60c9c33d8657048e07fc1bd83790bce103c31086410c7215ca193c2f506be016c439846910da1bbc193446980b60dec1bb84690c822852234c40d05ea0fe44338181048e07fc1bb8011002e2bc40b5445d83022bb4236816a87f30d7c02d86f1064f032443742f5848e016c395872710da15fc43742ad9466349a12ac7c30f45091e02d8855048e0b841fc887310d6095443682ad0e4e1502156c05b06be1bbc841886e84ab016c12a872b0bf9091e42a805b079a0dec00e82471fde1cac47f87a4848f21542ed8327048e0b4402d83cd003a1c5454a4247879a0dec1e28255048e2a6a079c0f3096a2612079c5c50b9625e204ac7df099e22b2030c2ad0542290202fc29f06c9016e02d88550f6e016c4fb8011002e0174030846f08e6025402f873b16222cea02fc05b0022005c4fb805d00c21174079847308de21c404a86e50f6e158438f806f00be11a426e83cb078a138c1628663104e20a43d887d90bc60bd447c8291120d178e1e583c509c625544b683011172178c084912b0c1e244408c88a085eb26bc52b87f5121e227c19282f50f711fd63fa93d10522231448d88ab0232178a234c05b0022005c4fb805d00c211a4431481f92e615b44b747f791a6158c4b147df8992132c06988d08fbb3c7c2a58f308abf236c2af88d48f87132426580d310c91ede43687b709bb137443747b780b615fc42a47b5879a0efc2d98a448f572a8c46b89790afe25ea149c2931546235a3d1c4cf10a5176e1e68011002e0f1400d89950d12176a26ec05b09b919de7f786768f3b0dec1bc82711425056643d892b107e248202dc05b06f60564576886d10de159455545c18caa195c39c415980b605640f688690b8221b42ae886a8f1726044ad883f1111198633089810cef19844bc855f12e1198656c855d0aca25ca2e0c37b0aad15ee268836082b3016c1e283cd02b217841fc886d0af621aa2a0c56510dd10de32482cc82b3016c438807502b21c6c436886f086e0f341bd83c5153510de21b83f986f63fca0acc87100ea016c2b083cd003a004400b83c50036217c42b886d02b20fe42a080cd0e32177c435929b0b823cc427c8f3e8a83215c4368313079a0dec1e2886f15360b048f9885d0f8621a469584378aca21aa1fcc561041201d432b837b06f20fe20acc56110ae082443880750cae0dec1bc815907f31b5436886210a22016c43680750ac20f2c1df801d0022005c00d87412536033431e886b097a218c2e084a51e71056642b805b10da01d41e28017010215841e683cb077e0074008801b02b20fe494d80cd0bbe21ac2e08f311e7e13c401e84371e710fe628e807482b30fe42b08eb306ee3aac756805b07960efc00e8011002e006c75783a110c205643a0929b08ce12f42a041599d5a0ddc75583a110c2) (ReplayFast.packedGroup 6 0x42623f8935127a2474385835f0e2224fc312887d0c6220c4836819f0582016c1bd837922f628341a088b311c60c44866890b007e413c32381088323103c48e893506f60ddc4a186f9062e0d7c0f2893d0e760b040c8887d08fe067c32183410f8210944158a410c62189c29c8936832324d44a186f906be016c1e5837b003a00441bc8017078a006c1088931015a114c54584e312660674265819106c222cc34f81ad1875084616083170df20074008801700364d344cc882710622a2c83692b9033222cc40682131215079637c835f0e4624fc0f2884d20da211c3ec866f201224c412192bb033e0842121c2bf042311ac43e41e5a59a084426484cb037f22cc06989328243030449a80cb123a24ec386835f02421cf4a06837b06f20ec2090c0cb018224d448e893b0e1a0d7c1e683bf02421d0457480cb018224d448e893b0e1a0d7c090874106f60ddc20b893b126e06fc2ba88cc837f24ec066855d1271048620780cb123a030449a893b0e1a0d7c387893d05de2c02065c0c100b6032c06a812106561c5453c840f1602190c31c847e8243032c060893512860484395835f0de2032449e41a183ca23320cac05b0d5a0d7474241218196250c060893512761bd41af872715a624ec37a835f0e4e090a06ac0d500b5032e02d80cb01ab09342c340cb832a24fc03a80cb0e3624f4312871f06561b9402d80d50c0221f431888270f6204841b2829905a20684149412180b60f2c00e8011002e006c0d881bb11662a2c09089e11ffe242a0d0c37b06f20a6c14c844b0daa155206ac93f00ea032c38d893d0c4a1c7c06083bf0dca24d41e6835d01aa21f431888290b661f6475a8f2f09fe175a06ac93f00ea032c38d871f01aa24ea0cac93f00ea032c38d871f127603040ca80d581aa2b4a0cac93f00ea1c6c23e40d58342016a065c93f00ea030406588cd032a24e457580d5127106560ca893f00ea06fc4a189351266132c49f866f00ea1b9449e8737058a2cc405788e3104e0c84a154195927e250c33780750dca24d40ca8939037e24f439b82c5166202bc47188270642210c36682110992034c45941bf8e620b820cac93f00ea2bac06ac7310ad224ea065c93f128619bc03a86e5018224d40ff82d1032a24ec20787310f2224f431280d50196209c42186bf0422238c34a88b281974ddc31888f710fa032c03740d5927a189403a86e51266132c06a884910561fe405793770c620a2447b887d265202c449840d58cde01d4372805b0d7e03549bc88e3116616e401f4195927e01d406085e70e6e03340ca416b927a079449d40c1818224ec0b581bf048724f40f2c37b0aca3fbc49c41bf818205ac066893b032b24e4576855d126d05ae060893b119a05ac49e8195127e01d438c82e10ad224e20cac16b127a030449d805b079a0074392835f0d4a250c37b891d038e0b541a689ab043905ae46680c10afe24ea06ac32309a24ef2060c0c1119a035449e82c502d61b9439a87290e3a247449f8943062e1894944416b8182035403a893f00ba042649e88cd0af224da06ac8cd00b6103c1bd801106f2005c32a872f08e2115c03a887d00c624cc49f82c3018a194c31c8b010c42250c3368681121609ac18e80d5123a042412888e303ca1d4c803410980ea24fc32a840f0bfe28f401e40d580b609640e380968183030449e872f231601d449f40c183fe1e4432e805f00ea24fc02e81ee80bf07fc3c8805b06f21b9439a87290e3a144448e893f12860b04312866f062e198c4138843259a1b2c35f85b911c600fc45984d112661164226844b10fa24c40608195257d0176320832480b706fc06a805f00ba218c207805b0c862c0408481bf05a60d7a02fc46308b9017620681bf0302017406a805f08e2090c0b5405f80ba035402f8457048e090c2068109037e06041af886911fa0dfc379893c848f06fc06a805b06f219ec8474243821206fc1af824300b61904123405f80ba10340df80d508ba11ea02ec0d508da11bc02d805d00be1904434405f8212017c0df835f00b60dec1bb83270de628544b94327881e016c580832712ed01761bd83770022005c1db805d1fde2b84435434392562bfc492857914f50c9e02f832500b50bbe1bd86130c8219dc193405f837e0d7c06a805f0022006c177885f10da1c24586886e85df016c1388645160206fc1af805f10be21b437b8872837f0bbc0df80d500b61ca426a42ef81aa016c392886e837f035402d87130e520b8443540d580be217c06a805b003a004400b801b25360bbc1af86ab037d0bbe02d82ef0e1613720dfc35f00b60354357806c81ab016c1bd837901aa0d0c32a8639037e0d7c1d8c40f14820e6634f806c8687007400d8011002e4a6c02f885f00b621bc385835f06862164138864516021cfc2b785208687017c42f886f05821c2c02d9377106241b47fd881510a621744068851033a0d0a1b4c52304350ca618b831112350c961bd8a1c84ab0ec4491892b0e0e24a20dfc2ef10cd035606a805b007a0f345ab40d58022006c06a864b064a017c06a864d03a2269c02d83cb078a2c04433885110e606fc12a90f1187506fe1bd83790d3e06fc310432590ce0354008801b016e0d7c02d864305dd042602f885e81ab035402f801d0022005c00d885f10a24a6c0ce810917a6269a084c01d0036))) (q (q (ReplayFast.packedGroup 6 0x84206ac0b30606016c0dd82d300b2094c16889d706d609541b240d381660c0c02d81bb081e03541b582ad0e4e290415a40b3814e030402d83cd003a0494135821326ca029c060812504d6084c1e6801d0d42029c060812504d6084c0c5819501a602cc1b2418b824a029c06082d30022006c1af81ab08ce11cc05b41258316030402d83c5081e049431c8723052642342fc85ff053209442ce41258316034c05380c100b604941af85d304b23a12092c40f03160dec1bc839905a6182c192829503f21abc1e580a7078a43c415482af0cb6062c06980c105a6016c1bb801b05f6049474282c3030a02240f285d0852b182c053861503161b042158ae283f3079c0ef418b81a60b4c1bd818b081e079c2d4826b03f21aac35685f11482154c30f8a3883f309ac169818b0022029c060805b00360d7c2e9831f03f109ae169801100b60ddc00d83b708ce015c05b418b8316091e20782c48317034c05380c100b60f341e583c5042606ac1af86ab0d5a103c520865b21e24c4c156824d0c3e225445588a1114a227c2e284cb1a4d034e069818b003649520c5c2c305a5034e05380c105a6016c069835f0316070423985d28317029c16980c101a6091c0c581cd003600440fc418b86be016c1e58377078a006c0d885d3081e4234149845b076e0a6c14b868109c6021c092818a848f029c06080d306be016c1e583c50c72174c0d884e900b6029c060835f0c7206ac2e982590c860de423c844b05360a9c1b386b30bfd034e05380c105a6016c1e6801d04d61cac39182c300ae0734123860d0c861aa423c80d30c6a297a123c26b0e56029c169805b05660b0c02b81cd061a103c1e5837b06f20f1400d82cf048e1a7c15490f10316049417d8294859f006c1698011059e113c05b42cf814e09ac3918479014e0f2c06083c509c609ac39581cd05a60acc29182950796006c0928377076e0c3485c915c8567103c3568a41053a4f1414a426b814e0304169805b07960f14159826b0d361ab41678213036213a41778a410cb60bd60f2836085df00445e942cf80222f4c14942b380b60ddc04683b684d70b4c02d8d1100b2015c06082e105a6004400d87ab08ce02da0f3c41500b5029e00d80a705a611bc0088461016d029e0538729059e191425c8305079a00741b48271079a0efc52085b1053a49ba053c2cf0972016c0de830505a611bc06083cb06ee004400b83c500360d7c837851f0a861a04236845509da029c33c85a9076e105402282ef278a0a64159868916da0d0c19482f51116245c4ae897b01c609ac06281e685eb1bcc2bc897685df237c46d86f311950b3e169846f0022006c23080ba85870ddc1db42b584d215ca149c6550c72445a134c37b06ee49ea108c259214903061e6801d01824b0410b40c185a6016c20a8211081e03042b942398d120a4a108c6390e1e1a5a0f3c1e7202906760658211058606740dbc14126e9067602d82c3042208e410a819d015a032c32a866506f60de44e686210cda004400b81b700c60b6406681bd0352023402286e5031a2bb410581ed04d20ad418a8313115d0ad615a82bf20b2230c45d862d27910ad6442888d10f214cc15a93c884d321ec47a88e1124e248c458826905722a42161c239042a067410880cb05862a7484486550c7e0dec1bc82710c420f341e582ef0d160cbc00880170206018c02d8087011a006c05b845105aa195431f837b06f209c431082cf079a0efc1e2937504164484155818a85df08e410a819d0022005c108810300c6032c1618a9d2112195431f837b06f209c4310805b010e02341e6801d209e0cdc36789c904390b561e583c50da2138a11cc21100b6004400d81c1037608e405a821106ba032c16a93a48473084402d81bb0382032c8348a7e8423032c056805b079a0efc0088017042208e4169824f042a0c64129825900c616cc0cc42d3819618e411c82110022005c3358063033908e611c80cb079a0efc16986390c7616d211cc21105de032c23580750caa02b41bd8379081e1884454863904710bbe30682d381960b6c846821184222bb40654211815a032c4e686550422290453a42cd9b121792162c6550c720dec1bc86210d021af2161c84101950846a0280ac8197032c0568017209a328a065c211015a0ddc66780cb015a084402d8ca300aa004400d82a381760a7e32382cc84ab0aa414f8a40848f0dec1bc82a3055e1a7a121c641059906ae0d5898905ea2612109c2550e7e0d7a108c0ad03df0dec32f81ef0e9a2c3c7f7857711b507960d6896d09b623120d6c1ad1172132c45b41ad899e13444aa419d93d602b20ccc199074a0e846d841999b4e0ebc7d6414986f6160c2b5857d11b23fbc4bc40cb8c321e72060c641160102be20780ae815b048420780cb0182064405680af8e2e052410a40ad8182032c0908191123a24d449e870b05820d7c388893f02120664057883120da067405692ad116502b60608935019624740908191127a1c2c1af8711127e04240cc82c1015e0674417881310521f6431285e700b60f2c1df8371003a004400b801b035a02b42618a8b09521a4c28485051db619c433983dd251e01da0cec01d0022005c00d819d015a2a2a0ccc93d127e247416089350e1624c4252934d105e204c0f281991166175423a41e5926a0de428284c91065) (ReplayFast.packedGroup 6 0xddc23f82131302035c4c486050bc223bc2e28f908167052409040a780de0604059893b014e1994323893d0ae224da053c0b3014e118c49e893b02d62b2a053c0a7016624ec207911700de0ddc49a80df0372250c06580e31f1a132c26781be81c701bc08c8180819702cc053893b081e445c06f806f0302290449a80cb09e2038c08cc2d508a224f42bf81a081c701bc1bb8f9c81bf02cc49a80a71276103c88b80cb00de0ddc05680df01c613c42f58f9e81c7029c059840f222e037c1bb80cb126a24fc254889b00de3e3427a8ecd028201ea06fc06f03020b543689042819702cc49d806f06ee10ac7c5806f06ee02b42f58f988167032c0378377016632b4053837b08c607bc32385952075032e03783770166052465680a71efe035c31e911701963e1206bc98107ee25a2059c3a70165032e0378181079a0efc1bd83770d36186a059c37b06ee10c429f837700de32c40538181016629047c740b3877e01bc1e683770b5a3e3a056c06f03021b3c2ed40a780de0ddc65780a7074e32ca053c93b00de0f341bb83c50cb2195c9898939128616fc664406f80b6029c03780ad00b20672056c2c3042102563ea839a80df025405980cb015a01bc236857280df029c03782150166170404a837b0e821cf433280d50aae154c15086cf222d03560ca8b0b12f215d446b40cb814e0e7c0ce40b3814e02cc06584670339032e06580d5003603640d740d5814e0f341e5806f016602bc2078655042a06741bb8665222e1a2c39783c508b6138c1db86e501c6035406f896d12d6255418088b881ab029c037821506f602cc057872f01960f2c1bb819d076e0f1422d84e3079a103c32a8665222e1a2c07180d7024a154c2fa855703c6156c0f2811901aa1b944a988cf123e2514472864f057a0314634834481bf029c037821506f602cc057872f01960f2c1df84bd06ee06741db83c508b6138c1e6840f0caa199488b868b01c6035c09285530bea16e40f281190cda011437280df0d92262c2528f3481bf21243be80de824b22f44be897f12960d444b240d7814e0efc1e680950b6a016c1bb80a7033a0edc08c801b002e02cc22d80cb01b201bc10a872f079602bc1e284e3079a103c32a8665222e1a2c07180d703ca065c04685450cd204942fd41978a8a029c037821501661cbc1e580af078a067422d84e30cd2195420783cd1dba152c77c8125847a1792071c095014e016c1e683bf0352038a08cc0a7079a0f2c03780b3015e103c32a8215033a0ddc33291170d161cbc1e2845b09c60edc1df80cb012a06340cb80e38232060c04485b5072d03560f382108197029c037821501661cbc05786e5033a11cc22d8467111a220c447888110fe18bc25282910cde20dc34740b3812a016c1bb80cb03ce0edc02b80e300de02541a180cb03ce02cc03780a7042a1cec588809501aa067c3fb896481ab01bc1c980cb06ee0edc02280d50376025409241bb814e01bc10a86e505fd035604a80a701a904960c588da8167032c02d8377076e015c0f380950166038e44588850af221da059c0cb014e079c04a80b301ab23740e089868167032c23081e7012a02cc4a4894f0af2233a059c06f0726032c1bb83b7008a029c10a871d08aa025437280b312e626244ae80e30cde1dec3ec938c8167032c0f38455012a02cc468857912ad02ce0658377076e18bc053806f042a0114372883e812b2bb4065837b06ee14fc324864700b6004400d8af680eb253c252898680df0dec1bb806f037602cc0fc80750e62032c1cf806f081a3ae40fc807501661cc4065806f089e03540f3871f047204940f2809501aa0f2c0fc807501661c7c1e28731019601bc02d844f09c609641bd85570aa60aac2f88397141d049606a83cb014e0efc261812503f201d405987310196016c06a83cb0e3e0f14037844f09c6096479a412581aa07e403a80b30e62032c0f3801d0022005c00d81250952229c4518579112508e61e583c509c6016c0d8835d05e902ce03780a70166191c1e6837b0e4102ce10880b308ce01ba0fcc06f014e07e44c384670423029c0ce41f9814e01bc32e80cb03ce237414f81c18af225d20ddc6470a7d066e163819b13610356037846308c2032a060d04f043901be060805b038226fc02d83cd003a4d9403781bb01820cac0088017003642bc1b2829905a208e2037c3cd003a004400d80d501da01bc84f80bc83bf3ed42a58fe08383029c0fc81df0377016c0dd801b0022070405b41f980b60f341df82590b65077e06083190196079c0608319014e077c38f8b1100ea23744c3856d12f9077e0538a4c8183029c02d824f01821ccc39a80cb082a0b843d540c1814e067402d8377018206ae02b83b68183016c008801b0182029c0d5805b049e1cdc12c83cb00220de41e2801b017602dc06a82c90c6e0d9427482a71a3d06ae05380110036034e05d8655079a0f2c138863f222e1a2c17980d2832b119446a40d58022006c87140d38022006ca1d40c1837602da059c37b0cc23fbc2b940a780b60ddc008801b05a6030405380d301660d7c2e98467076e41a457a40b3814e030406980b3048e084a059c0b3079a007417e82d301aa01b204ac125012a062e40f85790ac625ea092c963112e25a206ac1e7081e29042d4829d278a077a069c0b300b60c0c06a80d30e56)) (q (ReplayFast.packedGroup 6 0x443118b1910e9006e0088623003a195400b806f03020ddc5829117003600fc4b888750d36119c4c1862f129900fe008801d002e18cc233894c803700741e683bf007e2ba40378377003500fe1bb806f160a007432a81811482006e2f58f8e802300740378181007e004438787270e46090c494892505c22a82008c01d002e01bc0c080110036015402b871b08ce034a02bc03f125a015c00e8655002e01bc0c083cb077e0dec1bb837908ce11b4332845b097a247c491873d1242100c252904f0ca610447c08cb7196a24243f691170cea1d5405685490aa6249a02bc01d002e01bc0c083cb077e0ddc1e2846d0e621c5c491892d08ce116c25e891f027a138c2528f9480ab00742398016807f005c01f82bd057e079c00e801708e621da01fc03f048e007201fc01d0caa01bc0c083cd079600fc138863f222e015438b868b003a005c2398467003a004400d937505f202da02ac03f04e2007432a863f222e19b419c801700de06041bd837908da116c39e82d5015a413c00b801d08ce11b422d80550ca60dec2a983cb077e12f4037837700ae3e647c38cc51f3e10f421f805b09e23e4202dc9651222153c2a4901880af005c00e846708da116c02a865306f6154c1e583bf097a11cc037837700ae152c2a3854d19563e0c7c0805b1222220c4a38311018a3f7a02dc06f06ee13c47bf405787960efc25e801d00de0ddc4be89651296129458c8f9680ab0dec2a983cb077e12f4037837712be25144aa8959094a3e042a58f98807f005c00e80110036071200ec01700de060437283cd077e0ddc02a805d007e018400e865900ae11bc02d85ad0e721dd422a86cf076e445c3ce804508c2188c0ac8a3100ea02bc44580dd129d02be00e8659077e0f3402a803f00b616b4037818100ba1ce400b87750d9e1e7402b846f0dca0ddc1db804508aa018488b862302b228c43c58347019a198c418906d0afe0cfc4634075802e015c01f805d00de060402d873908aa0ddc00e83bf079a01542d680610cb21dd436791170c4611bc1db80450dca1e2c06688d10afe257202dc01d00aa01bc0c0837b0be2154a02bc01d007e017403781810e822c4439d401d807e017400e801700de0604372805b06ee25ec4be89270c4a0b0403a8965076e198c0228057105e221c3a7819f0cfe039445e85d512b101d600e897b00ba249c160806f03021b9401f897d0c4a005c22a89590cc620a483e884b08c2252a030c06f06ee2c1201fc03f00a9017602a806f03020174395806100ea0334830857280eb01bc0c0805d0e56016c03a82530f5501d6037818100ba1c5400e897f00aa1ab439680750412290203ac06f00b60f2c1bb83c50cb643c41568cbb036206b202ec05d077e0f3402a806f03021c7c02fc7b50b59017600b805b06ee06ac02a801d00de0604372837b149a17c439a855300ba25ec4be888712962594312863120fe039a02ec055003a005c03781810dca0dec1bb83b7008a118422787370be2154c4bd897d110e099c4ac405580aa0174598858680bb007400b81e711ae29140ee896e80ab0ddc00b8055076d01660448f1080ab005c02d805906ee0dbc2b9401d803a151400b818b03ce157a00ec37b06ee007402a853f0c92076c48140558ada007201fc06f03021ab41bb8c7f1902290200ec01700de0604372805b06f60ddc5228d0303ce01741db88dd11b6015c31288770c620b1c414905f0a7e19249e588c8802f00740378181007e015400b87310e5e064200bc017003a00fc49e806f0302017c01f893d002e07fc1bd8fef0e9a10dc47b82bb00aa250c0c3893480ab00fc00e801700b6095c03781810e3e1c5c38e810900aa083201fc01d06f6005c7f781ff007e01bc0c0805b06ee0de499183a700aa01d438f87170e3a1c443a6847f0c8e10dc82783091e9101d600e805b002e095c1bd8fef079a0f1403a82d9015e0b342fd40af815e01bc0c0801d00ea1c8c53a40af95da01d61bb801703fe0dec7f7874d00b64c8c02a8011003610dc151401786ee005c0578075003a01bc0c086e5119a24f45758579127224dc5988b110eea238c4a185b90be20c8413484b7127e23dc9628a77109102be00e806f03021cc4057872f03220ddc00b8075a09a4c8a01fc37700de3c4c0378377003a06042fb8036803b048400e814900ea260200ec0d5003a0484037818100b60f341e583770022005c00d86550cca19a423884570e321c9488b932305c2176c345806301c6037c0f6803f065a1dfa053c13113f501d61bd81490ace16044bd8fef11b50076053806f0302032c06a80b300ea199488b801d0da607d439e401d86f6029c06580d500de060403a8665222e02b42a9812101c60f3400e837901ae030406f40d7814e032c06a806f030201d4334837702424c8c02d8011002e035c08380f300c5035e1bb81212646005c0f6904c80eb0efc090806f0302029c1e580cb01aa02cc7b2814900de0ddc06b896900ea3e2a06ac12100de0ddc65683a71961032e32d8698816704840599117052619040f740b386f201bc0c0837b0d3e2904090805b06ee004400b860d0cf602cc0658669264614e42ed82e101aa018c07180df03da03ce124820a81bf03cc06f88ec81c701bc1bb86ea81bf03cc25588f281ab0ddc991805b00aa0352065c3c50242029c037805b079a) (q (ReplayFast.packedGroup 6 0x14ec062822f1de2179c2fa8eff09fa01b44ef938b034903161da91ad085e0ef485f90330a4a07ec062904c815302a403841af8fce463c323841d0a6a08bc90e8d830a565182066c0892392379c5fa8efc80e3033404c81ab1ada17cc038808f045e4874130825f03aa202a038c0991ada06ac0668baf007e01c402b40cd813203340d541ad876a03f487090d680bb473c02e41ab807e02646af91c91d69004600885a6819f004406740538022014a0d4c01105e106860089246833f004465241978022440a0cac0110cf9064600888208317004486e41818022408a0bec011205d056600883d0803f004400f411d825e0ff2083c2e30476086202ec01114a2164c1f982f1047e3834884921d05d2075c29586210bca125402e40df8022164c01d83f305e208fc8a1811d21ee14ac2ef85e50be20cdc26f805c8153472401fc099007e02a40ca8ed2815302640838d63007e06040448ddf03223b542f98593254a0e9c2c9803507b602a41fd87e1201e4dc491f83c707de052ca1c8ed1230a0ff2054cecf015213c406f410787420604083813d8d6e01da083c03f0302041c044813d0b2617cc1d0853123ea2f7c3e585ef0fca5194277815902ee0d6c73886ad0e8218ec0c54177980e3bd20acc3a107de28048838dea827b0e8401f8181020e02240cb853123ea4a545ef81590f8e3bcc6f49341201e04bc77c923f07fa12640bb41078742026409e85f302fa34dc08391f482fb0e842f98593254a35a44e7823507e615142f086c5077235ac5f6939f02fa0ff4a32819da1664b7a01fceb5013206046af83a7007e1adc75580778b4a1f8c03b94650bce13bc9d5403f9d5606742f385310bde487c0d3803f0d5a26e20cec3db25c20914206812924b600fa0cbca73048a17ac6f4413d81320336066813d1add06060c08eba832302245fa8dde8303060401e8099032206566b6808917790646298929517be3b1c2f7878e831708bc00b4187802209d20c0c1811d75037e76880df1dad060601e81810742022494a853123ea2f7c90f85e7221a3b1c7b68a0106c1060604c8d60829317d4819413d97ea34da083c3a114023db46b540e78b3e02fa06fc5930be202fa06bc21b066607ca063c6592831026608380df005e0f6c1d48071018e035c621809900ce47346508efd0eba3b4c09487e507a6456c03683fb03ae13bc20d40d7818e041c06f80d701ce164c2f992a51bba3034118810b8bde2632073c16d01cd035e063810701be035c0b580e78406162c2f380e6813300bc1d480450f0e023c6f387d30ec601a403680990bce17b45528eff0eb20d6ca19804a813300bc1ba88230b161f843f581d9201e1d2c91f8099021616dc1fe40e782c23b1a063c10701be039c0638ca11dfa286470481a481cf041c06f83db0752011407385930be6061c047818100ce080c4c68759133e4d0c0a485ef0fa204f41f78bcb07f64b8c2ec84cd04c21c5477d4181875206041018ca107aa162c88685ef26a637aa0c3c0e7020e05ae4e7852b22b5039e06f818702d605b407383db0752080c6509343025204bc763814b051a0ff20c3c0df01ce041c06b8ca1025e3b1c5d283fc818f3bc461e8c4107521e1c6f387d3018e1d8c9a080691dee2864a2681a482a7133497140c787b60ea41ba87e30fc2403c3e88aa5202648fc7af92e30b1608842e38223018e08043d4921902a5061620f8e6c8303377c611806682d705b46f441598fc61f843e4900f0fa20e0c76a94311bbd054e3ab8487240905263f087e50fa21d747b98f5e827b00bc80787d1267a42dc7af41218daa1eca08cc3cf2201041e75a80df020e30a403881191d5605b475b81210bce17bc092c419034d048600881191d5630a41d4807104ea3acc81a840109ee069c08dc5f10831046608d8eb7023230340d341198bde2982083c1071d6904262f38a00820f037c1d481070b263ac403382030eb21d742c587d10fca179c2f78f5f2682069c2a28eb30daa1e9a083c0df02da3ada073c16d1de5037e0738edb01be3ab476f80f393823af2073c0df1d5a30c40388edf01ce3b2c07980571bc103ce1d98edf01ce3b2c1ea80df0b26080c756858d0bde3b8c9a98ebc80af00441ea91e914b608d41f989cf05e2293c33e90611cda0aac14c82a50936015a073c0df1d5a0ecc76f85f301c50396943934081c73b7c75e8e0922b63d041fe8019001e321c96f40df9d5a3b8406b91bb1bc103762c6900f20b5035e3c38edf0e8e1f8c3b1806902521f943ae8787186201c494a8a1f1d7a3b2c06c822d1b0640142cc81d705d2006400791cf233602da06ac7630fc61d1a069c53d200903360448acf1add032e136826f0e8503160f890608183004417640b38d564eaa057c15707d604bc80840ad8c8e44e204ac3ad137901d637686f3145101be8b1815a80c30b2c937405f903640dc984405d8022451c6c786de80b70f6c04a882480af061441a4055807e04ac855403fa1760ff200ec3e7006248fc809815322d1006e976916a802f48a410b401180de060400b801d00361c8c2338aed002200fc4ba863312a100fe008862f0c5a252200dc01d00de060400d803f0e1e176a01fc01b0022188c00e865500de0f341df8377007e16b465f80ad222d006e00e865500de06041e683bf06ee006c7d18cc71482017a01fc01d0486) (ReplayFast.packedGroup 6 0x29cc3e387cb173e04a480787e50bde48fc1fd81a7029613bc9804077874e3c6c1518f150ec21d8c80787d10fc648fc9ab89bd2682052c21d81a7250a3c5a02ac22100aa01dc6ba8d811a7207742c983f3047e038c2f3852b0bbd01561ed83a7007a088401f81170b264a8478a8df5047e14c49c58055243d045e79c87831e3501de03b923707b60e9c6fa8def23f214c43e5921f173e1f9409785ef2682373411d81a680ef0e9c6fd8f391e3648e48fc93ff1e7d016e1d380d307b6049402d917507a6109c03b8035022e052435b823d14d63d4c0dd8d5a82931e546c8915b027b003c3f34117a2ea37142cf822f183e36fc784803f027235648c2815709161dbc80887850252045c903407780b6109c1e9917506fa04941d3827301a601dc0a4803f02be062c03487630fc61ef441293ed0bce08e409e418b825204ac0748493098a06a435b8d9082bf078c11e8d3a829314645e08d3b0316364209ed17517b610646e44077a2ea350c6e2823507e601b4782859f22b63d041978c1f0a560ba40a491ee80b704941d383db037201ac02d853101d62e7c09e8077019717bc402405b8372049406981c507ae16640fa81ff007e00742f385ef0b664a94402401d874e00d478483db06ea209486c828b00b61f840f486530a92403c065801d00620a1c0af41ff87ae50749dd8f50838b366c7d1806d1c12507473e81bba4a200fa0dcc125074e034c1ed81b9007e07fc8fc85310f962e7c5f387e50bce17bc1fd84ef038a2ef404481ba83ff07040fa80891c3217cc12241f587ae361411e8d9c837304941d380d307b614640dc8531173e179c2f781bf038b04f40598230837f0e9c5de836f0112022c0df41b983820a8404480d11b39057e112879b0f321fe42208607080a16443bb412584e6057c8ba83d3084e049441287e30ec62ed46bf803d00d21adc0948a67098904968ba82730bce17bc5da81251afd057e1d380d302be00d40e2803f1e12494401e81ed04be06e20f6cf19027e396a0e2c0d302be0e9c01e829f23f204f47b681b99e8607d40f68f3c82bf088401e83d704be1adc78d8def0b3216d41f98c0d030e06a40838237047e451c83085e481a70e9c95b87e30ec601a4069803f02564a7c95a8bf50b724a540af8787038a07fc0dc91c91a8107fe8ba8d3b0e8a03a20e2c1c11bfe384c09f8dd082bf00f40af81ff1cc207146bd41ffa2ea2ed49f28d7e82bf396c6ba90a11e29034e1d392b70fc21f44917843b0bd627d43f1876300d21fa43a48027256a152c5fa85b9252a471c139865d02be0a9c06982b303fe09ac04582b525be47dc07442b5979e362c1168bab200a166480f89d905d2006400781d7078e102c5eb426b974634ec6a092df23da34d20ffc9f5004e2fd495a83a7256e1f8c3b192950a9617ac3f087d1245e10ec3f48749238e19740af82a70b72034c15982730fca1d740ff8db900fe09aa159c08d0206443a069c1c1055a022404583b701a627ba156cdff17d2384c96f82aba3da3742153c2a3054a0f541538a211af603e4217802525be464c6a542a7a35a34e2152cdf9144235fa151cd75020b3c6478a81030209057e28c829f02be109c07c847882bf0704150808901160edc6c289ef02be08dc83042a19bfe507469e429f8a3200f414f9175084e2f046bf429f9ce63c6214ec6d10d36324a14ad0e7002a456a149c3ef1fe1054e80787d102a648fa148c08b1a3506ee0dd8dbf18ea371a13ac145083509be5d280e884db103ca11426b81160dd46df822d04d601a496f806d079203a2135c4f10ec21d8c90c87e30d224e646e385bd0a3a2712134c08b17564014116801504c2020403e83591796058c91e42678716003c8ad424582c237fa0beca6702f907761d083db048a2f7c97081290a5e0774206803d0b1650fc69c8d7b025e0a3c6a5413d874204f212fc3a100ee096635b803c848f35fc5038f36820b314c104806925be00f40948e5b0042028c2cc824681e30414078914a84af46f41f242558282435a121c24325be3992127c14b2341091e32589c28487071401e423d8d6e296a0b3c1cb03a2059c1b18e3c84773d846fb41f983f23e5a11cc187181a370a110c3951bf1085616e8d8281cf069c2f38f3d01ce3d0a109c4ff007d08461db89b684032dcc76290b9223507fe0338d4283f7293c8f541f9806a27d47f091f90a622f7c7b685e714023f6a084d1f91eda00d44fa91f90a622f7c79a81091e7107d61e083bd23f23db44ed8f3c82430fbc09041f3892e05620f8c0891b75065e1f9819683df0fcc1e981ee827f124c09f8444838307046cd41ef891a065a0f6c59f032106ee18681bb072d079e95184bc83cb140c27c8fe883c735148ba8e1883b31ac47ad41c581fa028c09d90d68383385c0448f18837f0edc4f641bb8f0e37120dccfe10f0e38d20d5c00d24e502a61f78195015106962cc935281f7008401d80a3003e07542cc8107027603ce69282b101f64cd2071c23f042d02a61f79313204e056204cc68d27f100fe01f8edf015200fc04c80f3023102a601f8edf007e3b6c0548099023217cc01f83ad01c5026601f8ee1007e026476f40cd8b32473c4e14099807e02646b292950199046601f8eac819b472476540a99d96026401f91c91ac901c608c89d2807f00fc0d58071019a0f6c8ba83b50152))))) (q (q (q (ReplayFast.packedGroup 6 0x3034320852b03ae02a2071c35921a5034e1ea81808197058c87d40bf9b220224705407787ae10ac24e820080b716c452d85370a6a08bc90e852b0151015604680e680a303cc23080ee806f1474894401d81a60e9c1ed8273003a3284033820302521d6c3ac875d0b161d8c3e887e50bce17bc9c28545006e014402a805b07aa164c52d91e90a6e14d403b9353015308bc7a080a91ecd016e069801d006e01541d383db194204a4033875b0ec61d743f282030b16179c2f7805107f613bc3ac87d1270a1514139806d00b602fc96f9341206638241f78ea0817f04a468b859f045e2764119405ba0820f1c8194055874e0f6c650812900ce1d6c3b1875d0fca080c2c585e70bde01441fd84ef0eb21f449c2805507aa016c03b80bf007e281c0d28fe4817f0f541d383db00ce1d743f283fb0406162c2f7875b0ec632841ba80e325be4d0425187a90b1e4d4c7f4928d1d4d01de1ea804516d5016e7fa86b7019501560368feb00aa077c94f92df268200fc751911f1fcd01461ed83fb09de00f40d3805100aa016c1ea8a6480b7011479b824725be4d0401f8e65223e3cf202ac6af1fe901467a1859907aa4b7201bc3a707b60074033875d0fca0fec27787590fa24b8c21d82030b164e142ae85450bde179c3ad8763194204a401791cd008a09cc06983b7006e014402a89cf00b601dc70982ad253e00fa03bc59309de4dc40a98293077a04247d0405b8b263034952823080ab0dbc563915b14aa29c2028cfa31ea23e9c2cc9353254a4ba47cc92df1cfd00de1068f011e36314c78c81a7136e206c2c98a51012e024433483bd21de08fc08390c3106900761ed83a701a6016c02a803700a200d403b803f1e12007495085e70bde038c08783b5004602fc1ea81ae817f3f6c7f1853b017d038e7f08fe507aa16649a98f6e80ef038c02a805100b600dc03b810f022e164c2f983d504e6034c1179201243a3d0452d85370a6a14ac34080a90bba195c82e918d26a6052208bc035074e0f6c2cf822f022e36fc28983ef13a6371c2f784fd13be45bc097849901d1045e05781211ab1043e1398db9179e08bc1ea85f3243a296c8f4852b149e362c2ee944f021d038e028803700aa016c06983db01c636ec6e283d50b3236449a98dc90bde13f486c89df043e04bc9c580e881c7034c028803500d600dc02a805b04e60ed410383f501c61214159801500263f9c69780af04da3a8c0b2812681c70acc00a8023076a3f8468e87e7056e09b42cc822b13b24f5c52f4051806e015402d83a704e6034c1ed8051007e4a8407181171a8236e45e78056822f02241da84851c69038e0f88e3680a300dc02a805b074e09cc069805101c6045c2f983d5045e09a4900921d1e82296c5d18a4f0a561774198810f1a75045e14a8d4281c70e9c069805b00aa00dc0288077876a0234081941f22b5014613980511a8a36ec6e2807f1b824d043f187631b2201a496f826e80a302241da84851c7d00de02a805b07b60e9c0698077006a00dc01f8f0924a2007495085e703f201442c9822f243a086429590330bba0ef41f7810920b901467cc8e9d1fba29cc24c8129088a3dba01bc07700d6015402d80d3074e0f6c01b805101c647e407587c70f963db42f9859326e21f9450083bd07f636dc6078109a6a60d82071cd9b0be608bc90e852b1b0a40cc2ee944f07de043c5e54051874e36746dd91f914e601447b680e91b82447c6c8403780ee01540698103011a038c08b810901ce00d41d380370b3e04947ce8513017e0a4c7d287e1137904960578e7d024338240364117874e0f6c8fc8a730f8e1f2c094900f0fca48fc97b83fa821300d40848f9f0a26516c7a84109999202bc73f91ed1ea1038e02a808d020601dc02d83a701a607e407180e78be608bc8ad8f4104c214ac1a78363206617741f786870dbd038e1d38f9923f229cc3e38f6d0252403c7ee923f0a2645b203bc05500b6034c1d383db00ee00fc95080e301123664298921f17ce04a409580e921ea36da071c3db074e00fc9508e131c6e14c490f812b221a38246eb407780aa016c1d3827301a601dc1db80e301ce042408b8531243e04bc07480d11c1234ea08bc0d11a7904266cc8d410a62022c4e789ed04824182073c3a71b3a35146dd91f900fe1f2c1ec8dc081c7070429881be80ef0f6c1d380890206023403b80e301ce04242f7811723f214c43e5921f0fca04a409783fb268213bc0b381d106b2373a08bc5f31c3614741b181d1025201a43b187e3268231d470a4109904a1f8c3b187c923f20ab2073c3a707b6384c8fc85310f96487c5cf87e5025217bc1fd8e391c0a13bc1ad81d081c7023404483a707b638645ff91f90a621f2c90f87e5025209dca0a83fa80ef2ef40e0405580b60f6c1d3827301a60154071803f00ee039c6bd8bb51afe36041ea8593021207ec6be4109806a4d0405787e11a96403c01e8ba12025039e06983b5090a0e9c79b82430ec61f8c41289bd2682039a071d2a11e6e47246bd407780aa0df402d83a701a60a9415387630fc620942f385ef034e01dc6bd8d811a724d043fd8d7c80ef0f5451083b51bea37ec8c793410b2604846fb405580b60f6c1d380d300aa00f408492a1007e01dc07191f900a23db46a5911f1af904261d381091e29038e1ed83a7007a040c03b91f90a62) (ReplayFast.packedGroup 6 0xa015d36f01ba1f82001c20307660f748eb8531239a1f343e787cb243e2e7c5f38003005600b43cb87490ebe1f942f781e1143e4d6c15c819b01c216243bc877b102e417c2a8860304f500e61b1803881bf04bc24390ec81a739b45a24097830228ea02ec0d300aa015c0b580df00ba0df410181e3041a025c0dc405d81a605ac02b827318b23c4402e803c81bf015c6bb40d380aa015c2c980d31b46387c790921b0235034e02a80d301be015c0728bb7075a14c43e787cb243e1dac3f2812f037e02547358e8703763a32072c0d301be015c07283b3040604246f894091cb9042602b82730be6042470781851c41042610183b3131a1f6c2f7812f1d1a31d474340e580ae09cc6d28d951aee17cc0c240df80ae039402b859301be368c70f811b1e41037e02b80df13964c8206fd3410fc61f943b1875d25be01a40748dd304064c42069c0d30212015c06f8057176e0eb429887cb243e1f9409889bd007e046490d8e211ec2389a08ccda51ec236aa084c05701cb2f4406fcda32436387a069c0570b26037c0728f1101a63c8a072c05701ca0f5408c40e58b2606846d28e21131a17bc0848fbe81bf015c06f8d771be2039479040df80ae037c09341798052029a093c5931b46387c08dcf8107aa26342f78fb926a63d5a08cce091e91037e02b80df1c1e3654072c0290131037e4e583d526821f8c3ff80df1c121e5206fc3d514b61a34093840d04cd026662583b301c9015602a80570132022478f40cb93fe4a7a02ac0990112015408c80df0196015c0fb8e5c819702640bc80df0196026408d8bb70f9e1f2c3b587e5075a022494f90da81bf026402b82730112037c78840cb8132032c01f41f7875a07c6095924483bb14c41d68be6834b00840d240c78a0613e47df409980aa031c02b8ed91e3e015c66885f301ce08bc7d4921d02624a7c2958767206620041f78bcb01323eaa063c0c700aa015c6f8803f07c2164c01e81dd1e420f5c8ba86b7181a07c478841dd89fe04c495089df075a1efc78883d514a1031e13985f3045e3d04063921d0a56075c81985dd07de2f2c8f8868720ba1a9c29f81dd1cd907d60de80b883e714c41d692f90fdd07c61f083ad0f7e32245cf41e9843e085202ac1e900aa39cc01e41e980ae015478f805700aa4724788805703c70eb42988bb7243e1f2c790812f0fca39749a0928d1e45077e1cf926283bb008c1da841d0fcd071608192f283831adc53540518282008402841bb8be21ab435a405380a6082a08dc3d7092606a202bc11b081e039c02b419182aa092a0a9ce7300ef146403b411b803a046c0a98f1322ea015a0a9c153003a046c02b91f90f8e403c03d8d19246e04fc7968df31cbe00d48c24153803a015c75783a3003a14c490f812b00f61d1472f411b803a35e4017811b239a3c4a08dc01d02a63abc04b8d7918c208242c983d500ae064479683e30236069c1d5820d02ce13ec0e289b7263226ec3ac8df308da1f440d49385091e12442a28e6d03ed06e6991821082a7015c068c51907ae2f740a180f9015210ac138932f076e45fc701919481531464a0d8bdd01f210ac35586c2813f4a3472f40578b26007404f8f2b19e217cc0548dad005e0eac02b83e72436080c0338f8b26861d640c2900f1f8e055c8fd8e8f02a63b9202bc09f003a02a46d6802f19e23cac71491cd00ae3e2a054c09f003a3cac0688e8f011238a492880a881a3027c00e81b91e5502a602a8ee4813f0074068809f07aa103c0dd91eb0a6e14d40e081dd0be606142f983d5006a164c00e89cb03be02bc6a980670eb21f4452d807b098e4d4c2a280a883bf36bc7488203281107766bc81671cbe272ca0441c5803a019c6bc41c1838200740dc41c187aa47ac20783e7003a31846bc81671d7e272c3ed924d268506fe96f929f07f906161ea91eb0b260fbc98987b30db206120ddd1c9013d06e6704807a813f03440dc809f076e4c8c2f98593003a06ec0df8d9700ce00743ad87590ec6054c96f8e7a837f007403d85f3003a05040df81c1025e486c6a941c18be6164c0a99240837f01a416f8a6e837717cc035801d011e06ec4f88d971d9a04c463b85690fb5027e0dc80d100aa008401a83e7003a06ec76692511cf603f403d80a3026204ec05b840d013e40447038f8c8377007403d83a30be6164c920900f26e248fc1e383ef23e2052c2979439243e047401a801d23f6319474841b9803a3c4c068807b0746007429891f9243e1f1c0978131201e397c7578609247d034600e807b01a2103c1ea801d0372015c8d68d3f00ce1d6c3b192df1c1237520dcc0d1081e00746308df300bb009402e40d1803a06ec0dc816b01a106e600e80891c220e8c2988055037106ee00e8f131be60e8c29891f9243e1f3c09781310ebe397c7578067019635e20d7ccbd13860bac24c8431035d037e01183d501bd06e67148e111842378a0d7c6110502127c051813b01790696051801e83173afc0ac4181814a39b20b3c2031af10346708853102cd015e4e780d10cb2015a0b3c01d1c2234fc991802f0406485c1c14165825e03a20afd0a11cd1054e8079371247e0f1c127414987ae30ba093c4f1095904962cb81f281bf263c02e80de824316649c541179cda0e2202ec3d50b260172087c7f12319039e1eb85930be608bc900921d14b6)) (q (ReplayFast.packedGroup 6 0xca08cc3af173d039635b81270caa02761eb86b7254a30940f34033805a1b9428f8055001200cc04e80951f8e0d8409880031fa204ec2f48a84812b002404e8003012a01bc00e81311f650276016800900ef00fc773403380120d84001802d001201dc372851f00aa02747c68fd11f8e0dcc5dd8131006617a43728003204a2a1418185af167e049a019c13100063f4437280e5017e00cc381880281cb04c40728b1b0dda200a072c6e90b76170c1dd409d812a01bc0988a82812b3e7c7ee929f0ec61f8c04a40778dca015477c8ee71dde0ff42f683df0481002600480e5001201ec0048077005a0274372851f04720fa436384fb1e56120c098800322c2201c26984d70876052c0a78e5f02764f1c287409d805a1b9428f807709f60024001809d017e1b1c7e584830d8e13ec0988a85253e200c3b386ed0f2604ec0d1814f1d2902fe37281fd16f20ce484093c102322a5c12e409d80ee00242f4800309f63f2c2418131253e200c3b3868d0e061e4c61281a30296053ca1c8e9480ef00b400480e50dca147c02a80031dd61b1c03b8b790dc24f04706807a80ef000c2f48eea8067000c11d8b2080633ccc36d868502b100260168077001217bc0188033003a00f462c809c806701ac1ee84f7000602240198787007e091c0af8d8680670f740198247017e057e64581b8806735bc1d782428063002403b823d005a000c11f87871e921e1c657809c801301dc1eb83dd09ee00b437280030bde0914363815f001200fc623879f144e023c12380312142373a018c3dd09ee0ffc3f087ad201e007436386e5147e05540188033156a4c9426b84d903124e9c11184890ca6110c59387fd06761eba123c3ff13be1f8c09487c9048d057e03b85ef048a0f7427b802d02c23aec1ff87e1201e1eb46ff93fb15be057c6c24245800608fc1ee8244848f302c9da8a52848b0eb4121cc8b173d08fe664809d1ea101de27b802d0dca000c28f80770d8e17b4082cb79204a42040f5811880ef00b400185ef03e63b547cc9435273100b603b836102c201dc1b0802d051e01dc016810504d23cb2082c02d00ee08fc08283df04d23cd40c38e63048304bc4ef410580ee00b40018104847f01dc01680030bda04161348f3e80ef08fc03b80e582c201ea03bc23f00f608fc0828f2b048601dc363802d0dca000c2cc80e5020e397c3708240848700b4372800304d207da120c12f02822a7a11fc1f3020a08f600e8f1080ef00b4001807704d23cc203bc02d000601da082c269005901de0f982691e3500b60168077020a3cb211dc6e127823832082c02d020a00b403b8df31e5601ec0728f591cbd08e60018f30844b0cf43e0820b8efa03820fecb79204a2c6a03bc02d00ee04160b0803c80ef00b40018077020a4a5479f410583e601de0168f1703f2000c01686e51e3617b49c983ff0fc61d8c363810500ed03962cc930480ef000c0488a270dc24f04706803c805b00b403b83d70d6e051461291b480bf02340728a26805b00b402f807a805b00b4001805f01ca0d8404681f50bda2f120fac01d1eb9039604686e5204a1b6c84093c10c1a046c335826280bf1b9402f402d8dca017c03d86e5000617bc112802d0dca08949c983ff0fca1d740fa80e51b0a4c446ff41f5840636120dec1bd0429017e001820b21020d640fa820101ce06f40d981c30d66000c2cc828d2162118402f8217002e14f40fe41f586b2082c834905721060b6c13281f504160d6482b82db20d2050418381cd05ce42e20fac46303e908966de81f909ee13f490d8e32842b2c1c0ed8ac08417082c108c3d50201082e1058003042a084408d902503ee061210ac20b000608442d786190db6015c0e381f7030e049a0fbc7bf03ed084610580030b5e18ec29f908d0a52149c14c82971669082e00183590b5e186436d805720d23fb2100cb7d00b6080438586f91725080602d8b7d164e1bc459141ff962e2d2c3798b4e83f73f2c2798fd083f313f427b8f9480bf092402f41f78bd23cc20f5c6e10db60a5c306908c83b3144481f419b888e066a0dfc5f7053906e61d78be6813b02740dc419b87e2066a067c00d019d02b632d80ac83770f5c0ec41b9828e07aa0d4c2b910890686735812f1ead066e0b7919e832b00fc76c40cf8812033a0c7c99b234e0992067c0cf0895015602a818f032a448c773412796ea049c5bb411b8236066c38187091451066e4f286fb13cd015602a89911dd9065627d84f31dc9063e2818c0709ee3bba0c3c18709e613f479641879e6a13dc79541859446289c3738a2482ef2de45bb86ed163505ae4ee8a0b0dee2842093c6e716f1039e07381270e121bdc515412794461bcc513411b944a288c37f89e281cb039403d411994da04645bd8709163d046638187010df62c7203aca2d00ea309c4f24109886202e2073c9e313ca1bbc4f440e587660eb46c240dd8b56065483b405d8daa145439f405b96fa411c5ba86f31635015e59284331e16063c37d8b2a80ab2e640bb402d8a620eb414240038006015c78f800300aa17cc02b8da119a2164c0b58e1d24363dfc1ea807b26a6016a001c05500ae000c06e8d76800701741eb805701ca000c01680e7035237c460687bf1319039e139803d18b23c4435b8a6681cb017402b80dd030e3c8a06ec05d005b09cc07340038b72) (q (ReplayFast.packedGroup 6 0x5403e409987660074045820302be3a2c96f80df0eca052c3ae809918964a5c7de415f803a022c0b18099284a3ef204cc099004e26b2067c01d019d01760a7805d003a0f847e083b304064d0c3ed814b025204bc7ae828d1d1501760af840f00060074014805d019f02647dd405d800600741f0818d19be3394671802b1f8617d41b1836d1ec20174744863925be033c3b0918113a500ae1d983e109fa17bc01589bc82bf053c4ea803e829f00740a741599bb6000c6ec414f9c4a000c71141499bce000c6f441338e8e1f943ae8a1e800b120c0024097812e049e00e8f4880e3052c0384097812e0352091c4ff0262040e2f589de81ab00746ca4097812e040c1ef8bd501aa46ec6ef40d581aa4b7c8dd8be90555040e04b8103000638641f080030766080c9a187db029604a4097828d1cfd040e7d18e170766080c70487db025e39f204bc09701ce00743a387e30ec64b7c5d28e78812f007407380031f0d021e00e8f8680630f7c5ea402d81aa01a2006c03100be472402f8087001a00b428a85fb0daa0fbc04b4031810e0034016803100bd025e07a83b5085e0c6c12a853b035642fc33491770599021e203800c80bf00f402f8087001a025c016405f80be037611e8f1280bf048c06e800d005a179c02f803d249610341c087cb0fca4c2c081412381ba00740f140dd9e3e037479740cda5ca474a053c4fd1f7d027e00e8f80805b17fc00185fc801b027c0169175001a025400180a70dca00b40fb80230412048c62c8df11e420f8427e89df007a04bc0668e5c82470074006c09f001a37ca04fca210059003601691751e3e0254001802d0fba029c0118f2b001a027c03487610fa2077c263400d801a3cb2016c095000600b400e8f1101cb4a54793402d812a029c072802c82130f5c5b94103803a37c2073c01d1f09029e0d380e7021209cc053810301ce007408480031e4e3c445cd852f0b5e1ab401e4103876a0f54011838d0a6a1f9c28a8103084a4634368869b0e6e1cf4334845106a645ac27381b1221d046e00e8f20821301e4073410586ae0d2c15840e7814e3cbc8e480e59e263c7c91c80dd80063cc48ef8df2813f04bc04f40cf879e07642cd40c98502042205fc48709063a1a053c1a7012a00f4356851d06ba000c39e91f30d5a0d740a0830a813713c40d089de812f05040e240959e5e01e600e8f2480bf0e9c1d68f108063050407a851d076a10bc86b803108ed016e07c940e80af0ecc784405587d605e2023c141240d00ce1f580a68063006406740118a2e3902006c6e5002203740019081001a1b1c28f85e900ad003637280110012147c00680dd00f6000c6848d050d460094217814101f2025c86b4011801a00243728003006207dc02380330d8e00448409175041a059c579401180061b940fb809500120f5400886db0d0a026a023c0030dca00c40fb80330d8e061c04a4033800600c40068f308063003406e80310d6e01ea018c0030dca0374840800d00621b1c2f48095144e13cc02a805f1b5a080c579825321060802018c0030dca0374840800d1f9607ec24180031f961a3401891e31dd500c6018835900f500c600186e5040205ac841808d1582080c6d940118dca2e5438286fd164e00cc5c9400d80621b9406e800d0022096428f40118062000c37280dd2102004402d86c7144e000c3729081008d016e006801d00063c9a018c00309ee0034008801d012a1b1c7934011801a1b9400181f6801b00c400684f700120df437280030bde016c36380950a3e12848ba842701ba42042598b6300222e4c314807919062c2415d80e480f3000c3729081001245d41ea801d0f2a361c1d981fe80b7003400181f480230f5484180c9017e016c047801100f20972072c4130fe61d4413d40dd84220022019ca8f133614dc600403180661b1c27b8030817f420c0648264812b1b9408240318bda1b9400180bf0062420402bca27008f071c09940318bda000c05f801d00120f54372804700ae409408d808b07ea00c202bca27038e015a023c1eb20d211c4231846d00b6115c5848a3716c62d3c8d38b6f15e6011c0d4405b88c611b41c440338bde002400684f704e6000c019851907aa1b943cf82110d62282c900853500b60d3c6419111029d016e50586e500b61954834908322a206f48c340338006002400685ef07aa1b943cf920107aa13dc10886e5006614dc06e907701ca0f1c34080950252048c60b40e58dca06cc0da818f01cd00ce3728a0b240241dc3408d83049a092402d90690429003627b80090dca000c2f78033001a1b1c05f851f084e051c529400d806617bc00483d50dca000c3cf84f704e6007409386b7254a302c0728c25179614dc8ba84270292003402b818506920d54126808f19d248ac41a899715dd003632a845708da48ac205800d0fcd049e01985ef00120f5437280030f3e147c27b8a0b0dca05641aa824d02be049c17b8d8282bf266c82b85370b5d056627b86e502ee016c8419069029f2b6c0ed8b06806717bc004800300660f54372879f06b21b1c27b80bf144e04ce593818d038606cc51b8ab5057e0c540618224816f0f548d684850266083a04ac3dd13bd00ce00e8009000609cc10886a307aa0094217814101f202dc8ca8ce90301002601980091e5a00241b08161012900ce004836102c2) (ReplayFast.packedGroup 6 0xb41d7837d1d6a50dc110402d800600741d7803f00ae4a82015c011005a025c003802b1e6e026c0d3402b802200b40d3818d000e02a41be822118e231b401540a9800e004401681a7012e026e1be80030bfa002204bc011003a3c84008802d034e001c27e809b1a22144c01e928d0282025c4ce409b8006004400e928d1e4e13f400e80c1025e3972040c3df07ba3cfa016c01d005a000c00880e5000d015e1ef8f26805b00440038d11007a0d7404d401180ae00b400383af0022000c0cf8081003a1f1403780c726b61f8c3b187c907020e0c206852f00d204a4a1f92951eb9027e3b187c900d20e041c18129081a14bca1f8230810300fc1be808b045a166416b82171756057c00a81d701020f1c28c809f0d6e48f204fc3d70b6a12f4214853e80e31aac1d780b309de298c9ad4011800e00b402b80710022027c00383af0a624a5490f8fe702560d847048ea0813f14c40dc401185223bdc0f98eff002201b2038c07100ae00b40038a5d003a0ebc0f88e8880e3015c207807f007d015e0168007075e015c075800300e2486c04f92951bd24fb43f185a50d6e382a04fc003075e38ec5df87e30b4a1adc1b04071875e054c075406f87ae040202bc02d000e0ebc075801d0006486c71283af07ae12345df87e30a162072016c007075e00b400180eb01520a5402b882d075e000c1be8ef718fa500202bc02d000e0ebc00180eb01520a5411a801d007e04c4065816b153217bc7448fc300e2037a016c02d000e103c02b809f017e0ebc037803e817f02fc00e807f17a23ef205fc3af07be4a8401f83df003a0ebc1b9808b019a2efc3f187630f9201a496f8381081a058c09480bf0f52163c0d08c11045a08ca066c08b02de057a04fd29500b901be098924480bb00747e04057803a4a547db403185320a6c28e866900ad00b6003802d0062486c1d7853117a2487c71d812f0262056494681488063486c71b402da52a001e0038117000e00b4066802d000e3c6c0188f150e8e3c643f18f010ec61adc0f680690256506c755402d805a001c207801d18b23c949f1803c805b001c018811a800f001c06a8007027a00c4003805d081e033c016803f003a03fc0378d51027e361a037c01d178604ac03791411b5500b607f81c10059017600e8da2805b050c09c805c800f00b4001801d1f0a00b4068801d000600c414a803f1f6a07bc7dd8007013e3a22068c01d005a000c01880d1015200fc711801d00060f8401483b328524d543de8f0903263f0c7dd87bb276d034606880a88267000c00e8e2281a308bc2cf82170032003c90840a9803a000c7da409f87a6124c0cb402d806200b400e809f1f0e0edc3a387e30ec601a47c283d7015200fc7a4812b0d6e034473c410b8bee145c04e41018d5617dc08040d18856323205bc5031f1100b6018840f005a02dc00e829101a2042c67493e31eb9042e01f801d07a6103c85187470fc61d8c034812b0f2a4f8c6538c1081a300747e08427003a3394099806d01b208b48968147269e19242d08232816f00747db87470fc61d8c0348fb5016e26a45f28f56816f022c0948cd91eae057c5d59005046e0ba48618019001e075c05b40c187be17b44ef40578bee2062016c031081e015c0b0802d003a388c00e8beb27c63802016c01d091a00b47e080c102163f12016c48d0a164104094802c80af00c4207801d02c20fd402b8e2317d605dc700405782c200a40be80d100ae00fa068c01d237603447e0417d803a46ec7de41778d6e05f20b0c01d1c3e46ec7db40f7a3e64f1c356830a817b1ab405e405d8b320f5421a805d0032297ca2f80f681330f4c21a849c806300c404c8117803a35da04cc0310132040e00e80031e490266018823d006200747938103003a3c9c1ef8c9f0131040e0bb8e5c819b000c78c4097825e3992041c3d50b2e426c08b4031812e00c400e8082817b17dc6494083819a02f46098da9020635440978181017a369c6c3812f0116121c1168bab02be12bc04182dd029636ac6078da51a5a044a081cd8702c200fc10981310205060610981039b52304c08141798116058e0b1815e827b007406640bd803a02f4066c0031b4d02f620780bd019e033407fc01d1b4d033e00e8da8819b304c1ea801d17863544097810309fa13c46d58da500d21d8c3f18599282e4d4c29a92b7073e03340df8212819b166452f918d027902f620780bd0932007465e8d86817b0fd400e8da707aa00745e191eb0a6e16840c540a7826e0d6417380a7060e191435c85a3019901760128b4501fe49bc05e4031812e00c402e40b7a31a03fa053c13718a901f611582608063103c03e80308137147402d407d87be01f404ccbd5007d01f604c808b003a0f7c250807f045a02dc03e816302f2068413485e70bee026c05389de816f0054013921d019d02661ac808b02c205e411b80b704b500c6018803f003a009407c842f232605dc04c4179803a3a240bbc19d0e8d02668dd8dd280bb05dc04b805d013200fc00e8213081e3f0400e8ce9193a3ef41f8801d193a3ef494f876b02620ecc862840d168a107c055417780ba026401f8213000601b4001801d253e1d9c4008c9d1f7605ac74484b10d1a1d8c3f1801d00060ecc3de84eb1f86179c3d0416b80064e7c0364099852a02620b0c08b045a0f220afc22d200a)))) (q (q (ReplayFast.packedGroup 6 0x1260e3818d01d6000c0ec81a9031e033c05780db02ee05d401483e71972053c1d5812f009201a2057c1d90006033c0e380eb02e20fac0308177005202bc0a790a3073e06da030c00d011a01840a081ac81b700342078a0480c303e42178025001a02341da80db217e438403080ba83b3071c64f80ea838f071c0ec81db800605aa0ecc1d91c1201ea04cc50b0131076600181c483ab000c09c41c780060252076d25901da27f2075c003012a04e4035940501d506960e38132823b04c408e4199838a05aa0c8c19901d504d6094840d0709041608281cc821b04d407c808d04ee04348cc91ae8277060c10680071349047e07e813b0192047a029c2cb00a5059e0b3819082430504975411f814604ec9768bb305ce047c9ee861703ae447419981a481d3138407485011aad035e2cc82e70242035c14641a5a2d6069208fc0a302760b9c5d989b5055e0aa408f4167829a059a0e7c2e7197a04ec1e78bb30436003c0518cbd285a0bac09d82e7079e126c115811f27ba086c1579276838f494406a41c582ea494406741c3a88a4a8c79441bf813a477c08b4011a0160042088c16d018101ce805811100e506f60ea91c0833712540cd402d8e8a00b207dc61d01f506e629b84391689038e0a580e281df00840774073a01e402c03981e9022506460c88076836f05c450480ce836b046c8ef819482cf05540654007800e059a0d9c007177506c600387dc835f001c68341ab800e2f1a0d4c00719fd069e0038fd48347001c5e441a1800e30520cfc0071a0101ee003807a833b001c67b4197800e334a0c9c0071dd5063e0038cfa8317001c6874189800e34220c3c00719f106160038c348303001c5f8417d800e141a0bbc0071b6105d60038fac82e3001c7e7416b800e3ba20b1c0071e6105860038f2a82b7001c62f4159800e316a0a9c00718c1053e0038fc88293001c7e6413f800e3f1a09ec0071b5d04e60038f8e8267001c7bf4127800e3e2a091c0071f19046e0038ecc8233001c7084117800e32ca08ac0071f21040e0038fd08203001c6d940ff800e3f2a073c0071e5903960038eae81bf001c77640d5800e39ea068c0071ba9033e0038e92819b001c74a40cb800e3a42063c0071d1d03160038d528183001c74140bf800e397a05bc0071f5d02ce0038faa8163001c6d040a9800e3ea204fc0071e3d02760038cd48137001c7d84097800e36b2043c0071acd02060038d7880fb001c7174079800e378a036c0071c55017e0038e2880b3001c5f74057800e387201fc0071a7d00ae0038e2c803f001c718401d800e37ca004c007001a3aba003c01f00f2000c0048007011200747934009803e00240a7401fa52a002402c40118436045400f4009802200247aa805e801300fc00880790006017c03e800903ba3f72004c05f07c2004402b80790056179c03e8009007e02041d6806c8103179c03c800309de0fdc05981e480fb00fc01585e7003a01e413980031f6e33a4285809d1eb901b603c83fb0fc61694355809e80bf01e4001803f00ae021a01fc5eb005500de224817519dd00ae01b801d07c201e4001805700563e1a01bd295006e007402b8f10806f01b4008801d07c2015c1728f8100f20f5c00e83e1020200fc4ef812b006d00fe02b80b6806f01e402b8f49027e39e2008c03f002201f42f58057000e017c00e807900060eb42f78531243e04a401b8fc480fb015c00e8079000617ac7c3401181020044036c3ad193100ae03c800302a246e2008c05707c200ac03e801113be001c02b805f003a3e047a48caf025e47b473c4011802201b47ca407d80ae001c02f808d0a2601f41ac805a8057015c003805f00d601e413985f7006e04a48b1930b073e081c015408180ae001c038805e80fb015c093402b800e015c02f851d06c6503401b91a500f20234139800300564a4c13090b9040a08ac8b582b10dc606dc8fe8467267101e600e8f25000e01e4186883880f3015c0734059803a015c00380591c1d01c60468d1a80db015c0fc84f11f35017620780210035015e02e810300ad0176003808900ae0174099401b811a0d64869814101ea05c400d93b880bb015c1f0806d00ba00fc098821313be179c062800680bb001c02b8003003a01b403883e1081e008c02e406d803a001c02b800322ea3ed200dc0130035015e003917500da015c00e800701123c82036c01d00da001c02b80891e4d01b61ef800700ae02240068123007d015e00e8057000e47247da405780ae47240034057803a3f0400e8057007e001c0068e23003a01c4003840f004601b2038c007081e13c45028fba80db0f7c02ec06d003a3394003808d06b201743b187e326aa0ffc1cf85e700fa03ba02ecce525be42d202bc05d0bd60f7c172401189e24322003c007003a00446d3800300224a540674031828a1adc18790e901622f02015c3630bee1474a068261045208ac87f80312306073a008c01100f2004402b801d0056001c1d78f2300e200fc9f687e304b21692038c003003a3c9c04083af028601c40d385ed012d01c61d7851b0d5601c426085e72815025e9708119081a14bca1f803c80af000c00e80111e4e015c0158011000e025c00e83af007e37c4286942902b6069a02bc02b0022015a04bc19f0055015e68c803c805b06bc173930e8057004401580070236) (ReplayFast.packedGroup 6 0xe601c80490066000c08a816d026501260198003004a12142178a3b073e14bc024900503a6048494f82030ed21d943cb875d03c2013c13c80d926d10126001816302da027a01cc039006620b407240398066476c0db811c806700cc0bb4035828208dc0824033800a000c019803f010202bc0d64033834606ac0408047000a00fc0d6800302ed00b60b08005012e022402f4029802a4012013c14b2016044a00bc00500bd004e28c8274800b009c00b83ed000a00b40098029012e12341eb850b08563a94058849d010e00d492780c4805300a4002802d004e005c1f6803307ae142c2158b73093a00e4060924f032900e60b680168067004c00b816d0151004e03d8027000a00cc00980c5090e059400b83ed0072021c0a68073175900e601380050066004c062848702ca005c1f6802d00d6144c07c814100721d84039814b039607341ac809080730014019801302ca01a201bc42f01a500ce00b83ed005200e401b81312022052c002802d0066044424c943900f500e60198017000a00b49468110806f00cc1fe803700d6073c03d4033802e0fb496f8761201639dc014812f202205343e88763004e00140aa8033073e121499140378052009c00b83ed02b2056c01b80bf25be04bc3b19011029a00cc1cf8485239a037201bc005002e00b494680e5253e1d843e8910b013d009e0138017000a00b4035809502ee363409c8099214632e40ba80cf073e3d8c0b54027812a053c013800502ed009e00b802702d64a7c3b087d1221605d2013c19f035233f40c7801707da0014016806b031a4a34067812f25be46dc3b087630296403c01990a7073e087c0ef928d01f2144c20f842f004a3ddc00c847f071e26cc31d93751ffe4da489d4017802e077402480052436040200bc005005a0124080885b035e005c0c980b719724a341f380ff019a4b7c3b183ab0065005e0248013019a494405b4013800a00b4a26807a800b01240028013022a0ed424281a68027012400280b707ce0624009806b02a214c469191f90f8e1f3c807876b002e009c0c98071021a03fc0668487025e01cc071807a804f012400280b724a24a7c06690a101fd005e0248005016e004c046921f247e064c098812b029603fc7b880cc800b009c01c803700aa00dc01c801300d600146918138800b004c2cc81bd002e001401c840f037e06d4046807b06b2513c028805a806f009c01c801701fa0fb400980a9026602742418005032a043406081750a6204bc0ab803700e60e7c6984039876a12140308027029e005c002816a802f005c01380a9007201568ef81268073009c1da8485029d005e00b8061002606fc02a8039024501560098061037e477c059803980ba01ea01bc08d081e03bca0f89f8802f01548e480130b3206f407e802107da0124207806b0ab2018c09981b5037e02cc2988131253e487c3b0839f201e402c09680c10146047c01b817b007220ec1588a8926ea09fc141881b04a2005a031d1c90b32004c20791df0236045c091929f24a21d8406a900f0fa200dc0bd9013044e20ec10f839f042e0054826405580d601ec08f8198804f45d4850801300e206d40d29175002601c40da90a101fa00841f691df0a620714060814d025628d4037921f202202cc1cf80270376142c031866b1ce9004e009837d01d6027c01a8053a446058a01cc0b5026a02ea009c0dd00d6003404980fd004205cc1da842f0026019402980ba806700a43ad876f138d00b603580550066024468d8077007201ac019809102ae00b409d40338072028403b815700aa00cc20783ed236e04a4095807b011e109c1e980a70d6e0704262818514cd029e207819f003205aa047c02900d6023c0c88138811f4734739811a80ef00b405081110065015601680a100660444050803914063d643b8875d00ce02a201cc07b0066028401680cb07da00e409f8055224a1dbc3b181711ce64d8c03b405582963b140b34039806602840c3819d005a032c01483ed025e46dc0b380e700320152016c039033a061c03d8cbd079e00b202ad1cd024500e601c80a30b6e01ea01cc03900aa327c093921b0141015601c807b00d6073c0b0403980f6028402a803901ca00cc03585b9026e035c04a4039814200cc2dc806b0192052c01c80b90d8e13cc0478137051a029a047c08f0a3e0bac36d8a10807301ac0e7813701f200e2064c0a100660fb460487731012029405c80df0a3a032206fc06b039d032601980a107da30243b98809014a02e41ad805b23da50b4128940c8173015406f818b23d9029624190fc814301ec09e80ed010e01ac0478081039e03140c180e902563b040a38761253e025a023c07b003310bc07c80470282032400c80a5014202e48988ec904fa065a076c1ab034604f40bb859900f600b473980c51eb2025a019c03303c6012490d81148067078c02480330206280c3b680b6806701ac0668033085e009464f80ed01fd00ce0148c9f020600cc0c941e380920402002d29f000a1d820cbc1bd056100163d6900f07da00120aac6510ca60e740cb400589ea120c0aa80050b9249d20efcd8d027107760758114815f02bc8ee41d9834e071e3c38174836f2f9403d41ad811204043c380b08243064c3c3819481b701dc0818585016502be1ac808b0112401411b825b0032003c97d8121041d)) (q (ReplayFast.packedGroup 6 0x241cb401f8012025200ec00901b9006e0048162803300240b040178012039200ac009017d004e004809e80230024106400b82d2003a004c00f00120a54007807b0016062400a8009081e0062005c0170016030400780890066005c017922301aa0684004840f008d002e0078015001200143e2808b002e0224019800b025204bc03d835901ee02f4009910b009a1f5c06c880903a2072427785190296004409f92ff0291004e68d80a88017005400480050f8a00740078009000a02cc245809d0116103c80282690016057c00d81d70bee0ef40a587850136201c05280a9002601ea00ec00f011205b4019401b801e2eac0af82dd2055006600c80ae802b003c0d38089003600ca008c1b3027e122c0634009801e00240ed81208013002400b8015019a000c067400980f6003c0048003025600542078011007203fa008c00f00060624044803327c60082004c00f0256022401980210022003c0ba823507e604ac04480330b3e013c0a792d100ce1d6c3c28008802b003c2dc802b002204ac00a801f01b64d8c3b0900b19ba2ec200ac5b9004600740088015081e4f8c03d4023801e16e4011401f801e009c00f81210056003c04480330256476a00fc00f011200cc00b800302d6033c095801f0043476c013401f801e007c28583f1091a43c4014840f183e17342718447004a008200fc01f001d00a600783f1005100ae007801700a100a60078235206614ac89e4017802e01ea00ac015001d008e01c8010803f000c0a7816b0262013a00ec00f01fe1e1c054401797ca003a00ac09d0f0e0622008c1d9001f003c0018010801f007c015400b8052407a004c481079e085c10c801505ba40ac04240058016001401d800f00f6447c018812f001a476c00e4005801601ec0028008801f002c00b800b02120042005c049284e002c00783950a26008c7a58657081e05bc1f8859904320cd401e86dd01e2125c9ec80348017509c01183f10016125c34192090129002e0248023284e066c28992390066003c7a58657081e05bc1f886dd02fe0cd40058015043a0f0c8608007005a0e342278390805b10ec1e18527015a02ac025838a8047509c04a8049284e48e4207819b02de144c9958789092e00cc04f802f004600dc06e400f881e48e401f8041099206340b786e50a2a114c2278451284e001c1068043264610b499583f10336012402a8095005a02ac0418621071a002c0079331264e14b2021cacd154e28bc56282c7018605f41058810807f509c28a86e5247205bc0c684c90086015c003820d076e4c8c5668aa7158a2b0c0be8811101e20ac3c6934d050e0a2401f40578086509c020816f0a2a4cac024923907e2001c02b83c107aa4a64019805901e211fa02cc43b00970e7c025817480af509c91c8007008601040cd843b02de1454995804907e2015c055803307120e7c0b1809f04ae408202bc0070876015c1cf817502ee012e017804b0eb21f449b581a680af17ec10683890eea206a021d427008211240cd816f0a2a4cac372923907e20634264845b0cd2117c003820d00864c8c02b92990782125c1c48e6d0129015e1f8914a80ab0f5404a4043954e28bc56280c302fa2044407877d0f1a00fc14380e08083015c0b7851509ce1b5c1f884e5092e0124860932b247201049988835002a010c02a866908fa15641db83870a5a4632020c16f0a2a4cac1f8805709ce1b5c2728497009248e402080590cd2452a02cd32708f211f41db8387021d015e0b7851509ce1b5c1f8932b01e1015687f90c68093433c00a913e80430fc424684271ffa10843209358803705b40ba40058042001400c400d80360032016c3f10249006e044801a803f006c00e816d003d00060198001009210ac0164049826200cc0c68049004e0004206853107090126019842f0001009e013842b024e00ec06e811b007204e2022c42b004f037401d8045009204e401d808b00aa0354582805700fe048c02c848b024e04bc96f8bab02be1d8416e802680b314645e04057a3ba00ea02ac03b027201540bc811a80ab011401d8585026501160ea8114800b00140c0403f800a057201dc005023100c600280d08057001403e4021800a016200fc00500ad0076002803e802300140154009800a0072000c01f003602240008003061a0372000c07b0036007c04480dd061a1664083823702a6103c01d8045004203ec07980bf0252051c01680fd090e0004020809f056247e413e87c726d20042000c01b0112007c06e830d02a603ec05f800901ce44d400d8089003e0374000802380a6027a00fc023076a1f9c00d80890129006e002801d000a00ac8e480050036007c02f8131023214c46c98056803f01ec002818100b200ac085801f0d6e00c41eb800300fa10ac0a381c3191e186402b877500da1b6c2a58a1a8063001400d812b00b5006e0028079011a015400f802b0006006c03d83590d6e05140188d19278e0c3c54e807480b74284068401b80f60014001805f00fa02340c0805906b2472408c802121a6006c0a5806d0f8a015c05292fd23f1015600280790a3a03d4046945b00f500e6044818d0071014606687870181013e044818d00724a7c3b0900b009e01440d381b7019e467416e8f4080a306340e3404f811200cc0a58045031a00e40ba87871e0a069a024c7870265) (q (ReplayFast.packedGroup 2 0xf5c0a180050856146407c8bdd1d8a39cc25f800b26ea4bba004c007225a009400f81b90a6a0024211400d808a001e0068033005e001c00e800f0006008a003c00d0022001c00c801f00060f5401091eb193e1dd400a812f1496050403d40098012054a011c00900a5001e0048006804300240d8400f801e) (ReplayFast.packedGroup 0 0x26001400b8001003e000c0b6801a800b001c004800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33706 : (runProg 6 (evenMask 217) (s33706,get4 s33706 0) p33706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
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
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h22 h38 h52 h74 h82 h85 h99 h104 h108 h116
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u22 (R u18 (R u6 Z1107 6) 18) 22)
  have u30 := (R u22 (R u18 (R u6 Z1112 6) 18) 22)
  have u54 := (R u22 (R u18 (R u6 Z1114 6) 18) 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s33706 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1003 18),(R Z4876 u8 8),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6233,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R u57 Z2915 57),(R (R Z7119 u30 30) u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u74 Z1352 74),Z5171,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2276,(R Z6496 u30 30),Z2276,Z2276⟩,⟨(R u121 Z3138 121),Z7361,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z608,Z4456,Z608,Z608⟩,⟨Z1539,Z5584,Z1539,Z1539⟩,⟨Z2451,(R (R Z6620 u54 54) u104 104),Z2451,Z2451⟩,⟨Z3278,(R (R Z7633 u24 24) u30 30),Z3278,Z3278⟩⟩,⟨⟨Z771,Z4712,Z771,Z771⟩,⟨(R (R Z1734 u2 2) u38 38),Z5854,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u52 Z2666 52),(R Z6827 u24 24),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3439,(R Z7735 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3835,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1167,(R Z4897 u8 8),Z1167,Z1167⟩,⟨Z2148,Z6285,Z2148,Z2148⟩,⟨(R u121 Z2945 121),(R Z7140 u99 99),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4164,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1384 91),Z5190,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2329,(R (R Z6524 u30 30) u54 54),Z2329,Z2329⟩,⟨Z3192,(R Z7389 u54 54),Z3192,Z3192⟩⟩,⟨⟨(R Z666 u69 69),Z4524,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1571 27),Z5737,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u57 Z2490 57),Z6672,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,(R (R Z7654 u24 24) u99 99),Z3300,Z3300⟩⟩,⟨⟨(R Z799 u8 8),(R Z4765 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1819,Z5946,Z1819,Z1819⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6848 u99 99) u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3566,Z7762,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1193,Z5076,Z1193,Z1193⟩,⟨(R Z2193 u44 44),(R Z6339 u54 54),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2977 121),(R Z7171 u54 54),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,Z4244,Z512,Z512⟩,⟨(R u27 Z1401 27),Z5366,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2378,(R Z6559 u54 54),Z2378,Z2378⟩,⟨Z3209,(R Z7438 u30 30),Z3209,Z3209⟩⟩,⟨⟨(R u74 Z709 74),Z4587,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R Z1629 u30 30),Z5776,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2592 u82 82),Z6742,(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3316,(R Z7681 u24 24),Z3316,Z3316⟩⟩,⟨⟨Z820,(R Z4796 u8 8),Z820,Z820⟩,⟨(R u101 Z1891 101),(R Z5994 u99 99),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2813,Z6876,Z2813,Z2813⟩,⟨Z3616,(R (R Z7794 u54 54) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z190,(R Z4012 u8 8),Z190,Z190⟩,⟨(R Z1251 u86 86),Z5124,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2260 108),(R (R Z6464 u24 24) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u52 Z3070 52),(R Z7337 u24 24),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4380,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R Z1470 u30 30),Z5403,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2427,(R (R Z6590 u54 54) u99 99),Z2427,Z2427⟩,⟨Z3262,(R Z7459 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z751,Z4648,Z751,Z751⟩,⟨Z1650,Z5811,Z1650,Z1650⟩,⟨(R u52 Z2650 52),(R Z6782 u30 30),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3372,(R (R Z7706 u30 30) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u18 (R Z907 u2 2) 18),(R Z4854 u8 8),(R u18 (R Z907 u2 2) 18),(R u18 (R Z907 u2 2) 18)⟩,⟨(R u37 Z1962 37),Z6110,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2856,(R Z7073 u99 99),Z2856,Z2856⟩,⟨Z3689,(R Z7840 u54 54),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3754,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z1036 u82 82),(R Z4884 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u121 Z2106 121),(R Z6246 u24 24),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2929 57),(R (R Z7125 u30 30) u54 54),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z385,Z4108,Z385,Z385⟩,⟨(R u27 Z1365 27),Z5177,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2287 37),(R (R Z6501 u30 30) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3150 121),(R (R Z7367 u54 54) u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z618,Z4472,Z618,Z618⟩,⟨(R Z1548 u86 86),Z5649,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2461 u44 44),(R Z6624 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3282,(R (R Z7638 u24 24) u30 30),Z3282,Z3282⟩⟩,⟨⟨Z775,Z4728,Z775,Z775⟩,⟨Z1759,Z5863,Z1759,Z1759⟩,⟨(R u52 Z2671 52),(R (R Z6831 u30 30) u104 104),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3447,(R Z7740 u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3859,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1175 85),(R Z4901 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2155 108),(R Z6304 u24 24),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),(R Z7146 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z488 74),Z4184,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1389 91),Z5233,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,(R Z6532 u30 30),Z2345,Z2345⟩,⟨Z3197,(R (R Z7423 u24 24) u30 30),Z3197,Z3197⟩⟩,⟨⟨Z671,Z4540,Z671,Z671⟩,⟨(R u91 Z1585 91),Z5750,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2523 121),Z6688,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3304,(R (R Z7659 u24 24) u99 99),Z3304,Z3304⟩⟩,⟨⟨Z805,(R Z4776 u8 8),Z805,Z805⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨Z2790,(R Z6854 u99 99),Z2790,Z2790⟩,⟨Z3574,(R (R Z7770 u99 99) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3883,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨Z1233,Z5082,Z1233,Z1233⟩,⟨(R u108 Z2203 108),Z6348,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2981 121),Z7297,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),Z5377,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2382,Z6564,Z2382,Z2382⟩,⟨Z3232,(R Z7443 u30 30),Z3232,Z3232⟩⟩,⟨⟨(R Z721 u70 70),Z4600,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1634,Z5782,Z1634,Z1634⟩,⟨(R u52 Z2597 52),Z6764,(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3326,(R (R Z7688 u30 30) u99 99),Z3326,Z3326⟩⟩,⟨⟨Z824,(R Z4823 u8 8),Z824,Z824⟩,⟨(R u101 Z1896 101),(R Z6000 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2821,Z6883,Z2821,Z2821⟩,⟨Z3633,(R (R Z7805 u54 54) u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R Z4028 u8 8),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5135,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2264 108),(R Z6473 u24 24),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3097 108),(R Z7343 u30 30),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u74 Z592 74),Z4400,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u85 Z1482 85),Z5409,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2432,(R Z6596 u99 99),Z2432,Z2432⟩,⟨Z3266,(R (R Z7465 u54 54) u104 104),Z3266,Z3266⟩⟩,⟨⟨Z755,Z4664,Z755,Z755⟩,⟨Z1655,Z5816,Z1655,Z1655⟩,⟨(R u52 Z2654 52),Z6787,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3378,(R (R Z7711 u30 30) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u27 Z954 27),(R Z4858 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1972 37),Z6132,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2864 52),Z7080,(R u52 Z2864 52),(R u52 Z2864 52)⟩,⟨Z3694,Z7848,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1040 u116 116),(R Z4888 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z2138 u44 44),(R Z6260 u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R Z7129 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4124,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨(R u27 Z1372 27),Z5181,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2310 101),(R Z6509 u30 30),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3180 u30 30) u54 54),(R Z7372 u104 104),(R (R Z3180 u30 30) u54 54),(R (R Z3180 u30 30) u54 54)⟩⟩,⟨⟨(R Z640 u5 5),Z4488,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1554 27),Z5678,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2467 108),Z6654,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3292,(R (R Z7643 u24 24) u99 99),Z3292,Z3292⟩⟩,⟨⟨Z780,(R Z4748 u8 8),Z780,Z780⟩,⟨Z1763,Z5869,Z1763,Z1763⟩,⟨(R (R Z2722 u21 21) u54 54),(R Z6837 u30 30),(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩,⟨Z3465,(R Z7746 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1180,Z4988,Z1180,Z1180⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6316 u99 99),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2953 57),(R Z7151 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4212,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1393 91),Z5305,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2353 u38 38),(R Z6538 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3201,(R Z7428 u24 24),Z3201,Z3201⟩⟩,⟨⟨(R u6 Z686 6),Z4556,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1592 91),Z5758,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 (R u18 Z2557 18) 52),Z6709,(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,⟨Z3308,(R (R Z7665 u24 24) u104 104),Z3308,Z3308⟩⟩,⟨⟨Z811,(R Z4782 u8 8),Z811,Z811⟩,⟨(R u52 Z1834 52),(R Z5981 u24 24),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2802 u86 86),(R (R Z6860 u54 54) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3589,(R (R Z7775 u99 99) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z175,(R Z3980 u8 8),Z175,Z175⟩,⟨Z1237,Z5086,Z1237,Z1237⟩,⟨(R u108 Z2252 108),(R Z6454 u24 24),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7302,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4284,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1425 91),Z5381,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R (R Z6570 u99 99) u104 104),Z2401,Z2401⟩,⟨Z3240,Z7448,Z3240,Z3240⟩⟩,⟨⟨Z729,Z4616,Z729,Z729⟩,⟨Z1641,Z5786,Z1641,Z1641⟩,⟨Z2620,(R Z6770 u99 99),Z2620,Z2620⟩,⟨Z3339,(R Z7695 u30 30),Z3339,Z3339⟩⟩,⟨⟨Z829,(R Z4833 u8 8),Z829,Z829⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6009,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2838,Z7058,Z2838,Z2838⟩,⟨Z3642,(R Z7810 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4044 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5154,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2268 108),(R (R Z6483 u24 24) u54 54),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3110 57),(R Z7348 u30 30),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4416,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1496,Z5413,Z1496,Z1496⟩,⟨Z2437,(R Z6606 u104 104),Z2437,Z2437⟩,⟨Z3270,(R Z7476 u54 54),Z3270,Z3270⟩⟩,⟨⟨Z760,Z4680,Z760,Z760⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨(R u52 Z2658 52),Z6792,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3385,(R Z7722 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u91 Z971 91),(R Z4864 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1999 101),(R Z6140 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2887,(R (R Z7109 u24 24) u99 99),Z2887,Z2887⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z4893 u8 8),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R (R Z2143 u10 10) u44 44),Z6270,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),Z7135,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,⟨(R u91 Z1380 91),Z5186,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2317 101),(R Z6514 u30 30),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R (R Z3184 u30 30) u54 54),Z7383,(R (R Z3184 u30 30) u54 54),(R (R Z3184 u30 30) u54 54)⟩⟩,⟨⟨Z647,Z4508,Z647,Z647⟩,⟨(R u27 Z1564 27),Z5716,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u108 Z2474 108),Z6665,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3296,(R (R Z7649 u24 24) u54 54),Z3296,Z3296⟩⟩,⟨⟨Z787,(R Z4758 u8 8),Z787,Z787⟩,⟨Z1787,Z5882,Z1787,Z1787⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6842,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3538,Z7757,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z113,Z3874,Z113,Z113⟩,⟨(R u85 Z1187 85),Z5065,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u74 Z2163 74),Z6328,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2973 121),Z7162,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4228,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1397 27),Z5330,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2371,Z6550,Z2371,Z2371⟩,⟨Z3205,(R Z7433 u24 24),Z3205,Z3205⟩⟩,⟨⟨Z701,Z4572,Z701,Z701⟩,⟨Z1606,Z5771,Z1606,Z1606⟩,⟨(R Z2588 u116 116),(R Z6736 u24 24),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3312,(R Z7676 u24 24),Z3312,Z3312⟩⟩,⟨⟨Z815,(R Z4790 u8 8),Z815,Z815⟩,⟨(R u37 Z1879 37),(R Z5986 u30 30),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,(R Z6871 u54 54),Z2806,Z2806⟩,⟨Z3596,(R Z7786 u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z186,(R Z4000 u8 8),Z186,Z186⟩,⟨Z1247,Z5113,Z1247,Z1247⟩,⟨(R u108 Z2256 108),(R (R Z6460 u24 24) u99 99),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7332 u24 24) u30 30),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z565,Z4300,Z565,Z565⟩,⟨(R u91 Z1429 91),Z5389,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,(R Z6580 u99 99),Z2407,Z2407⟩,⟨Z3251,(R (R Z7453 u99 99) u104 104),Z3251,Z3251⟩⟩,⟨⟨Z742,Z4632,Z742,Z742⟩,⟨Z1646,Z5805,Z1646,Z1646⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6776 u54 54),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3351,(R (R Z7700 u30 30) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u22 (R u18 Z884 18) 22),(R Z4846 u8 8),(R u22 (R u18 Z884 18) 22),(R u22 (R u18 Z884 18) 22)⟩,⟨Z1958,Z6022,Z1958,Z1958⟩,⟨Z2852,(R Z7065 u54 54),Z2852,Z2852⟩,⟨Z3661,(R Z7817 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z336,Z4072,Z336,Z336⟩,⟨Z1307,Z5161,Z1307,Z1307⟩,⟨(R u108 Z2272 108),(R Z6490 u24 24),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3123 57),(R Z7353 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4440,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1532,Z5555,Z1532,Z1532⟩,⟨Z2444,(R Z6612 u104 104),Z2444,Z2444⟩,⟨Z3274,Z7481,Z3274,Z3274⟩⟩,⟨⟨Z765,Z4696,Z765,Z765⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5849,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2662 52),(R (R Z6821 u24 24) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3432,(R (R Z7730 u30 30) u54 54),Z3432,Z3432⟩⟩,⟨⟨(R u91 Z980 91),(R Z4869 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2032 u38 38),(R Z6158 u54 54),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7115 u24 24) u54 54),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4880 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u57 Z2067 57),Z6234,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2916 57),(R (R Z7120 u30 30) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4096,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1355 u82 82),Z5172,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u37 Z2278 37),(R (R Z6497 u30 30) u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),(R (R Z7362 u99 99) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4460,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1542,Z5612,Z1542,Z1542⟩,⟨Z2455,(R Z6621 u104 104),Z2455,Z2455⟩,⟨Z3279,(R (R (R Z7634 u24 24) u30 30) u99 99),Z3279,Z3279⟩⟩,⟨⟨Z772,Z4716,Z772,Z772⟩,⟨(R (R Z1735 u2 2) u38 38),Z5855,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u52 Z2667 52),(R Z6828 u24 24),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3441,(R Z7736 u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3841,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1168,(R Z4898 u8 8),Z1168,Z1168⟩,⟨(R u74 Z2150 74),Z6288,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2946,(R (R Z7142 u54 54) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4168,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1385 91),Z5191,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2333,(R Z6525 u30 30),Z2333,Z2333⟩,⟨Z3193,(R Z7395 u54 54),Z3193,Z3193⟩⟩,⟨⟨(R Z668 u69 69),Z4528,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1572 27),Z5747,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2493 57),(R Z6680 u54 54),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3301,(R (R Z7655 u24 24) u99 99),Z3301,Z3301⟩⟩,⟨⟨(R Z801 u8 8),(R Z4766 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u52 Z1821 52),Z5960,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6850 u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3569,(R Z7766 u54 54),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1194,Z5078,Z1194,Z1194⟩,⟨(R Z2194 u44 44),(R Z6340 u54 54),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2978 121),Z7172,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4248,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),Z5373,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2379,(R Z6560 u54 54),Z2379,Z2379⟩,⟨Z3210,(R Z7439 u30 30),Z3210,Z3210⟩⟩,⟨⟨(R u74 Z710 74),Z4588,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5778,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6745 u54 54),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3317,(R (R Z7685 u24 24) u54 54),Z3317,Z3317⟩⟩,⟨⟨Z821,(R Z4797 u8 8),Z821,Z821⟩,⟨(R u101 Z1892 101),(R Z5996 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2814,Z6877,Z2814,Z2814⟩,⟨Z3619,(R (R Z7795 u54 54) u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z191,(R Z4016 u8 8),Z191,Z191⟩,⟨Z1252,Z5128,Z1252,Z1252⟩,⟨(R u108 Z2261 108),(R Z6469 u24 24),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3075 u44 44),(R Z7338 u24 24),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4384,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u85 Z1475 85),Z5404,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2429,(R (R Z6591 u54 54) u99 99),Z2429,Z2429⟩,⟨Z3263,(R Z7460 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z752,Z4652,Z752,Z752⟩,⟨Z1652,Z5813,Z1652,Z1652⟩,⟨(R u52 Z2651 52),Z6783,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3373,(R (R Z7707 u30 30) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z936,(R Z4855 u8 8),Z936,Z936⟩,⟨(R u37 Z1969 37),Z6112,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2857,(R Z7074 u104 104),Z2857,Z2857⟩,⟨Z3690,(R Z7841 u54 54),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4885 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2112,(R Z6249 u30 30),Z2112,Z2112⟩,⟨(R u121 Z2930 121),(R Z7126 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,Z4112,Z387,Z387⟩,⟨(R u27 Z1367 27),Z5178,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u37 Z2291 37),(R (R Z6502 u30 30) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,(R Z7368 u99 99),Z3155,Z3155⟩⟩,⟨⟨Z619,Z4476,Z619,Z619⟩,⟨(R Z1550 u86 86),Z5671,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u108 Z2462 108),(R Z6625 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3283,(R (R (R Z7640 u24 24) u30 30) u54 54),Z3283,Z3283⟩⟩,⟨⟨Z776,Z4732,Z776,Z776⟩,⟨Z1760,Z5864,Z1760,Z1760⟩,⟨(R u52 Z2672 52),(R Z6833 u30 30),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3456,(R Z7742 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3860,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1176 85),(R Z4902 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6305 u30 30),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2950 57),(R Z7147 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4188,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1390 91),Z5276,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2348,(R Z6533 u99 99),Z2348,Z2348⟩,⟨Z3198,(R Z7424 u24 24),Z3198,Z3198⟩⟩,⟨⟨(R u6 Z673 6),Z4544,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1586 91),Z5751,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R Z6701 u54 54),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3305,(R (R Z7661 u24 24) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z806,(R Z4777 u8 8),Z806,Z806⟩,⟨(R u52 Z1828 52),Z5969,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2796,(R Z6855 u99 99),Z2796,Z2796⟩,⟨Z3575,(R (R Z7771 u99 99) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3885,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨Z1234,Z5083,Z1234,Z1234⟩,⟨(R Z2222 u99 99),(R (R Z6449 u24 24) u30 30),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2982 121),(R Z7298 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4272,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1422 91),Z5378,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z6566,Z2388,Z2388⟩,⟨Z3233,(R Z7444 u99 99),Z3233,Z3233⟩⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨Z1635,Z5783,Z1635,Z1635⟩,⟨(R u52 Z2600 52),(R Z6767 u24 24),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3327,(R (R Z7689 u30 30) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z825,(R Z4827 u8 8),Z825,Z825⟩,⟨(R u101 Z1898 101),Z6005,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z7053,Z2824,Z2824⟩,⟨Z3635,(R Z7806 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z300,(R Z4032 u8 8),Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5151,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),(R Z6474 u24 24),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),(R (R Z7344 u30 30) u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u74 Z593 74),Z4404,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1483,Z5410,Z1483,Z1483⟩,⟨Z2433,(R Z6598 u99 99),Z2433,Z2433⟩,⟨Z3267,(R Z7466 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z757,Z4668,Z757,Z757⟩,⟨Z1656,Z5828,Z1656,Z1656⟩,⟨(R u52 Z2655 52),Z6788,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3380,(R Z7718 u30 30),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z964 91),(R Z4861 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1973 37),(R Z6136 u99 99),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u52 Z2865 52),Z7081,(R u52 Z2865 52),(R u52 Z2865 52)⟩,⟨Z3696,(R Z7852 u54 54),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4890 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z2139 u10 10) u44 44),(R Z6261 u104 104),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2934 121),Z7131,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4128,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨(R u27 Z1377 27),Z5183,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2311 101),(R Z6510 u30 30),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3181 u30 30),(R (R Z7374 u54 54) u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R Z642 u5 5),Z4492,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1558 27),Z5703,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2468 108),Z6656,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3293,(R (R Z7644 u24 24) u104 104),Z3293,Z3293⟩⟩,⟨⟨Z781,(R Z4751 u8 8),Z781,Z781⟩,⟨Z1773,Z5870,Z1773,Z1773⟩,⟨(R u101 Z2729 101),(R Z6838 u30 30),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3472,(R Z7747 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1182,Z5020,Z1182,Z1182⟩,⟨Z2160,(R Z6317 u104 104),Z2160,Z2160⟩,⟨(R u57 Z2954 57),Z7158,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4216,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1394,Z5308,Z1394,Z1394⟩,⟨Z2358,(R Z6540 u104 104),Z2358,Z2358⟩,⟨Z3202,(R Z7429 u24 24),Z3202,Z3202⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4560,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u91 Z1596 91),Z5759,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u18 Z2561 18),Z6712,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3309,(R (R Z7666 u24 24) u104 104),Z3309,Z3309⟩⟩,⟨⟨Z812,(R Z4783 u8 8),Z812,Z812⟩,⟨(R u52 Z1837 52),(R Z5982 u24 24),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2803 u86 86),(R Z6861 u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3591,(R Z7782 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z177,(R Z3984 u8 8),Z177,Z177⟩,⟨Z1244,Z5087,Z1244,Z1244⟩,⟨(R u108 Z2253 108),(R Z6456 u24 24),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7304 u54 54),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4288,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1426 91),Z5383,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,(R (R Z6571 u99 99) u104 104),Z2403,Z2403⟩,⟨Z3241,(R Z7450 u54 54),Z3241,Z3241⟩⟩,⟨⟨Z732,Z4620,Z732,Z732⟩,⟨Z1642,Z5787,Z1642,Z1642⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6771 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3340,(R Z7696 u30 30),Z3340,Z3340⟩⟩,⟨⟨Z830,(R Z4835 u8 8),Z830,Z830⟩,⟨(R u101 Z1936 101),(R Z6018 u54 54),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2839,(R Z7059 u99 99),Z2839,Z2839⟩,⟨Z3644,(R Z7811 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),(R Z4048 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5156,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2269 108),(R Z6485 u24 24),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3111 57),(R (R Z7350 u30 30) u54 54),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4420,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1527,Z5414,Z1527,Z1527⟩,⟨Z2438,(R Z6608 u104 104),Z2438,Z2438⟩,⟨Z3271,Z7477,Z3271,Z3271⟩⟩,⟨⟨Z761,Z4684,Z761,Z761⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5843,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2659 52),(R (R Z6818 u24 24) u30 30),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3386,(R (R Z7724 u30 30) u54 54),Z3386,Z3386⟩⟩,⟨⟨(R u91 Z973 91),(R Z4865 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z2000 101),Z6145,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2889,(R (R Z7110 u24 24) u104 104),Z2889,Z2889⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R Z4894 u8 8),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u108 Z2144 108),Z6272,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2940 121),Z7136,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1381 91),Z5187,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2320 101),(R Z6515 u30 30),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3186,(R Z7385 u54 54),Z3186,Z3186⟩⟩,⟨⟨Z656,Z4512,Z656,Z656⟩,⟨(R u27 Z1565 27),Z5734,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2477,Z6666,Z2477,Z2477⟩,⟨Z3297,(R Z7650 u24 24),Z3297,Z3297⟩⟩,⟨⟨Z790,(R Z4759 u8 8),Z790,Z790⟩,⟨Z1788,(R Z5918 u99 99),Z1788,Z1788⟩,⟨(R u101 Z2738 101),(R Z6845 u54 54),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3539,Z7758,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1188 85),Z5066,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2170,Z6332,Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z7165,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4232,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u27 Z1398 27),Z5338,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,Z6552,Z2374,Z2374⟩,⟨Z3206,(R Z7434 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u74 Z703 74),Z4576,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1625,Z5773,Z1625,Z1625⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6737 u30 30),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3313,(R Z7677 u24 24),Z3313,Z3313⟩⟩,⟨⟨Z817,(R Z4792 u8 8),Z817,Z817⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5988 u30 30),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2808,Z6872,Z2808,Z2808⟩,⟨Z3613,(R (R Z7788 u54 54) u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z187,(R Z4003 u8 8),Z187,Z187⟩,⟨(R Z1248 u86 86),Z5114,(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2257 108),(R (R Z6461 u24 24) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7333 u24 24),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z570,Z4304,Z570,Z570⟩,⟨(R u91 Z1430 91),Z5399,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2414,(R Z6581 u99 99),Z2414,Z2414⟩,⟨Z3258,(R Z7455 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z747,Z4636,Z747,Z747⟩,⟨Z1647,Z5807,Z1647,Z1647⟩,⟨(R Z2646 u99 99),Z6777,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3352,(R (R (R Z7702 u30 30) u54 54) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u22 (R u18 Z894 18) 22),(R Z4847 u8 8),(R u22 (R u18 Z894 18) 22),(R u22 (R u18 Z894 18) 22)⟩,⟨(R u37 Z1959 37),Z6024,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2853,Z7066,Z2853,Z2853⟩,⟨Z3663,(R Z7834 u54 54),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z346,Z4080,Z346,Z346⟩,⟨(R (R Z1330 u10 10) u30 30),Z5162,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u108 Z2273 108),(R Z6491 u24 24),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3132 121),(R Z7354 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4444,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1533,Z5556,Z1533,Z1533⟩,⟨Z2445,(R (R Z6617 u54 54) u104 104),Z2445,Z2445⟩,⟨Z3275,Z7482,Z3275,Z3275⟩⟩,⟨⟨Z766,Z4700,Z766,Z766⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5850,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2663 52),(R Z6823 u24 24),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3433,(R (R Z7731 u30 30) u54 54),Z3433,Z3433⟩⟩,⟨⟨(R u91 Z982 91),(R Z4871 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6160 u54 54),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7116 u24 24),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,(R Z4882 u8 8),Z1021,Z1021⟩,⟨(R u57 Z2076 57),Z6236,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2917 57),(R Z7122 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4100,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1362 27),Z5174,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2281 37),(R (R Z6498 u30 30) u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3143 121),(R Z7364 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4464,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1545,Z5616,Z1545,Z1545⟩,⟨(R Z2458 u44 44),(R Z6622 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3280,(R (R (R Z7635 u24 24) u30 30) u104 104),Z3280,Z3280⟩⟩,⟨⟨Z773,Z4720,Z773,Z773⟩,⟨(R (R Z1737 u2 2) u38 38),Z5856,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u52 Z2668 52),(R Z6829 u30 30),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3443,(R (R Z7738 u54 54) u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3854,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z1170 u21 21) u24 24),(R Z4899 u8 8),(R (R Z1170 u21 21) u24 24),(R (R Z1170 u21 21) u24 24)⟩,⟨(R u74 Z2152 74),(R Z6301 u24 24),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2947 57),(R Z7143 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4176,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1387 91),Z5192,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2341,(R Z6528 u30 30),Z2341,Z2341⟩,⟨Z3194,(R Z7396 u54 54),Z3194,Z3194⟩⟩,⟨⟨(R Z669 u69 69),Z4532,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1580 91),Z5748,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2516 121),Z6681,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3302,(R (R (R Z7657 u24 24) u54 54) u99 99),Z3302,Z3302⟩⟩,⟨⟨(R Z803 u8 8),(R Z4768 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1822,Z5965,Z1822,Z1822⟩,⟨Z2781,(R Z6851 u99 99),Z2781,Z2781⟩,⟨Z3570,(R Z7767 u54 54),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨Z1199,Z5079,Z1199,Z1199⟩,⟨(R Z2195 u44 44),Z6341,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2979 121),(R Z7295 u24 24),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4252,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1403 27),Z5375,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2380,Z6561,Z2380,Z2380⟩,⟨Z3211,(R (R Z7441 u30 30) u54 54),Z3211,Z3211⟩⟩,⟨⟨Z713,Z4592,Z713,Z713⟩,⟨(R Z1631 u24 24),Z5779,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6746,Z2594,Z2594⟩,⟨Z3319,(R (R Z7686 u24 24) u54 54),Z3319,Z3319⟩⟩,⟨⟨Z822,(R Z4819 u8 8),Z822,Z822⟩,⟨(R u101 Z1894 101),(R Z5997 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2815,(R Z6881 u54 54),Z2815,Z2815⟩,⟨Z3620,(R Z7796 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z192,(R Z4020 u8 8),Z192,Z192⟩,⟨(R Z1253 u86 86),Z5133,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2262 108),(R Z6470 u24 24),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3090 108),(R (R Z7340 u24 24) u54 54),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4388,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1476,Z5405,Z1476,Z1476⟩,⟨Z2430,(R (R Z6592 u54 54) u99 99),Z2430,Z2430⟩,⟨Z3264,(R Z7462 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z753,Z4656,Z753,Z753⟩,⟨Z1653,Z5814,Z1653,Z1653⟩,⟨(R u52 Z2652 52),(R Z6784 u99 99),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3375,(R (R (R Z7709 u30 30) u54 54) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u27 Z941 27),(R Z4856 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1970 37),(R Z6121 u24 24),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2858,Z7076,Z2858,Z2858⟩,⟨Z3691,Z7842,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4886 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z2117,Z6254,Z2117,Z2117⟩,⟨(R u121 Z2931 121),(R Z7127 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z396,Z4116,Z396,Z396⟩,⟨(R u27 Z1368 27),Z5179,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2304 101),(R (R Z6503 u30 30) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3158,(R Z7369 u99 99),Z3158,Z3158⟩⟩,⟨⟨Z621,Z4480,Z621,Z621⟩,⟨(R Z1551 u86 86),Z5676,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2464,(R Z6626 u104 104),Z2464,Z2464⟩,⟨Z3284,(R (R Z7641 u24 24) u30 30),Z3284,Z3284⟩⟩,⟨⟨Z777,(R Z4745 u8 8),Z777,Z777⟩,⟨Z1761,Z5866,Z1761,Z1761⟩,⟨(R u52 Z2673 52),(R Z6834 u30 30),(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3460,(R Z7743 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3861,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1177 85),(R Z4903 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2157 108),(R Z6308 u30 30),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),(R (R Z7149 u54 54) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z498 74),Z4192,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1391 91),Z5281,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2350 u38 38),(R Z6534 u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3199,(R (R Z7425 u24 24) u99 99),Z3199,Z3199⟩⟩,⟨⟨Z675,Z4548,Z675,Z675⟩,⟨(R u91 Z1590 91),Z5752,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,(R Z6702 u54 54),Z2537,Z2537⟩,⟨Z3306,(R (R Z7662 u24 24) u104 104),Z3306,Z3306⟩⟩,⟨⟨Z808,(R Z4778 u8 8),Z808,Z808⟩,⟨(R u52 Z1830 52),Z5970,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2800,(R Z6857 u104 104),Z2800,Z2800⟩,⟨Z3578,(R (R (R Z7773 u54 54) u99 99) u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3886,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1235,Z5084,Z1235,Z1235⟩,⟨(R u108 Z2250 108),(R (R Z6450 u24 24) u30 30),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7299 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4276,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z5379,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,Z6568,Z2389,Z2389⟩,⟨Z3234,(R Z7445 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z726,Z4608,Z726,Z726⟩,⟨Z1636,Z5784,Z1636,Z1636⟩,⟨(R u52 Z2601 52),(R Z6768 u30 30),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3331,(R Z7692 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z826,(R Z4828 u8 8),Z826,Z826⟩,⟨(R u101 Z1899 101),Z6006,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2834,(R Z7056 u24 24),Z2834,Z2834⟩,⟨Z3639,(R Z7807 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),(R Z4036 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5152,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2266 108),(R (R Z6481 u24 24) u54 54),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3105,(R (R Z7345 u30 30) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4408,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u85 Z1487 85),Z5411,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2434,(R Z6600 u99 99),Z2434,Z2434⟩,⟨Z3268,(R Z7467 u104 104),Z3268,Z3268⟩⟩,⟨⟨Z758,Z4672,Z758,Z758⟩,⟨Z1657,Z5829,Z1657,Z1657⟩,⟨(R u52 Z2656 52),(R Z6790 u54 54),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3382,(R (R Z7720 u30 30) u54 54),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z967 91),(R Z4862 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),(R Z6137 u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2867,(R (R Z7107 u24 24) u30 30),Z2867,Z2867⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R Z4891 u8 8),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6264 u104 104),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2935 121),Z7132,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z404 u104 104),Z4136,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1378 91),Z5184,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2313 101),(R Z6512 u30 30),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R (R Z3182 u30 30) u54 54),(R Z7375 u104 104),(R (R Z3182 u30 30) u54 54),(R (R Z3182 u30 30) u54 54)⟩⟩,⟨⟨(R Z643 u5 5),Z4500,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1559 27),Z5705,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2471,(R Z6662 u54 54),Z2471,Z2471⟩,⟨Z3294,(R Z7646 u24 24),Z3294,Z3294⟩⟩,⟨⟨Z783,(R Z4752 u8 8),Z783,Z783⟩,⟨Z1785,Z5871,Z1785,Z1785⟩,⟨(R u101 Z2732 101),(R Z6839 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3489,Z7754,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,Z5047,Z1184,Z1184⟩,⟨(R u74 Z2161 74),(R Z6320 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2955 57),(R Z7160 u54 54),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4220,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1395 27),Z5309,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2367,Z6545,Z2367,Z2367⟩,⟨Z3203,(R (R Z7431 u24 24) u54 54),Z3203,Z3203⟩⟩,⟨⟨(R u74 Z698 74),Z4564,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1597 91),Z5760,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6732,Z2573,Z2573⟩,⟨Z3310,(R Z7673 u24 24),Z3310,Z3310⟩⟩,⟨⟨Z813,(R Z4787 u8 8),Z813,Z813⟩,⟨(R u108 Z1859 108),(R Z5984 u24 24),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2804 u86 86),(R Z6862 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3593,(R (R Z7784 u54 54) u99 99),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z184,(R Z3988 u8 8),Z184,Z184⟩,⟨Z1245,Z5111,Z1245,Z1245⟩,⟨(R u108 Z2254 108),(R (R Z6457 u24 24) u99 99),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7305,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4292,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1427 91),Z5386,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,(R (R Z6572 u99 99) u104 104),Z2404,Z2404⟩,⟨Z3245,Z7451,Z3245,Z3245⟩⟩,⟨⟨Z733,Z4624,Z733,Z733⟩,⟨Z1643,Z5788,Z1643,Z1643⟩,⟨(R Z2642 u116 116),Z6773,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3341,(R (R (R Z7697 u30 30) u99 99) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4838 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1937 101),(R Z6020 u54 54),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2841,(R Z7060 u104 104),Z2841,Z2841⟩,⟨Z3645,(R (R Z7815 u54 54) u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z334,Z4052,Z334,Z334⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5159,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2270 108),(R Z6486 u24 24),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3112 57),(R Z7351 u30 30),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4428,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1529,Z5548,Z1529,Z1529⟩,⟨Z2439,(R Z6609 u104 104),Z2439,Z2439⟩,⟨Z3272,Z7478,Z3272,Z3272⟩⟩,⟨⟨Z763,Z4688,Z763,Z763⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5847,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2660 52),(R Z6819 u24 24),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3390,(R Z7725 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u91 Z977 91),(R Z4866 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2009 u99 99) u104 104),Z6149,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2894,(R Z7112 u24 24),Z2894,Z2894⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4895 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2145 108),Z6276,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2941 121),(R (R Z7137 u99 99) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4156,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1382 91),Z5188,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2322 101),(R Z6516 u30 30),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3187,Z7386,Z3187,Z3187⟩⟩,⟨⟨Z660,Z4516,Z660,Z660⟩,⟨(R u27 Z1566 27),Z5735,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2480 108),Z6668,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3298,(R Z7651 u24 24),Z3298,Z3298⟩⟩,⟨⟨Z793,(R Z4761 u8 8),Z793,Z793⟩,⟨Z1791,(R Z5922 u104 104),Z1791,Z1791⟩,⟨(R u101 Z2740 101),Z6846,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3563,(R Z7760 u54 54),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1189 85),Z5072,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2181,(R Z6337 u54 54),Z2181,Z2181⟩,⟨(R u121 Z2975 121),Z7166,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z510 74),Z4236,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u27 Z1399 27),Z5354,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2376,(R Z6557 u54 54),Z2376,Z2376⟩,⟨Z3207,(R (R Z7435 u30 30) u99 99),Z3207,Z3207⟩⟩,⟨⟨(R u74 Z704 74),Z4580,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5774,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2590 u82 82) u116 116),Z6738,(R (R Z2590 u82 82) u116 116),(R (R Z2590 u82 82) u116 116)⟩,⟨Z3314,(R (R Z7679 u24 24) u54 54),Z3314,Z3314⟩⟩,⟨⟨Z818,(R Z4793 u8 8),Z818,Z818⟩,⟨(R u101 Z1889 101),Z5990,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2810,Z6873,Z2810,Z2810⟩,⟨Z3614,(R Z7789 u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z188,(R Z4004 u8 8),Z188,Z188⟩,⟨(R Z1249 u86 86),Z5121,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2258 108),(R (R Z6462 u24 24) u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3052,(R (R Z7334 u24 24) u99 99),Z3052,Z3052⟩⟩,⟨⟨Z582,Z4308,Z582,Z582⟩,⟨Z1447,Z5401,Z1447,Z1447⟩,⟨Z2418,(R Z6584 u99 99),Z2418,Z2418⟩,⟨Z3259,(R Z7456 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z749,Z4640,Z749,Z749⟩,⟨Z1648,Z5808,Z1648,Z1648⟩,⟨(R u52 Z2648 52),Z6778,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3353,(R (R Z7703 u30 30) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u22 (R u18 Z896 18) 22),(R Z4852 u8 8),(R u22 (R u18 Z896 18) 22),(R u22 (R u18 Z896 18) 22)⟩,⟨(R u37 Z1960 37),Z6105,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2854,(R Z7071 u30 30),Z2854,Z2854⟩,⟨Z3665,Z7835,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4084,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u74 Z1345 74),Z5163,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u108 Z2274 108),(R Z6492 u24 24),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3136 121),(R Z7359 u54 54),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4448,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨Z1536,Z5579,Z1536,Z1536⟩,⟨Z2449,(R (R Z6618 u54 54) u104 104),Z2449,Z2449⟩,⟨Z3276,(R Z7486 u54 54),Z3276,Z3276⟩⟩,⟨⟨Z768,Z4704,Z768,Z768⟩,⟨Z1712,Z5851,Z1712,Z1712⟩,⟨(R u52 Z2664 52),(R Z6824 u24 24),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3434,(R Z7732 u30 30),Z3434,Z3434⟩⟩,⟨⟨Z985,(R Z4873 u8 8),Z985,Z985⟩,⟨(R (R Z2034 u8 8) u38 38),Z6161,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z7117 u24 24),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3752,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R Z4883 u8 8),Z1032,Z1032⟩,⟨(R u121 Z2093 121),(R Z6245 u24 24),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2924 57),(R Z7123 u30 30),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z384,Z4104,Z384,Z384⟩,⟨(R u27 Z1363 27),Z5176,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2285 37),(R (R Z6500 u30 30) u99 99),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),(R Z7365 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4468,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1547 u86 86),Z5634,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R Z2460 u44 44),(R Z6623 u104 104),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3281,(R (R Z7637 u24 24) u30 30),Z3281,Z3281⟩⟩,⟨⟨Z774,Z4724,Z774,Z774⟩,⟨Z1752,Z5857,Z1752,Z1752⟩,⟨(R u52 Z2670 52),(R (R Z6830 u30 30) u99 99),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3446,(R Z7739 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R Z1173 u24 24),(R Z4900 u8 8),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u108 Z2154 108),(R Z6302 u24 24),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),(R Z7144 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z443 65),Z4180,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z5198,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2342,(R Z6530 u30 30),Z2342,Z2342⟩,⟨Z3195,Z7397,Z3195,Z3195⟩⟩,⟨⟨(R Z670 u69 69),Z4536,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1584 91),Z5749,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2519 121),Z6684,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3303,(R (R Z7658 u24 24) u99 99),Z3303,Z3303⟩⟩,⟨⟨Z804,(R Z4773 u8 8),Z804,Z804⟩,⟨(R u52 Z1824 52),Z5966,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2784,(R (R Z6853 u54 54) u99 99),Z2784,Z2784⟩,⟨Z3572,Z7768,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z1232,Z5081,Z1232,Z1232⟩,⟨(R u108 Z2197 108),Z6344,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2980 121),(R Z7296 u30 30),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4260,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1404 27),Z5376,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2381,Z6562,Z2381,Z2381⟩,⟨Z3219,(R Z7442 u30 30),Z3219,Z3219⟩⟩,⟨⟨(R u74 Z716 74),Z4596,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1632 u24 24) u30 30),Z5780,(R (R Z1632 u24 24) u30 30),(R (R Z1632 u24 24) u30 30)⟩,⟨(R u52 Z2595 52),Z6747,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3321,(R Z7687 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z823,(R Z4821 u8 8),Z823,Z823⟩,⟨(R u101 Z1895 101),(R Z5998 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2819,(R Z6882 u54 54),Z2819,Z2819⟩,⟨Z3632,(R Z7803 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z193,(R Z4024 u8 8),Z193,Z193⟩,⟨Z1254,Z5134,Z1254,Z1254⟩,⟨(R u108 Z2263 108),(R Z6472 u24 24),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),(R Z7342 u24 24),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4396,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u85 Z1481 85),Z5408,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2431,(R Z6593 u99 99),Z2431,Z2431⟩,⟨Z3265,(R Z7463 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z754,Z4660,Z754,Z754⟩,⟨Z1654,Z5815,Z1654,Z1654⟩,⟨(R u52 Z2653 52),(R Z6785 u104 104),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3376,(R (R Z7710 u30 30) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u27 Z945 27),(R Z4857 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1971 37),(R Z6125 u30 30),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2859,(R Z7079 u54 54),Z2859,Z2859⟩,⟨Z3692,(R Z7846 u54 54),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4887 u8 8),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2134,(R Z6257 u99 99),Z2134,Z2134⟩,⟨(R u121 Z2932 121),(R Z7128 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4120,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u27 Z1369 27),Z5180,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u101 Z2307 101),(R (R Z6504 u30 30) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3179 u54 54),(R Z7371 u104 104),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z639 u5 5),Z4484,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1552 u86 86),Z5677,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2465,(R Z6628 u104 104),Z2465,Z2465⟩,⟨Z3291,(R (R Z7642 u24 24) u30 30),Z3291,Z3291⟩⟩,⟨⟨Z778,(R Z4746 u8 8),Z778,Z778⟩,⟨Z1762,Z5868,Z1762,Z1762⟩,⟨Z2700,(R (R Z6836 u30 30) u54 54),Z2700,Z2700⟩,⟨Z3463,(R (R Z7745 u54 54) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1178 85),Z4942,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6313 u99 99),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2952 57),(R Z7150 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z499 74),Z4200,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1392 91),Z5283,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u38 38),(R Z6536 u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3200,(R (R Z7426 u24 24) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u6 Z680 6),Z4552,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1591 91),Z5757,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,(R Z6704 u54 54),Z2541,Z2541⟩,⟨Z3307,(R (R (R Z7664 u24 24) u54 54) u104 104),Z3307,Z3307⟩⟩,⟨⟨Z809,(R Z4781 u8 8),Z809,Z809⟩,⟨Z1831,Z5972,Z1831,Z1831⟩,⟨(R Z2801 u86 86),(R Z6858 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3579,(R (R Z7774 u99 99) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),(R Z3976 u8 8),(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨Z1236,Z5085,Z1236,Z1236⟩,⟨(R u108 Z2251 108),(R (R Z6452 u24 24) u30 30),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7301,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4280,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1424 91),Z5380,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R (R Z6569 u99 99) u104 104),Z2392,Z2392⟩,⟨Z3239,Z7447,Z3239,Z3239⟩⟩,⟨⟨Z728,Z4612,Z728,Z728⟩,⟨Z1640,Z5785,Z1640,Z1640⟩,⟨(R u52 Z2604 52),Z6769,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3337,(R (R Z7694 u30 30) u54 54),Z3337,Z3337⟩⟩,⟨⟨Z828,(R Z4831 u8 8),Z828,Z828⟩,⟨(R u101 Z1901 101),Z6008,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2837,(R Z7057 u30 30),Z2837,Z2837⟩,⟨Z3641,(R (R Z7809 u54 54) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),(R Z4040 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5153,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2267 108),(R (R Z6482 u24 24) u54 54),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3106 57),(R Z7347 u30 30),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z596,Z4412,Z596,Z596⟩,⟨(R u85 Z1493 85),Z5412,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2435,(R Z6605 u104 104),Z2435,Z2435⟩,⟨Z3269,Z7474,Z3269,Z3269⟩⟩,⟨⟨Z759,Z4676,Z759,Z759⟩,⟨Z1658,Z5834,Z1658,Z1658⟩,⟨(R u52 Z2657 52),Z6791,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3384,(R Z7721 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z970 91),(R Z4863 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1998 101),(R Z6138 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2876 52),(R Z7108 u24 24),(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R Z4892 u8 8),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6269,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2936 121),(R Z7134 u54 54),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4140,(R (R Z405 u70 70) u104 104),(R (R Z405 u70 70) u104 104)⟩,⟨(R u91 Z1379 91),Z5185,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2316 101),(R Z6513 u30 30),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3183 u30 30) u54 54),(R Z7376 u104 104),(R (R Z3183 u30 30) u54 54),(R (R Z3183 u30 30) u54 54)⟩⟩,⟨⟨(R Z644 u5 5),Z4504,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1560 27),Z5713,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2473 108),(R Z6664 u54 54),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3295,(R Z7647 u24 24),Z3295,Z3295⟩⟩,⟨⟨Z784,(R Z4755 u8 8),Z784,Z784⟩,⟨Z1786,Z5872,Z1786,Z1786⟩,⟨(R u101 Z2734 101),(R Z6840 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3495,(R Z7756 u54 54),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1186 85),Z5053,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u74 Z2162 74),Z6325,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2956 57),Z7161,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4224,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u27 Z1396 27),Z5312,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2368,Z6546,Z2368,Z2368⟩,⟨Z3204,(R Z7432 u24 24),Z3204,Z3204⟩⟩,⟨⟨Z700,Z4568,Z700,Z700⟩,⟨(R u91 Z1598 91),Z5767,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2584,Z6733,Z2584,Z2584⟩,⟨Z3311,(R (R Z7675 u24 24) u54 54),Z3311,Z3311⟩⟩,⟨⟨Z814,(R Z4789 u8 8),Z814,Z814⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z5985 u30 30),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2805 u86 86),Z6869,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3595,(R Z7785 u99 99),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z185,(R Z3996 u8 8),Z185,Z185⟩,⟨Z1246,Z5112,Z1246,Z1246⟩,⟨(R u108 Z2255 108),(R (R Z6458 u24 24) u99 99),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7306,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z560,Z4296,Z560,Z560⟩,⟨(R u91 Z1428 91),Z5388,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,(R Z6578 u99 99),Z2406,Z2406⟩,⟨Z3247,Z7452,Z3247,Z3247⟩⟩,⟨⟨Z739,Z4628,Z739,Z739⟩,⟨Z1644,Z5796,Z1644,Z1644⟩,⟨(R (R Z2644 u99 99) u116 116),Z6774,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3343,(R (R Z7699 u30 30) u99 99),Z3343,Z3343⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4842 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1939 101),Z6021,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,Z7062,Z2850,Z2850⟩,⟨Z3647,(R (R Z7816 u54 54) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z335,Z4060,Z335,Z335⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5160,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2271 108),(R Z6489 u24 24),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3118 57),(R Z7352 u30 30),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4432,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1530,Z5550,Z1530,Z1530⟩,⟨Z2443,(R Z6610 u104 104),Z2443,Z2443⟩,⟨Z3273,(R Z7480 u54 54),Z3273,Z3273⟩⟩,⟨⟨Z764,Z4692,Z764,Z764⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5848,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2661 52),(R (R Z6820 u24 24) u99 99),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3403,(R Z7726 u30 30),Z3403,Z3403⟩⟩,⟨⟨(R u91 Z979 91),(R Z4867 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2028,Z6152,Z2028,Z2028⟩,⟨Z2900,(R Z7113 u24 24),Z2900,Z2900⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1148,(R Z4896 u8 8),Z1148,Z1148⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6282 u54 54),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2942 121),(R Z7139 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4160,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1383 91),Z5189,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2325,(R (R Z6522 u30 30) u54 54),Z2325,Z2325⟩,⟨Z3188,Z7387,Z3188,Z3188⟩⟩,⟨⟨(R Z665 u69 69),Z4520,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1570 27),Z5736,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2485 u104 104),Z6670,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3299,(R (R (R Z7652 u24 24) u99 99) u104 104),Z3299,Z3299⟩⟩,⟨⟨Z796,(R Z4762 u8 8),Z796,Z796⟩,⟨Z1818,Z5930,Z1818,Z1818⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6847,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3564,Z7761,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1190 85),Z5075,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2188,(R Z6338 u54 54),Z2188,Z2188⟩,⟨(R u121 Z2976 121),(R Z7170 u54 54),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4240,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u27 Z1400 27),Z5361,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2377,(R Z6558 u54 54),Z2377,Z2377⟩,⟨Z3208,(R (R Z7436 u30 30) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z707,Z4584,Z707,Z707⟩,⟨(R (R Z1628 u24 24) u30 30),Z5775,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2591 u82 82) u116 116),(R Z6740 u104 104),(R (R Z2591 u82 82) u116 116),(R (R Z2591 u82 82) u116 116)⟩,⟨Z3315,(R Z7680 u24 24),Z3315,Z3315⟩⟩,⟨⟨Z819,(R Z4794 u8 8),Z819,Z819⟩,⟨(R u101 Z1890 101),(R Z5993 u99 99),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2811,(R Z6875 u54 54),Z2811,Z2811⟩,⟨Z3615,(R Z7790 u99 99),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z189,(R Z4008 u8 8),Z189,Z189⟩,⟨(R Z1250 u86 86),Z5123,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2259 108),(R (R Z6463 u24 24) u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u52 Z3063 52),(R (R Z7335 u24 24) u104 104),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4312,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5402,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2424,(R (R Z6589 u54 54) u99 99),Z2424,Z2424⟩,⟨Z3260,(R (R Z7458 u54 54) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z750,Z4644,Z750,Z750⟩,⟨Z1649,Z5809,Z1649,Z1649⟩,⟨(R u52 Z2649 52),(R Z6781 u24 24),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3359,(R (R Z7704 u30 30) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u22 (R u18 Z901 18) 22),(R Z4853 u8 8),(R u22 (R u18 Z901 18) 22),(R u22 (R u18 Z901 18) 22)⟩,⟨(R u37 Z1961 37),Z6109,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2855,Z7072,Z2855,Z2855⟩,⟨Z3666,Z7836,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4088,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1349 74),Z5165,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u108 Z2275 108),(R Z6494 u30 30),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3137 121),Z7360,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4452,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨Z1538,Z5582,Z1538,Z1538⟩,⟨Z2450,(R (R Z6619 u54 54) u104 104),Z2450,Z2450⟩,⟨Z3277,(R Z7487 u54 54),Z3277,Z3277⟩⟩,⟨⟨Z770,Z4708,Z770,Z770⟩,⟨Z1726,Z5853,Z1726,Z1726⟩,⟨(R u52 Z2665 52),(R (R Z6826 u24 24) u54 54),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3437,(R (R Z7733 u99 99) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z989,(R Z4874 u8 8),Z989,Z989⟩,⟨(R (R Z2035 u8 8) u38 38),Z6164,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z7118 u30 30),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3743⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33706 ok33706)
