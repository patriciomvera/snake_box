import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s25280 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 7305649328194964455450) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916741) (lf 9445732873716808532038) (lf 14295916741) (lf 14295916741)) (lf 16980598971)) (node (node (lf 11678236815) (lf 84671522357256) (lf 11678236815) (lf 11678236815)) (node (lf 1071961176731410574) (lf 140748226822176) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 105784551419033653416149022) (lf 141304224751809)) (node (node (lf 981871590655615122) (lf 84671790792716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4362575925) (lf 140748495257636) (lf 4362575925) (lf 4362575925)) (lf 130307766132963) (lf 3350935)) (node (node (lf 8191075032088930599054) (lf 9445777877827245113356) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369674949) (lf 130857722298476) (lf 15369674949) (lf 15369674949)) (lf 7315742821) (lf 3449251))) (node (node (node (lf 1351813) (lf 126454307012636) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 7231916395095520575514) (lf 128104447402149) (lf 128104447402149)) (node (lf 122060220711062) (lf 129757136912476) (lf 122060220711062) (lf 122060220711062)) (lf 141304224719085)) (node (node (lf 14295474329) (lf 8707601867903835865096) (lf 14295474329) (lf 14295474329)) (node (lf 103916265447589) (lf 122056528871456) (lf 103916265447589) (lf 103916265447589)) (lf 1144036915530088606) (lf 3227913)) (node (node (lf 85837127663781805736280076) (lf 8191093036038052151308) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898681500) (lf 108864268189756) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 9003074085041039229124) (lf 3342667)) (node (node (lf 106113677910169) (lf 6493992582353198022670) (lf 106113677910169) (lf 106113677910169)) (node (lf 14027366537) (lf 8781641067768174051376) (lf 14027366537) (lf 14027366537)) (lf 13503584176538181550126) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 9297996781644673400884) (lf 11208351879) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 8560226083593100328986) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14967070875) (lf 8707908159957497610334) (lf 14967070875) (lf 14967070875)) (lf 70927023726687)) (node (node (lf 10268893331) (lf 103363220307976) (lf 10268893331) (lf 10268893331)) (node (lf 8120705081) (lf 114360215797796) (lf 8120705081) (lf 8120705081)) (lf 123710025113761) (lf 3424537)) (node (node (lf 121508719763613) (lf 8117360102938608271372) (lf 121508719763613) (lf 121508719763613)) (node (lf 1581121) (lf 1622086) (lf 1581121) (lf 1581121)) (lf 131407143297191) (lf 3277149)) (node (node (lf 15235080355) (lf 96766553096206) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 8781641074365243818044) (lf 6376005711) (lf 6376005711)) (lf 137455329886418) (lf 138549740404776))) (node (node (node (lf 17985404941) (lf 138553901154406) (lf 17985404941) (lf 17985404941)) (node (lf 61027123601455) (lf 8117306070738196004896) (lf 61027123601455) (lf 61027123601455)) (lf 123709890977949) (lf 70927023841377)) (node (node (lf 88520954929289) (lf 9445732839631948070920) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414197357364871227) (lf 8707745998485074772004) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 15369789603) (lf 3506473)) (node (node (lf 88521357615255) (lf 8781541968785162420236) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197728417) (lf 1900648) (lf 141300197728417) (lf 141300197728417)) (lf 16712016101) (lf 3539303)) (node (node (lf 1026919682161262724) (lf 130851414065166) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839167571) (lf 8781641078763290329156) (lf 5839167571) (lf 5839167571)) (lf 1693423836756607080) (lf 123159530176596)))) (node (node (node (node (lf 1335429) (lf 86871887822876) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 96767358402586) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443416773) (lf 127557308317776) (lf 16443416773) (lf 16443416773)) (lf 16846250171)) (node (node (lf 1237139) (lf 6936696422425988169736) (lf 1237139) (lf 1237139)) (node (lf 3288719401) (lf 8560136014899087638560) (lf 3288719401) (lf 3288719401)) (lf 140202833862875) (lf 1157564759124213952)) (node (node (lf 1286173) (lf 9445426597056309575692) (lf 1286173) (lf 1286173)) (node (lf 139101174472891) (lf 9445732855025110859812) (lf 139101174472891) (lf 139101174472891)) (lf 130307497681061) (lf 3227973)) (node (node (lf 1318945) (lf 6493947546356924235790) (lf 1318945) (lf 1318945)) (node (lf 1468220762757849094) (lf 8117450194722365145136) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 15906717924) (lf 3219847))) (node (node (node (lf 1006706695) (lf 116558836432926) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 8781442897289941483546) (lf 101716705222821) (lf 101716705222821)) (node (lf 8255152219) (lf 129757271130206) (lf 8255152219) (lf 8255152219)) (lf 141304224522429)) (node (node (lf 14295670941) (lf 107761266884616) (lf 14295670941) (lf 14295670941)) (node (lf 134702859460773) (lf 140748226822176) (lf 134702859460773) (lf 134702859460773)) (lf 53332690051105) (lf 3244301)) (node (node (lf 121506840682651) (lf 107761535320076) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 127555966140476) (lf 4228243487) (lf 4228243487)) (lf 9003074085041038983332) (lf 3260753)) (node (node (lf 123705863938201) (lf 9445471634152094990350) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362498449544) (lf 8781532987974186729532) (lf 114362498449544) (lf 114362498449544)) (lf 139654017663206) (lf 126454307012636))) (node (node (node (lf 7305658333200028598407) (lf 136352327729216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288637453) (lf 129752707727386) (lf 3288637453) (lf 3288637453)) (lf 1810525) (lf 141304358985967)) (node (node (lf 10671546515) (lf 8781496930589865377800) (lf 10671546515) (lf 10671546515)) (node (lf 12953526453) (lf 127554355527716) (lf 12953526453) (lf 12953526453)) (lf 141302345474209) (lf 3195163)) (node (node (lf 121508719730829) (lf 103363488743436) (lf 121508719730829) (lf 121508719730829)) (node (lf 70922862469153) (lf 129755660517446) (lf 70922862469153) (lf 70922862469153)) (lf 1071984270166769830) (lf 3277151)) (node (node (lf 6778298403) (lf 103363622961166) (lf 6778298403) (lf 6778298403)) (node (lf 7449731143) (lf 108864805060676) (lf 7449731143) (lf 7449731143)) (lf 7852564565) (lf 1474612))) (node (node (node (lf 1278093) (lf 6051162634893771505672) (lf 1278093) (lf 1278093)) (node (lf 11142112670088899641358) (lf 8781388857392947822624) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 139103322218653) (lf 70927023611969)) (node (node (lf 101715631349897) (lf 9445804897225986129928) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001528610971) (lf 108862657576996) (lf 138001528610971) (lf 138001528610971)) (lf 1053968771944571042) (lf 3440943)) (node (node (lf 88521357582479) (lf 127552744914956) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197630113) (lf 122060555403356) (lf 141300197630113) (lf 141300197630113)) (lf 1117020816129425576) (lf 3309933)) (node (node (lf 3154452519) (lf 8707908115977032499214) (lf 3154452519) (lf 3154452519)) (node (lf 14698586323) (lf 9445777908613570691140) (lf 14698586323) (lf 14698586323)) (lf 141303956283625) (lf 1753174)))) (node (node (node (node (lf 89070240841860) (lf 102265050841116) (lf 89070240841860) (lf 89070240841860)) (node (lf 57727112224777) (lf 114359544709146) (lf 57727112224777) (lf 57727112224777)) (node (lf 1540282755446358038) (lf 8191345275000580702288) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 70926889492573)) (node (node (lf 14161207443) (lf 8560009900915381501960) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783081) (lf 8191237162221244547104) (lf 106114751783081) (lf 106114751783081)) (lf 140202833862815) (lf 3195139)) (node (node (lf 33537051025421) (lf 8117288045344570212364) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472885) (lf 108863462883376) (lf 139101174472885) (lf 139101174472885)) (lf 130307766132901) (lf 3211591)) (node (node (lf 35736342732825) (lf 6051252710184853962766) (lf 35736342732825) (lf 35736342732825)) (node (lf 126458200121478) (lf 120958090969136) (lf 126458200121478) (lf 126458200121478)) (lf 1957999) (lf 3539327))) (node (node (node (lf 4764852231) (lf 123156577386536) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160357) (lf 8117414153830718210074) (lf 128105521160357) (lf 128105521160357)) (node (lf 6107586587) (lf 130857453863016) (lf 6107586587) (lf 6107586587)) (lf 139104127525053)) (node (node (lf 954862087250788484) (lf 122054918258696) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1396149973103722518) (lf 9445723845626832846880) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 70925010313297) (lf 3162383)) (node (node (lf 103914386186381) (lf 120955675049996) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 1605700) (lf 12953575583) (lf 12953575583)) (lf 13208364209916567371814) (lf 3391829)) (node (node (lf 1008894837821505688) (lf 114358739402766) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127557309071496) (lf 120958896275516) (lf 127557309071496) (lf 127557309071496)) (lf 1144045712696983726) (lf 139648446742556))) (node (node (node (lf 145138219417609) (lf 138552693194836) (lf 145138219417609) (lf 145138219417609)) (node (lf 7315267597) (lf 8781641055673546145818) (lf 7315267597) (lf 7315267597)) (lf 68725987057693) (lf 140203773386943)) (node (node (lf 14429642887) (lf 122054918258696) (lf 14429642887) (lf 14429642887)) (node (lf 12953526441) (lf 8117360116132747804708) (lf 12953526441) (lf 12953526441)) (lf 1153045214564941984) (lf 3440927)) (node (node (lf 52229017165851) (lf 7674728317161321299980) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115691323553) (lf 120960238452816) (lf 106115691323553) (lf 106115691323553)) (lf 57731273498665) (lf 3375461)) (node (node (lf 125906229436579) (lf 107761669537806) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731087) (lf 120959433146436) (lf 7449731087) (lf 7449731087)) (lf 16712114357) (lf 136351925076026))) (node (node (node (lf 1216014782356905990) (lf 8559919828922833928200) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105015240155279) (lf 108862389141536) (lf 105015240155279) (lf 105015240155279)) (lf 1135028616763703452) (lf 14167680482238421467232)) (node (node (lf 32437673631771) (lf 78074720927756) (lf 32437673631771) (lf 32437673631771)) (node (lf 137451705688218) (lf 8191291207615796346916) (lf 137451705688218) (lf 137451705688218)) (lf 59930430971973) (lf 3359031)) (node (node (lf 122608365609119) (lf 8191345237617185357836) (lf 122608365609119) (lf 122608365609119)) (node (lf 9445602264933595480224) (lf 140752253354076) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 8255299691) (lf 3482023)) (node (node (lf 11745435815) (lf 6936696432321592819738) (lf 11745435815) (lf 11745435815)) (node (lf 14698569875) (lf 8781587036667273412678) (lf 14698569875) (lf 14698569875)) (lf 140754200461496) (lf 136354475212896)))) (node (node (node (node (lf 13221568645) (lf 8265105201110486532124) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 127553684439066) (lf 57728185999369) (lf 57728185999369)) (node (lf 122609976533143) (lf 9445732879214366670928) (lf 122609976533143) (lf 122609976533143)) (lf 141304224768237)) (node (node (lf 12147990675) (lf 6936714436824497684488) (lf 12147990675) (lf 12147990675)) (node (lf 12886352046) (lf 8560226086891635212320) (lf 12886352046) (lf 12886352046)) (lf 1144037465621479638) (lf 3514795)) (node (node (lf 51129505521677) (lf 6936714439023520940044) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671898730676) (lf 122057602613296) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 134706081079493) (lf 3162443)) (node (node (lf 10625756967207516209176) (lf 8117288046444081840142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 15638077639) (lf 130853695766576) (lf 15638077639) (lf 15638077639)) (lf 69826438291503) (lf 139648178307096))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289417) (lf 8781496940485470027802) (lf 128104984289417) (lf 128104984289417)) (node (lf 16846135515) (lf 140753461313646) (lf 16846135515) (lf 16846135515)) (lf 9445872513899808129212)) (node (node (lf 5838675991) (lf 140746616209416) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 96768029491236) (lf 1564839) (lf 1564839)) (lf 123710025212113) (lf 3326223)) (node (node (lf 12684894365) (lf 130851279847436) (lf 12684894365) (lf 12684894365)) (node (lf 17114325179) (lf 129755526299716) (lf 17114325179) (lf 17114325179)) (lf 131407277777095) (lf 3473751)) (node (node (lf 1008911880453062808) (lf 127552879132686) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 181426532859982) (lf 140750105870396) (lf 181426532859982) (lf 181426532859982)) (lf 2007251) (lf 1294366))) (node (node (node (lf 11342520453) (lf 139653010145376) (lf 11342520453) (lf 11342520453)) (node (lf 7315365901) (lf 90170691190816) (lf 7315365901) (lf 7315365901)) (lf 12839492374438441861148) (lf 1153061708313116862)) (node (node (lf 1261038684137005078) (lf 140746616209416) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16711622825) (lf 8781496945983028166692) (lf 16711622825) (lf 16711622825)) (lf 6913040483) (lf 3326241)) (node (node (lf 52228882882575) (lf 8560172032700990390284) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557171361) (lf 130855843250256) (lf 106115557171361) (lf 106115557171361)) (lf 1621361843598311464) (lf 3359079)) (node (node (lf 810740302977712260) (lf 120955809267726) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 22549241934) (lf 130855037943876) (lf 22549241934) (lf 22549241934)) (lf 16443547861) (lf 1572928))) (node (node (node (lf 96217938911367) (lf 8559928836122088685576) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458745999) (lf 122056528871456) (lf 131404458745999) (lf 131404458745999)) (lf 53332690001951) (lf 141304359002305)) (node (node (lf 102815008792731) (lf 5903651734897633214476) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 122056797306916) (lf 33539064504349) (lf 33539064504349)) (lf 64328745918533) (lf 3522871)) (node (node (lf 122606218076303) (lf 8560289126291302236172) (lf 122606218076303) (lf 122606218076303)) (node (lf 178127595274309) (lf 140752387571806) (lf 178127595274309) (lf 178127595274309)) (lf 16040943843) (lf 3473779)) (node (node (lf 15503515811) (lf 8707583863400931000346) (lf 15503515811) (lf 15503515811)) (node (lf 64327672045637) (lf 129755660517446) (lf 64327672045637) (lf 64327672045637)) (lf 8523833403) (lf 1884262))))) (node (node (node (node (node (lf 141839281831942) (lf 139654889193596) (lf 141839281831942) (lf 141839281831942)) (node (lf 1384489) (lf 90170288537626) (lf 1384489) (lf 1384489)) (node (lf 134705007206597) (lf 8781713137456840015942) (lf 134705007206597) (lf 134705007206597)) (lf 17114816747)) (node (node (lf 95668115988614) (lf 8559982879317617229832) (lf 95668115988614) (lf 95668115988614)) (node (lf 8781505959783715618958) (lf 96767761055776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 105785658228184424664121374) (lf 141303956119745)) (node (node (lf 981886983952629915) (lf 8117261023746805940236) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389140541) (lf 8191345250811324891172) (lf 8389140541) (lf 8389140541)) (lf 128108474425541) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 9445804899425009385484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358554259588) (lf 140753461313646) (lf 125358554259588) (lf 125358554259588)) (lf 1639378441399517284) (lf 3473785))) (node (node (node (lf 1613957) (lf 136349911810076) (lf 1613957) (lf 1613957)) (node (lf 97318121824393) (lf 96767358402586) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794139) (lf 130856648556636) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 12147957893) (lf 9445471630853560107016) (lf 12147957893) (lf 12147957893)) (node (lf 12685090997) (lf 127554087092256) (lf 12685090997) (lf 12685090997)) (lf 1843297) (lf 3326217)) (node (node (lf 10805813403) (lf 8781388846397831544844) (lf 10805813403) (lf 10805813403)) (node (lf 4228341807) (lf 1540156) (lf 4228341807) (lf 4228341807)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 123705863954585) (lf 6936714440123032567822) (lf 123705863954585) (lf 123705863954585)) (node (lf 15637979273) (lf 8781650074967428808752) (lf 15637979273) (lf 15637979273)) (lf 131407411994799) (lf 116558702215196))) (node (node (node (lf 13355835527) (lf 116560715481146) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123400) (lf 120956614574106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698569883) (lf 8781713150650979549278) (lf 14698569883) (lf 14698569883)) (lf 69826438225983)) (node (node (lf 10671562903) (lf 8117414143935113560072) (lf 10671562903) (lf 10671562903)) (node (lf 3825541145) (lf 1343524) (lf 3825541145) (lf 3825541145)) (lf 141302345490593) (lf 3490073)) (node (node (lf 12684861581) (lf 8560081960708442816524) (lf 12684861581) (lf 12684861581)) (node (lf 35738221944865) (lf 120959567364166) (lf 35738221944865) (lf 35738221944865)) (lf 1071984270166999238) (lf 3342685)) (node (node (lf 124255955353763) (lf 8707655914397899292686) (lf 124255955353763) (lf 124255955353763)) (node (lf 7449747535) (lf 8560289152679581302844) (lf 7449747535) (lf 7449747535)) (lf 8389599349) (lf 1425454))) (node (node (node (lf 10470137988) (lf 138555109113976) (lf 10470137988) (lf 10470137988)) (node (lf 61026184060943) (lf 8191093047033168429088) (lf 61026184060943) (lf 61026184060943)) (lf 139103053766869) (lf 70927023841345)) (node (node (lf 10805780617) (lf 8707908112678497615880) (lf 10805780617) (lf 10805780617)) (node (lf 11585104751533025091610) (lf 8781532974780047196196) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 15772475619) (lf 3375405)) (node (node (lf 88521357615247) (lf 8560226075896518934540) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115288670369) (lf 1933420) (lf 106115288670369) (lf 106115288670369)) (lf 136904835899561) (lf 3309929)) (node (node (lf 1026919682362613892) (lf 140747018862606) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 6107603027) (lf 9445723865418042146884) (lf 6107603027) (lf 6107603027)) (lf 13872528070710125199416) (lf 1736788)))) (node (node (node (node (lf 1204359) (lf 9371657643955939688476) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 103364428267546) (lf 26940786647049) (lf 26940786647049)) (node (lf 1098999269653364932) (lf 129756331606096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846119099)) (node (node (lf 1269907) (lf 7674566185375712411656) (lf 1269907) (lf 1269907)) (node (lf 35737416622121) (lf 8707709967489032486944) (lf 35737416622121) (lf 35737416622121)) (lf 123710025195679) (lf 1157564758855778496)) (node (node (lf 18143888236557) (lf 87970325725196) (lf 18143888236557) (lf 18143888236557)) (node (lf 139100906021045) (lf 8781695104366632828964) (lf 139100906021045) (lf 139100906021045)) (lf 125909316706469) (lf 3293509)) (node (node (lf 18144022470681) (lf 6936669404126758780942) (lf 18144022470681) (lf 18144022470681)) (node (lf 1468229558850871302) (lf 108863462883376) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 16913375466) (lf 3416479))) (node (node (node (lf 2617319431) (lf 123155906297886) (lf 2617319431) (lf 2617319431)) (node (lf 97318121808009) (lf 7231970438291049119770) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241869851) (lf 130856782774366) (lf 6241869851) (lf 6241869851)) (lf 139104664527069)) (node (node (lf 810733705035399300) (lf 114358336749576) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16443220149) (lf 8191345248612301635616) (lf 16443220149) (lf 16443220149)) (lf 70925010329681) (lf 3260685)) (node (node (lf 10537361549) (lf 108861046964236) (lf 10537361549) (lf 10537361549)) (node (lf 8523341871) (lf 129754989428796) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 3293521)) (node (node (lf 123708011454621) (lf 96766553096206) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476048404616) (lf 108864268189756) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 131407344877742) (lf 1277980))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (node (lf 7315267621) (lf 140747824168986) (lf 7315267621) (lf 7315267621)) (lf 51133398294557) (lf 141304358887647)) (node (node (lf 14429642899) (lf 8560226073697495678984) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 129753378816036) (lf 12416622761) (lf 12416622761)) (lf 141302345375905) (lf 3375389)) (node (node (lf 8117414157133615939724) (lf 8117414146134136815628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421873) (lf 130855172161606) (lf 106115691421873) (lf 106115691421873)) (lf 1071983720075411622) (lf 3318163)) (node (node (lf 6778331173) (lf 8117414147233648443406) (lf 6778331173) (lf 6778331173)) (node (lf 5302181903) (lf 9445624786226239815748) (lf 5302181903) (lf 5302181903)) (lf 16980582645) (lf 105565599039546))) (node (node (node (lf 10470137988) (lf 76974940848136) (lf 10470137988) (lf 10470137988)) (node (lf 11142328850567662002214) (lf 9445471644047699640352) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1135030266232520916) (lf 70926889590881)) (node (node (lf 828750302635278472) (lf 6051171644292049518604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 104466222637210) (lf 8560181053094384680996) (lf 104466222637210) (lf 104466222637210)) (lf 1876069) (lf 3457327)) (node (node (lf 122606352326807) (lf 129751768203276) (lf 122606352326807) (lf 122606352326807)) (node (lf 7121298999747529801888) (lf 127558113624156) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1925227) (lf 3211631)) (node (node (lf 6912548903) (lf 9445804900524521013262) (lf 6912548903) (lf 6912548903)) (node (lf 14295916691) (lf 9445804930211334963268) (lf 14295916691) (lf 14295916691)) (lf 141303956185273) (lf 139652339056726)))) (node (node (node (node (lf 9463472261) (lf 9150449837458353291292) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 1261594) (lf 31339370061833) (lf 31339370061833)) (node (lf 1540278906820018198) (lf 8560280156475442823248) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 70926889492541)) (node (node (lf 14161240211) (lf 8707583853505326350344) (lf 14161240211) (lf 14161240211)) (node (lf 105564995961000) (lf 108862389141536) (lf 105564995961000) (lf 105564995961000)) (lf 122610245099679) (lf 3227907)) (node (node (lf 51129237069837) (lf 8191075021639542636556) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472861) (lf 114361021104176) (lf 139101174472861) (lf 139101174472861)) (lf 134705812644037) (lf 3227975)) (node (node (lf 53328528777241) (lf 87970459942926) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027382981) (lf 122057602613296) (lf 14027382981) (lf 14027382981)) (lf 69826438324327) (lf 3277185))) (node (node (node (lf 4764917767) (lf 125355600674856) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 8191201130125690634266) (lf 128104447385737) (lf 128104447385737)) (node (lf 8255135771) (lf 140753058660456) (lf 8255135771) (lf 8255135771)) (lf 9445872513900345131228)) (node (node (lf 954862087519223940) (lf 127552476479496) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564857) (lf 8781650066171335786528) (lf 1564857) (lf 1564857)) (lf 53332555735073) (lf 3211535)) (node (node (lf 121506572230797) (lf 122055186694156) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 120959433146436) (lf 17114341567) (lf 17114341567)) (lf 13208337187768711561254) (lf 3490133)) (node (node (lf 8265006124671624773784) (lf 1163278) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 745551) (lf 122058407919676) (lf 745551) (lf 745551)) (lf 1666398940121808978) (lf 116558836432926))) (node (node (node (lf 92919001325703) (lf 139652204838996) (lf 92919001325703) (lf 92919001325703)) (node (lf 4093943821) (lf 9445723842328297963546) (lf 4093943821) (lf 4093943821)) (lf 68725718556701) (lf 1153061709118554334)) (node (node (lf 7895918115861830975622) (lf 127552476479496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 7231970443788607258660) (lf 12953526425) (lf 12953526425)) (lf 9445746397716005126304) (lf 3490079)) (node (node (lf 52229017165839) (lf 107761535320076) (lf 52229017165839) (lf 52229017165839)) (node (lf 141300197744817) (lf 122059750096976) (lf 141300197744817) (lf 141300197744817)) (lf 66527500754985) (lf 3391845)) (node (node (lf 125906229469349) (lf 8560172033800502018062) (lf 125906229469349) (lf 125906229469349)) (node (lf 1712209) (lf 122058944790596) (lf 1712209) (lf 1712209)) (lf 16980549861) (lf 138550948364346))) (node (node (node (lf 1216014783430647814) (lf 9445363544462503018504) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131404458762415) (lf 114359947362336) (lf 131404458762415) (lf 131404458762415)) (lf 1135030266232471708) (lf 14167680482238421270592)) (node (node (lf 50029859676187) (lf 8190993956846249820172) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548349) (lf 8707800041680603316260) (lf 1548349) (lf 1548349)) (lf 59930430971941) (lf 3408183)) (node (node (lf 87421577519247) (lf 8560280119092047478796) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445602264933327044768) (lf 127558247841886) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16040960235) (lf 3359091)) (node (node (lf 11342766215) (lf 87971265249306) (lf 11342766215) (lf 11342766215)) (node (lf 981902380739747986) (lf 120959567364166) (lf 981902380739747986) (lf 981902380739747986)) (lf 136905574121656) (lf 138553498501216)))) (node (node (node (node (lf 1155205) (lf 9371909845535072895004) (lf 1155205) (lf 1155205)) (node (lf 89464347826477860678582308) (lf 129752707727386) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 122060220809414) (lf 8707908152260916215888) (lf 122060220809414) (lf 122060220809414)) (lf 139105067180253)) (node (node (lf 14295670931) (lf 7674584199774221926408) (lf 14295670931) (lf 14295670931)) (node (lf 105564995961000) (lf 8707800039481580060704) (lf 105564995961000) (lf 105564995961000)) (lf 1008928926708973726) (lf 3383707)) (node (node (lf 51131384602653) (lf 7231862344203410636812) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697948) (lf 129754184122416) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 134706081079461) (lf 3195211)) (node (node (lf 88521357631641) (lf 8560009904213916385294) (lf 88521357631641) (lf 88521357631641)) (node (lf 14027382921) (lf 140749300564016) (lf 14027382921) (lf 14027382921)) (lf 13503584176538450182222) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 105564793733166) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 8117450182627737239578) (lf 128105521160329) (lf 128105521160329)) (node (lf 14832853147) (lf 8560289170271767347292) (lf 14832853147) (lf 14832853147)) (lf 9335178535360133824700)) (node (node (lf 2080563219) (lf 7231916385199915925512) (lf 2080563219) (lf 2080563219)) (node (lf 1564823) (lf 103365099356196) (lf 1564823) (lf 1564823)) (lf 141302345490653) (lf 3358995)) (node (node (lf 14832378013) (lf 140746884644876) (lf 14832378013) (lf 14832378013)) (node (lf 12819226783) (lf 130855037943876) (lf 12819226783) (lf 12819226783)) (lf 131407277777063) (lf 3490135)) (node (node (lf 1335331) (lf 129751902421006) (lf 1335331) (lf 1335331)) (node (lf 1925339) (lf 8191345264005464424508) (lf 1925339) (lf 1925339)) (lf 2056419) (lf 136350046027806))) (node (node (node (lf 11342651529) (lf 126459138850916) (lf 11342651529) (lf 11342651529)) (node (lf 1351139265865973796) (lf 6936714450018637217824) (lf 1351139265865973796) (lf 1351139265865973796)) (lf 12839492374438441811996) (lf 1148555359906676926)) (node (node (lf 1261038683667218440) (lf 8191345235418162102280) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 16711622809) (lf 107763145932836) (lf 16711622809) (lf 16711622809)) (lf 7181492323) (lf 3375401)) (node (node (lf 52231030431759) (lf 8781532961585907662860) (lf 52231030431759) (lf 52231030431759)) (node (lf 141300197728441) (lf 140751448047696) (lf 141300197728441) (lf 141300197728441)) (lf 15638257893) (lf 3408231)) (node (node (lf 1026919682362613922) (lf 122055320911886) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 184724396580942) (lf 140750642741316) (lf 184724396580942) (lf 184724396580942)) (lf 16443547829) (lf 136352327729216))) (node (node (node (lf 95668115988614) (lf 8707502788712033533960) (lf 95668115988614) (lf 95668115988614)) (node (lf 855780697969049742) (lf 127554087092256) (lf 855780697969049742) (lf 855780697969049742)) (lf 69825498701855) (lf 141304358969569)) (node (node (lf 120407194837147) (lf 84671790792716) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723570860085) (lf 127554355527716) (lf 68723570860085) (lf 68723570860085)) (lf 59930162274341) (lf 3359035)) (node (node (lf 122606218043535) (lf 8781650055176219508748) (lf 122606218043535) (lf 122606218043535)) (node (lf 21743960133) (lf 129757942218856) (lf 21743960133) (lf 21743960133)) (lf 16846282987) (lf 3506547)) (node (node (lf 11745419399) (lf 90170288537626) (lf 11745419399) (lf 11745419399)) (node (lf 1531287651155091538) (lf 130855172161606) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 17114833147) (lf 2031736))))) (node (node (node (node (node (lf 1106053) (lf 7895918118056491204636) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 8117306067439661121562) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832804037) (lf 120960238452816) (lf 14832804037) (lf 14832804037)) (lf 17114816731)) (node (node (lf 1204243) (lf 6051252706886319079432) (lf 1204243) (lf 1204243)) (node (lf 1071961176664227982) (lf 103364830920736) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 105785658228184424395685918) (lf 1157564759124410592)) (node (node (lf 981886983818403986) (lf 8191048000041778364428) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714830349899919687708) (lf 8707854084876131860516) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (lf 128108474425509) (lf 3178821)) (node (node (lf 8191210140627843104910) (lf 6051225688587089690638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 103365904662576) (lf 1630279) (lf 1630279)) (lf 139104127639781) (lf 3506553))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 8560081968405024210970) (lf 128104984289447) (lf 128104984289447)) (node (lf 6376104027) (lf 140752253354076) (lf 6376104027) (lf 6376104027)) (lf 141304224653533)) (node (node (lf 14295670937) (lf 96766150443016) (lf 14295670937) (lf 14295670937)) (node (lf 12416622757) (lf 129753110380576) (lf 12416622757) (lf 12416622757)) (lf 53332690051153) (lf 3178765)) (node (node (lf 88521223397517) (lf 96766418878476) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341791) (lf 120958896275516) (lf 4228341791) (lf 4228341791)) (lf 8707908163813707907236) (lf 3211601)) (node (node (lf 123708011454623) (lf 90169483231246) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638077577) (lf 8117450201319434911804) (lf 15638077577) (lf 15638077577)) (lf 140203773485231) (lf 123155772080156))) (node (node (node (lf 13355901063) (lf 138550948364346) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034107016) (lf 122056126218266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 16846119067) (lf 9445804944504986124382) (lf 16846119067) (lf 16846119067)) (lf 14093889002893577404478)) (node (node (lf 10268893319) (lf 8560136001704948105224) (lf 10268893319) (lf 10268893319)) (node (lf 8120639529) (lf 120957285662756) (lf 8120639529) (lf 8120639529)) (lf 141302345474257) (lf 3522841)) (node (node (lf 14832345229) (lf 7231970430594467725324) (lf 14832345229) (lf 14832345229)) (node (lf 70922862567473) (lf 122059079008326) (lf 70922862567473) (lf 70922862567473)) (lf 1071984270166999206) (lf 3162463)) (node (node (lf 1351717) (lf 8781442890692871716878) (lf 1351717) (lf 1351717)) (node (lf 5436465167) (lf 8707863105269526151228) (lf 5436465167) (lf 5436465167)) (lf 8121131109) (lf 138550143057966))) (node (node (node (lf 10470137988) (lf 139654620758136) (lf 10470137988) (lf 10470137988)) (node (lf 61026049777679) (lf 8560027928508030550048) (lf 61026049777679) (lf 61026049777679)) (lf 139103322218709) (lf 70927023808609)) (node (node (lf 12416458905) (lf 9445777875628221857800) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 9445615761434799013924) (lf 105016045559963) (lf 105016045559963)) (lf 15504007331) (lf 3440941)) (node (node (lf 105014166282395) (lf 120955675049996) (lf 105014166282395) (lf 105014166282395)) (node (lf 141300197695665) (lf 1949806) (lf 141300197695665) (lf 141300197695665)) (lf 15638241449) (lf 3195245)) (node (node (lf 1368103) (lf 8191345238716696985614) (lf 1368103) (lf 1368103)) (node (lf 5704933395) (lf 8781650085962545086532) (lf 5704933395) (lf 5704933395)) (lf 1693423836756607032) (lf 138552693194836)))) (node (node (node (node (lf 1335431) (lf 92369446043676) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 107762474844186) (lf 57727649128485) (lf 57727649128485)) (node (lf 1761367) (lf 130855843250256) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 1728659) (lf 87970057289736) (lf 1728659) (lf 1728659)) (node (lf 4362477609) (lf 107762877497376) (lf 4362477609) (lf 4362477609)) (lf 140202833862871) (lf 1157563659344150720)) (node (node (lf 33537319477275) (lf 6936696424625011425292) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021021) (lf 103365904662576) (lf 139100906021021) (lf 139100906021021)) (lf 134706081112293) (lf 3342661)) (node (node (lf 35736342749213) (lf 84671925010446) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503909063) (lf 8781541988576371720240) (lf 15503909063) (lf 15503909063)) (lf 138554371817700) (lf 3359103))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (node (lf 128104984289445) (lf 7305757414586021543962) (lf 128104984289445) (lf 128104984289445)) (node (lf 8255168603) (lf 140752387571806) (lf 8255168603) (lf 8255168603)) (lf 139104664527037)) (node (node (lf 954848893111255172) (lf 1114120) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16443154597) (lf 8560280130087163756576) (lf 16443154597) (lf 16443154597)) (lf 53332689952801) (lf 3293453)) (node (node (lf 12684861595) (lf 114358605185036) (lf 12684861595) (lf 12684861595)) (node (lf 12953575611) (lf 130854501072956) (lf 12953575611) (lf 12953575611)) (lf 61029942616135) (lf 3342673)) (node (node (lf 123708011454617) (lf 103363622961166) (lf 123708011454617) (lf 123708011454617)) (node (lf 127556637982856) (lf 8191246184813662093372) (lf 127556637982856) (lf 127556637982856)) (lf 139654017663150) (lf 136349911810076))) (node (node (node (lf 145137145552902) (lf 126458065109076) (lf 145137145552902) (lf 145137145552902)) (node (lf 4094042125) (lf 8191345245313766752282) (lf 4094042125) (lf 4094042125)) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 10671546503) (lf 8707800026287440527368) (lf 10671546503) (lf 10671546503)) (node (lf 12416622745) (lf 130852890460196) (lf 12416622745) (lf 12416622745)) (lf 1153045214564942032) (lf 3391773)) (node (node (lf 1302559) (lf 8191201122429109239820) (lf 1302559) (lf 1302559)) (node (lf 106115691421857) (lf 140750776959046) (lf 106115691421857) (lf 106115691421857)) (lf 1908841) (lf 3342687)) (node (node (lf 99517145063587) (lf 8560136005003482988558) (lf 99517145063587) (lf 99517145063587)) (node (lf 7449862223) (lf 8117504248913009967172) (lf 7449862223) (lf 7449862223)) (lf 16712114405) (lf 123157785346106))) (node (node (node (lf 1171471) (lf 7231754255613330292744) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 103364830920736) (lf 97318524477583) (lf 97318524477583)) (lf 1008927827197329564) (lf 70926889590849)) (node (node (lf 1269787) (lf 78074720927756) (lf 1269787) (lf 1269787)) (node (lf 137451705696443) (lf 8781541981979301953572) (lf 137451705696443) (lf 137451705696443)) (lf 57731139264581) (lf 3506479)) (node (node (lf 105014166282383) (lf 130851279847436) (lf 105014166282383) (lf 105014166282383)) (node (lf 9445602264933595545776) (lf 129757136912476) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 7449976939) (lf 3285391)) (node (node (lf 6912598055) (lf 6051252716781923729434) (lf 6912598055) (lf 6912598055)) (node (lf 14698602707) (lf 114362497499206) (lf 14698602707) (lf 14698602707)) (lf 140754200461544) (lf 126458870415456)))) (node (node (node (node (lf 1122437) (lf 9298023790048298139676) (lf 1122437) (lf 1122437)) (node (lf 57728186064937) (lf 120956614574106) (lf 57728186064937) (lf 57728186064937)) (node (lf 122609976631495) (lf 9445723872015111913552) (lf 122609976631495) (lf 122609976631495)) (lf 70926889361469)) (node (node (lf 10537345171) (lf 9445453616455050592264) (lf 10537345171) (lf 10537345171)) (node (lf 105564995961000) (lf 8117504229121800667168) (lf 105564995961000) (lf 105564995961000)) (lf 140202699612319) (lf 3252619)) (node (node (lf 51131384569883) (lf 8560009903114404757516) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100905971869) (lf 1441840) (lf 139100905971869) (lf 139100905971869)) (lf 134705812644005) (lf 3293511)) (node (node (lf 10625756950164884652056) (lf 6936696425724523053070) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 15637995717) (lf 127555160834096) (lf 15637995717) (lf 15637995717)) (lf 61030076833839) (lf 3309953))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222793) (lf 8560136011600552755226) (lf 101716705222793) (lf 101716705222793)) (node (lf 14967087323) (lf 130857722298476) (lf 14967087323) (lf 14967087323)) (lf 9445872513900345131196)) (node (node (lf 954862087519273092) (lf 129751499767816) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1515687) (lf 9445732852826087604256) (lf 1515687) (lf 1515687)) (lf 70925010313249) (lf 3244303)) (node (node (lf 121508719730843) (lf 127552744914956) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819325103) (lf 122058944790596) (lf 12819325103) (lf 12819325103)) (lf 131407277777123) (lf 3359063)) (node (node (lf 1008911880453079196) (lf 120955809267726) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 876623) (lf 127555966140476) (lf 876623) (lf 876623)) (lf 2056437) (lf 117658348077086))) (node (node (node (lf 10268778631) (lf 136354475212896) (lf 10268778631) (lf 10268778631)) (node (lf 7315365925) (lf 8560289133987883630618) (lf 7315365925) (lf 7315365925)) (lf 12839492374438441861204) (lf 1153061709118554302)) (node (node (lf 1253401) (lf 129751499767816) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 103365099356196) (lf 16711688377) (lf 16711688377)) (lf 1153045214564843680) (lf 3211553)) (node (node (lf 52228882915351) (lf 8117450174931155845132) (lf 52228882915351) (lf 52228882915351)) (node (lf 141300197744801) (lf 127557308317776) (lf 141300197744801) (lf 141300197744801)) (lf 66527500738601) (lf 3457381)) (node (node (lf 125905424130181) (lf 9445615749340171108366) (lf 125905424130181) (lf 125905424130181)) (node (lf 184724396580942) (lf 127556503011396) (lf 184724396580942) (lf 184724396580942)) (lf 16980549845) (lf 139650460008506))) (node (node (node (lf 1216014783430770703) (lf 78074452492296) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131403519221903) (lf 1310752) (lf 131403519221903) (lf 131403519221903)) (lf 1826911) (lf 141304359002361)) (node (node (lf 10404368998033204142098) (lf 8559928838321111941132) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362575931) (lf 8781587017975575740452) (lf 4362575931) (lf 4362575931)) (lf 64328477483077) (lf 3424567)) (node (node (lf 122606218076311) (lf 8707854071681992327180) (lf 122606218076311) (lf 122606218076311)) (node (lf 9445602263833815416992) (lf 129757271130206) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 15906726115) (lf 3391859)) (node (node (lf 15503532199) (lf 8117288053041151606810) (lf 15503532199) (lf 15503532199)) (node (lf 1744981) (lf 122059079008326) (lf 1744981) (lf 1744981)) (lf 140754200363192) (lf 139653010145376)))) (node (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 130852219371546) (lf 97318121824421) (lf 97318121824421)) (node (lf 122060220809366) (lf 122060555403356) (lf 122060220809366) (lf 122060220809366)) (lf 139105067180221)) (node (node (lf 10537345157) (lf 90169080578056) (lf 10537345157) (lf 10537345157)) (node (lf 12886352040) (lf 9445669802431304302624) (lf 12886352040) (lf 12886352040)) (lf 1144037465621479582) (lf 3178761)) (node (node (lf 51131384569869) (lf 90169349013516) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 130853695766576) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 130307497435301) (lf 3244363)) (node (node (lf 106113677910173) (lf 8707583856803861233678) (lf 106113677910173) (lf 106113677910173)) (node (lf 15637995657) (lf 8560280138883256778800) (lf 15637995657) (lf 15637995657)) (lf 13503516619794991923246) (lf 92369446043676))) (node (node (node (lf 13355786375) (lf 139649654702126) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123428) (lf 9445615755937240875034) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14967070931) (lf 9445732885811436437596) (lf 14967070931) (lf 14967070931)) (lf 9445872510601273245884)) (node (node (lf 5838659603) (lf 96766150443016) (lf 5838659603) (lf 5838659603)) (node (lf 1368215) (lf 107763145932836) (lf 1368215) (lf 1368215)) (lf 123710025212065) (lf 3391763)) (node (node (lf 103914654638221) (lf 7231916387398939181068) (lf 103914654638221) (lf 103914654638221)) (node (lf 17114325167) (lf 140750642741316) (lf 17114325167) (lf 17114325167)) (lf 128108608413863) (lf 3539287)) (node (node (lf 11208532131) (lf 130851414065166) (lf 11208532131) (lf 11208532131)) (node (lf 1917146) (lf 8560280145480326545468) (lf 1917146) (lf 1917146)) (lf 2056403) (lf 139648580960286))) (node (node (node (lf 756688309476966532) (lf 136354743648356) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433647) (lf 7674584212968361459744) (lf 1433647) (lf 1433647)) (lf 123709890978005) (lf 2105473)) (node (node (lf 10805780631) (lf 8560280116893024223240) (lf 10805780631) (lf 10805780631)) (node (lf 9150449853405299277976) (lf 8117450188125295378468) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15504023779) (lf 3408169)) (node (node (lf 86440483642843358226989070) (lf 9445615748240659480588) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 106115557105825) (lf 1802332) (lf 106115557105825) (lf 106115557105825)) (lf 128108608659625) (lf 3457383)) (node (node (lf 1026913085091496068) (lf 127552879132686) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 22549364817) (lf 8191345268403510935620) (lf 22549364817) (lf 22549364817)) (lf 16443416757) (lf 138551351017536))) (node (node (node (lf 10604372102) (lf 6051225685288554807304) (lf 10604372102) (lf 10604372102)) (node (lf 1071961176731410598) (lf 129753110380576) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 69825364418591) (lf 141304358772929)) (node (node (lf 120409073885339) (lf 6936669403027247153164) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124061) (lf 129753378816036) (lf 4094124061) (lf 4094124061)) (lf 64328208785445) (lf 3522875)) (node (node (lf 122608365592719) (lf 9445732841830971326476) (lf 122608365592719) (lf 122608365592719)) (node (lf 21744091205) (lf 130857453863016) (lf 21744091205) (lf 21744091205)) (lf 1126030764565946594) (lf 3252619)) (node (node (lf 15503581351) (lf 6936714446720102334490) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785989) (lf 140750776959046) (lf 121510330785989) (lf 121510330785989)) (lf 16980599019) (lf 2064508))))) (node (node (node (node (node (lf 1204357) (lf 8264852999531353325596) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 8191093043734633545754) (lf 26940786663433) (lf 26940786663433)) (node (lf 16443482325) (lf 122059750096976) (lf 16443482325) (lf 16443482325)) (lf 17114816699)) (node (node (lf 1234031379621265427) (lf 87970057289736) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 1450033) (lf 8117414157129253093408) (lf 1450033) (lf 1450033)) (lf 123710025195735) (lf 1157564759124410560)) (node (node (lf 981886983952621714) (lf 8559982881516640485388) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557187765) (lf 8781641061171104284708) (lf 106115557187765) (lf 106115557187765)) (lf 130307497681093) (lf 3195205)) (node (node (lf 8191210140627843072142) (lf 84671925010446) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1468229559387799623) (lf 107763951239216) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 138554371817700) (lf 3187075))) (node (node (node (lf 1105927) (lf 139648446742556) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 8707655920994969059354) (lf 128104447402121) (lf 128104447402121)) (node (lf 6241869907) (lf 127558247841886) (lf 6241869907) (lf 6241869907)) (lf 141304224653501)) (node (node (lf 12147990661) (lf 103363220307976) (lf 12147990661) (lf 12147990661)) (node (lf 12685058213) (lf 130852622024736) (lf 12685058213) (lf 12685058213)) (lf 70925010329693) (lf 3195149)) (node (node (lf 103914654638235) (lf 103363488743436) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341883) (lf 122058407919676) (lf 8523341883) (lf 8523341883)) (lf 9003056068993060733092) (lf 3244369)) (node (node (lf 106113677893785) (lf 8707601871202370748430) (lf 106113677893785) (lf 106113677893785)) (node (lf 127557309087940) (lf 8560172059089269456956) (lf 127557309087940) (lf 127557309087940)) (lf 140203773452463) (lf 125354795368476))) (node (node (node (lf 13356032135) (lf 123158187999296) (lf 13356032135) (lf 13356032135)) (node (lf 4094042149) (lf 127553684439066) (lf 4094042149) (lf 4094042149)) (lf 9224371956933029675162) (lf 14093889002893577273406)) (node (node (lf 14429659287) (lf 8707709954294892953608) (lf 14429659287) (lf 14429659287)) (node (lf 8120639513) (lf 122056797306916) (lf 8120639513) (lf 8120639513)) (lf 123709890896033) (lf 3162395)) (node (node (lf 14832607389) (lf 7305757406889440149516) (lf 14832607389) (lf 14832607389)) (node (lf 70922862567457) (lf 127556637229126) (lf 70922862567457) (lf 70922862567457)) (lf 1044962122311188646) (lf 3211615)) (node (node (lf 55528088969251) (lf 7231970431693979353102) (lf 55528088969251) (lf 55528088969251)) (node (lf 6375989319) (lf 8707908141265799938108) (lf 6375989319) (lf 6375989319)) (lf 8121131093) (lf 105565196386356))) (node (node (node (lf 1155204) (lf 139654889193596) (lf 1155204) (lf 1155204)) (node (lf 61027123585039) (lf 8707601881097975398432) (lf 61027123585039) (lf 61027123585039)) (lf 123709890928797) (lf 70927023808577)) (node (node (lf 12416393353) (lf 9445795890026731372552) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 7674737337554715590692) (lf 138001394393243) (lf 138001394393243)) (lf 15772442787) (lf 3408175)) (node (node (lf 122606352326811) (lf 122055186694156) (lf 122606352326811) (lf 122606352326811)) (node (lf 141300197695649) (lf 2097280) (lf 141300197695649) (lf 141300197695649)) (lf 16712016041) (lf 3244397)) (node (node (lf 2751782947) (lf 8707854072781503954958) (lf 2751782947) (lf 2751782947)) (node (lf 14430150867) (lf 9445732872617296904260) (lf 14430150867) (lf 14430150867)) (lf 1693419988130267192) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 95667980976156) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 108861986488346) (lf 31338833158153) (lf 31338833158153)) (node (lf 52232641372183) (lf 140751448047696) (lf 52232641372183) (lf 52232641372183)) (lf 2072701)) (node (node (lf 10403111059) (lf 8117288043145546956808) (lf 10403111059) (lf 10403111059)) (node (lf 1369129474381430824) (lf 8117450185926272122912) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 123710025162911) (lf 3162371)) (node (node (lf 51129505521691) (lf 87970325725196) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115557138589) (lf 107763951239216) (lf 106115557138589) (lf 106115557138589)) (lf 130307766132933) (lf 3162439)) (node (node (lf 53328528793629) (lf 8707556835206096961550) (lf 53328528793629) (lf 53328528793629)) (node (lf 15503777927) (lf 114361021104176) (lf 15503777927) (lf 15503777927)) (lf 16913375460) (lf 3383707))) (node (node (node (lf 2617368583) (lf 116559507521576) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 103364428267546) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376087579) (lf 129757942218856) (lf 6376087579) (lf 6376087579)) (lf 139104664395965)) (node (node (lf 954862087519273106) (lf 120955406614536) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1098981675520925860) (lf 8707854082677108604960) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 70925010329633) (lf 3326221)) (node (node (lf 14832345243) (lf 1146892) (lf 14832345243) (lf 14832345243)) (node (lf 12953575599) (lf 108864805060676) (lf 12953575599) (lf 12953575599)) (lf 61029808365639) (lf 3375445)) (node (node (lf 864779649745649816) (lf 107761669537806) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 127557309087880) (lf 114361826410556) (lf 127557309087880) (lf 127557309087880)) (lf 139654017630382) (lf 138548935098396))) (node (node (node (lf 145138219294726) (lf 136353669906516) (lf 145138219294726) (lf 145138219294726)) (node (lf 7315365937) (lf 8560280126788628873242) (lf 7315365937) (lf 7315365937)) (lf 53332555767837) (lf 140204578824415)) (node (node (lf 14429708439) (lf 120955406614536) (lf 14429708439) (lf 14429708439)) (node (lf 16711622837) (lf 96768029491236) (lf 16711622837) (lf 16711622837)) (lf 1013431976714698912) (lf 3408159)) (node (node (lf 18144022454287) (lf 8560136003903971360780) (lf 18144022454287) (lf 18144022454287)) (node (lf 141300197744829) (lf 1704016) (lf 141300197744829) (lf 141300197744829)) (lf 66527500755045) (lf 3514795)) (node (node (lf 125905424130211) (lf 8707709957593427836942) (lf 125905424130211) (lf 125905424130211)) (node (lf 6375989263) (lf 8191291225207982391364) (lf 6375989263) (lf 6375989263)) (lf 16712114389) (lf 1523770))) (node (node (node (lf 1215997190170861574) (lf 76974940848136) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 131403519221927) (lf 107762877497376) (lf 131403519221927) (lf 131403519221927)) (lf 1135030266232520860) (lf 70926620958785)) (node (node (lf 17044376608787) (lf 7231763265011608305676) (lf 17044376608787) (lf 17044376608787)) (node (lf 137451571470490) (lf 8117504231320823922724) (lf 137451571470490) (lf 137451571470490)) (lf 59930162520133) (lf 3309873)) (node (node (lf 122606352326799) (lf 140746884644876) (lf 122606352326799) (lf 122606352326799)) (node (lf 9445602264933595545760) (lf 130856648556636) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7449960547) (lf 3309935)) (node (node (lf 11342766243) (lf 87971265249306) (lf 11342766243) (lf 11342766243)) (node (lf 14430134419) (lf 8191291226307494019142) (lf 14430134419) (lf 14430134419)) (lf 1153058410180968632) (lf 1835104)))) (node (node (node (node (lf 11074084997) (lf 9371810766343270563868) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 122056126218266) (lf 57727649128457) (lf 57727649128457)) (node (lf 118211661586583) (lf 8781650092559614853200) (lf 118211661586583) (lf 118211661586583)) (lf 68726792364093)) (node (node (lf 12147957907) (lf 90169080578056) (lf 12147957907) (lf 12147957907)) (node (lf 11879694504) (lf 8191291205416773091360) (lf 11879694504) (lf 11879694504)) (lf 140202699579551) (lf 3318163)) (node (node (lf 33537319477261) (lf 90169349013516) (lf 33537319477261) (lf 33537319477261)) (node (lf 864795044787683484) (lf 120958090969136) (lf 864795044787683484) (lf 864795044787683484)) (lf 128108474179749) (lf 3342663)) (node (node (lf 10625756967207516225564) (lf 87970459942926) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 13356277897) (lf 129754184122416) (lf 13356277897) (lf 13356277897)) (lf 69826438324271) (lf 1245208))) (node (node (node (lf 9597689991) (lf 136350717116456) (lf 9597689991) (lf 9597689991)) (node (lf 128105521225897) (lf 8707709964190497603610) (lf 128105521225897) (lf 128105521225897)) (node (lf 14832853203) (lf 140753327095916) (lf 14832853203) (lf 14832853203)) (lf 9445872513900345000124)) (node (node (lf 2080579607) (lf 130851011411976) (lf 2080579607) (lf 2080579607)) (node (lf 1515671) (lf 8707908125872637149216) (lf 1515671) (lf 1515671)) (lf 70925010214945) (lf 3260687)) (node (node (lf 10805813389) (lf 129751768203276) (lf 10805813389) (lf 10805813389)) (node (lf 12819325087) (lf 127556503011396) (lf 12819325087) (lf 12819325087)) (lf 128108608643271) (lf 3408215)) (node (node (lf 1008911880453079192) (lf 122055320911886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 876635) (lf 129754989428796) (lf 876635) (lf 876635)) (lf 2007267) (lf 123155906297886))) (node (node (node (lf 10268778629) (lf 138553498501216) (lf 10268778629) (lf 10268778629)) (node (lf 7315169293) (lf 8707908122574102265882) (lf 7315169293) (lf 7315169293)) (lf 12839366271999406669852) (lf 1153061709118423230)) (node (node (lf 18143619768329) (lf 130851011411976) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416524441) (lf 8707709969688055742500) (lf 12416524441) (lf 12416524441)) (lf 1153045214430625952) (lf 3277089)) (node (node (lf 52228882915343) (lf 8191237151226128269324) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557171377) (lf 129756331606096) (lf 106115557171377) (lf 106115557171377)) (lf 1621353597059760168) (lf 3539301)) (node (node (lf 125906229436549) (lf 108861181181966) (lf 125906229436549) (lf 125906229436549)) (node (lf 184724396580942) (lf 129755526299716) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813) (lf 123158187999296))) (node (node (node (lf 9961593105864873598982) (lf 78074452492296) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131403384938639) (lf 120957017227296) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701911) (lf 141304359002337)) (node (node (lf 87421711769747) (lf 9445372553860781031436) (lf 87421711769747) (lf 87421711769747)) (node (lf 68723839311931) (lf 120957285662756) (lf 68723839311931) (lf 68723839311931)) (lf 57731139018789) (lf 3473719)) (node (node (lf 105014032031887) (lf 9445723834631716569100) (lf 105014032031887) (lf 105014032031887)) (node (lf 1613893) (lf 130856782774366) (lf 1613893) (lf 1613893)) (lf 16846266603) (lf 3424627)) (node (node (lf 11745419427) (lf 8560009910810986151962) (lf 11745419427) (lf 11745419427)) (node (lf 51132995625029) (lf 127556637229126) (lf 51132995625029) (lf 51132995625029)) (lf 8389615675) (lf 1867876)))) (node (node (node (node (lf 13221601413) (lf 9371954881531346681884) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 140747824168986) (lf 92919941079177) (lf 92919941079177)) (node (lf 118211594469526) (lf 127558113624156) (lf 118211594469526) (lf 118211594469526)) (lf 139105067049149)) (node (node (lf 12147990681) (lf 8117306057544056471560) (lf 12147990681) (lf 12147990681)) (node (lf 1482805) (lf 120957017227296) (lf 1482805) (lf 1482805)) (lf 1144037465621446814) (lf 3211529)) (node (node (lf 10478164998020239958042) (lf 8117306059743079727116) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1135011022429913244) (lf 107764756545596) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 134705543946405) (lf 3293515)) (node (node (lf 123705863954589) (lf 90169483231246) (lf 123705863954589) (lf 123705863954589)) (node (lf 15638077637) (lf 8707854091473201627184) (lf 15638077637) (lf 15638077637)) (lf 13503584176538449985582) (lf 95667980976156))) (node (node (node (lf 10134610055) (lf 102266661453876) (lf 10134610055) (lf 10134610055)) (node (lf 8560081976655523119240) (lf 108861986488346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16846151899) (lf 9445804943405474496604) (lf 16846151899) (lf 16846151899)) (lf 2089087)) (node (node (lf 5838725143) (lf 7231970428395444469768) (lf 5838725143) (lf 5838725143)) (node (lf 104465954029718) (lf 108862657576996) (lf 104465954029718) (lf 104465954029718)) (lf 141302345490641) (lf 3375385)) (node (node (lf 121506840682637) (lf 96766418878476) (lf 121506840682637) (lf 121506840682637)) (node (lf 17114325151) (lf 114362497499206) (lf 17114325151) (lf 17114325151)) (lf 131407143526599) (lf 3195229)) (node (node (lf 15235063971) (lf 140747018862606) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 8707854098070271393852) (lf 5436465223) (lf 5436465223)) (lf 1859795) (lf 1376296))) (node (node (node (lf 1155085) (lf 136354877866086) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 90170691190816) (lf 26941189316623) (lf 26941189316623)) (lf 139103322218715) (lf 70927023841401)) (node (node (lf 10268893321) (lf 9445723832432693313544) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8191237164420267802660) (lf 1531963) (lf 1531963)) (lf 15772459235) (lf 3457321)) (node (node (lf 86441664369572614550798358) (lf 108861046964236) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197728433) (lf 1818718) (lf 141300197728433) (lf 141300197728433)) (lf 15638257833) (lf 3506535)) (node (node (lf 8412526037914533249156) (lf 129751902421006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1835217) (lf 8560280149878373056580) (lf 1835217) (lf 1835217)) (lf 2039929) (lf 139650862661696))) (node (node (node (lf 11678113926) (lf 84671522357256) (lf 11678113926) (lf 11678113926)) (node (lf 1071953480082833550) (lf 130852622024736) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 105785658228184424664186958) (lf 141304224751841)) (node (node (lf 837756402579759250) (lf 7231817308207136849932) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860061) (lf 130852890460196) (lf 68723570860061) (lf 68723570860061)) (lf 107598678076773038304280612) (lf 3309885)) (node (node (lf 7010483411371519295630) (lf 8707908114877520871436) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 178127595274309) (lf 140753058660456) (lf 178127595274309) (lf 178127595274309)) (lf 1941613) (lf 3375481)) (node (node (lf 15503515783) (lf 7231862351899992031258) (lf 15503515783) (lf 15503515783)) (node (lf 14832804051) (lf 8781650087062056714310) (lf 14832804051) (lf 14832804051)) (lf 16980599003) (lf 2080894))))))
set_option maxRecDepth 524288 in
private def p25280 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee237bc71b07711bce38f83b88d7b1c641dc42b18dee0ac235dc6f30561021e35d80868d231af404340038d22000a349c69300051a3e347800298bb0f2c62e4ceb87de33aa661c2d9198532a62b18ca89b1b0fd423647498eda1d22100c5410401362e15f80e5054a02aa6c4c7070d3d361e01284031b0b147c1c14c178872305a6bec0e313ea08d41118cf51afa06ba6c1c26d057d1dbe3a5876e9b0319042cf4cf9886a12f467c4d7f84ea16aa6beccf506a20a4415f803f00f535ce0718d729af70d8c01d4d79804207726bbc1e90db500ee01c803a9aeb0d44139829a807700ec15f4d739ae602b236dc04f009a0b0c36d4d738016017265accb5043535c609f80648d471c043514d6f87b235b63928d6b8d4e01826b4c2571575359e2e986349acb13141ef4d638c2e11620f1c231057d076e0f1800903b53586020827700fd357e1f484469abb05cc15f4c17886e17025f7cbef078e0f2460b4d5b90be15a26a8c23b057d1be615887030df11b263c486c8950f003c05845e98bd21a32486c44102f2354247ec9f1121a23f4087894a93e327c40858119146127c6543811313e1356612889268d4f1e243534d5786921f626aac251176d354e1a48bb89aa334cc0804d4f9a9e25c408a89049a9f044408e8a4c9a9b058c6834d4b8c0a195a6a4c4c707bd351e26083de93eb00dc488c01500b9240e32682790b5923e647c8117021a046c48148f99222047408a88f89223244408889f49a8b18545b647db8fbe1f5c33287da9a87101c697429f853e02c26a0c4b907bd34fe0028d349a7b0f9c2e04d3b845e039c02e4d39842e31a23bac7750b6534de00681dc9a6b00340ec4d33801601f2369c74f0da51b5e20183fd1a590d96061836483331aac36b81989a6307c413e4ce7886a339a36cc7010db134be1de8d2d8af615e42e04d2b99fa0afc2f5868c9a13077c5f8c2a5057d2fbe5ff8bf1079a2fba5ffc3c307822ffa2f3c4351a12179c24e4d29827611b2693c6510939349619b8d238c020bb2032c01300c9348609280649a3f0b4c1b54d1d894e116268dc0e7057d346626583de9a2f039415f4d15806e01fa689c60905d9344625f83de8d5f1c04357476982161da236bc76d0dad343e25b8b4c9a1b1b04374473f8f121cfa37ac6f50561342e21a849c9a1310d432584bb0939341e045863c9a0b00dc03e4d0388820402680c13f00c91d8e3b1837c99ff12dc6124c238966308a279c4f315b51da63b4874b0d5a018267ec35506ce0afa67dcc1d09662a82377c74b0ddd33e60b7849a99ef1cb43a183d70766115a035c00700d533d60b4816d057d311e0f58c4699e712cc1ee4cf18e961da2677c2d701d533b61dd849a99d7032c20e4cbb867232ea674c08b00211ac602686b10f0e1a72673c4bd08dd1c8639083b899cb1c1c3924ce387ae338635787010e591a863be86a099bf16d42f847658f121d9266ec0f105c5336e15b82b302fd1e363c7878c99b30b642f74cd7885e055c07a4cd58d661c1e3c48706999f333c0304cd38ace3222668c3e7083d333e1bd86af0e021c32666c7130efa1ad2665c7450f0e1c8a37dc78f0df533262eb80b2998f14042e04413817e0f842094cc585b21b0a661c5630bdd32360f8828498c716f431b4785867a16aa36dc21b0562318c36d478382be0ac464686d08e6317ec32946998f161cc206dc69901b51b7e2e986368d331a643c245e78bf618d20c2c5e70dbe1dc43c1418183020aec0c24cc1832a32fe35387890da92ab62eb86368ebb293c4b9810b15591b063c086c08e731ce43b8875c8ee7174416785ee8d371a6c3b985b2997b13742a34cbb8c0e195a378c69b0de20ac235fc0d90562318c35f46c38b9617ba34cc6990d8532e655c8b1b04ae249265bc25916191d663ac878f0d7d32d63ac878f0db51cd63c78734850317ec32a427f84fe0ae41404cb3827606e2658c1bd040118f621d81008c7318f42da8638995f18041774cad818e32ae1f3841c9953173464245298baa18ea292c1f909ca15121bac5250b6e14a21b8c37505660dc2653c2d9194b173c2f9486585660ae412048499092218c33188649947007c03245218bb21482650c67d193f0ccc32b4c9d85ae090a64dc1371933006c032436585a60684075435386ca0d4c15f47638e16155c34bc6970ec5325e00e8066992b31ec3b3c7670e131df43844c9385a2090c648c2b906d9051600d814500c9323e16a85f4991b1e0437a4c8b803e019a644c2d90be9321e2da85bd08151bae3b886ea848b031c07541f583ea152211fc23f056a0912642c2d90be5320e16d85f2990307f463fc4dd0a8931f62e685ec892f033c24b833f083a16f432b4c7b89e20df234ac6a90d2a1c241be47418eda1d0263cc4fb06f931de108804e98eb15cc1de4c73887a1702638c5730b1131be131807298db11041de4c6b841631a6016804e98cf172c2f84c65882216cc39b878b0ee91c3e3c3870e98c71e3c3784c61865e0a1262fc25d052d31760188072813b0cfc2fd809c98b71a9462cc7870d61315e07082be8d8f1e1c3634c5587c2104204ec4910cee195a04ac095013a0042629c1f5057d07560e781d50021217e0fe854a906f217c2a8883698a307d42a24c4f83ea157c1c68546989b031c20e4c4b846e089415f4c49808a0e42623c4d90a61) (q (ReplayFast.packedGroup 6 0x195a68ec4251a393a6e0ab842f1d3601c2777c43507793bb61e183d89dd700b4774cd5d1dcf3aa43b64ee587e63a32771c60f08d53b862b5860f0b153b7e6768499067e1952213c02d084a109a73ece7d1b251b7610d86dd09fd3b76016869f0e221c94026838907ae035c256819300c2333c35484110e1217241be46c58d8a13fa3a5c3bb0b111b763a586dc9db70eec2364ed9807e0d4a6dec4bb1b791e4620487909daf3b546708eb49dab04640304ed39d660f5a768c43b02093b3e6db869c9d9b048c0b38d929bd714446f54ecb8a1e3642764c50f18e13b1e0b7807c9d8b1894264846f1d870eec2c34ec18b7e15f275fc5770aea100c1fe85c09d7b36dc3914eb7878a3adc1eb4ebb8d721cb275cc6bd0e453ade3918c591a2d3ad625983d6877335742b683b89d671a8c3964eb180061a4634886ba9d4b3a941c54eaf8c4a11aa756c51d03b53aae69181069d531c4c3934ea788561bda3c9c16f0f253a962a88c689d470f3c0a980749d4311040c34e9f8ae616b274ec4710bfa15f274dc6b90e41335666a837c9d33022415f46f39b361bca3a3c74709013a5e307858c9d2b080c14b4e939b063a460bd807c9d1f1c1c1be4e8d9c2a1622745c43f087a39da744c4e103ee070a214c031079601c21dcc7130771109e21484270712013405c837b06fa0e241c583f909b23192743cd0506763452742c17d1a093a0e13180749d030414692810098df0f446374e7f857a09f219cc6070672195273ec337020939ee27381c29cf311142218e778a0e14642e04e75829a01d2739c14f1a2d39c60fc84e5038539b601b8d830eee39b2737c2bf1cdb039c4fa4d51819e1082113c2271aa139ae2e985229cd305cc20e4e67885e39961e686bc9cb300dc72c8e5e9b0701f46c1807e9cc709dc13c82be9cc30ffc70a4e5f806e365272ec0831cb705ec0be82be9cb301f403f80e701be360e19d8d829caf0fbc20f4e55825e394e04581049ca302cc0b98e2a9a270ef468981049c9f10d42354e4d9ad61a7a725c08d1c9310541f9419581aa0652723c1d10021366615981829abb0f246cc4cb582ee3572219c08b196a364a218c43108660fec2d9c7330b6538d670a83bc996b04140bb8e348e6f07ac65a8c4688230f8420883fb0d321cda722c00d03bd1cf637c873c8f1304bc3c44e43808e0afa720c3cf02a601c271fc0310796053c0858e3d80e238ee62d80609c7318ac20384709c6f15cc6364e359a4611c2719c51d18e138c628e8d909c5f08446344e2d872e008c20280ad0166030c715c2cd01d538a6014804c9c4f13c434ac69500c138961c58ccd00e1381e2e88e069b7f005c6df4e2385a208f2710c3cf02ae01d270fc1cd0021177605585dd015938760b78d049c37358467a8d049c3313242374e1785960aba1c3c3c90a5a0e1a70ac5770aea1702709c0ab015a17741574e118716097429585aa9c1f006428e822b03ba0034071805c9c1b305c2e08e0b8aee0ef23a3c6f70e8d38262df841c9b9b0f246e64d4d8ae6353229bc1bf0a6e13a2703c2cf0be1381604683f29c07003c0ee40b58716333462e40af816a001c0574e018422374c6ffcd89009d37f628385190702305c2388dfb8b0a0ef26fcc4430b8137de3c982751ac205b40b48cf518960d8c14d4df589b207ac29885c91be71d6c3a584fe9be3161c6f7c62b182e0ef26f6c1631b5137ae1168de98042077400780ac9bcf0cd469147578e0e1a846e846c58d8a1d5a0cdc037033605b40b48de58eee01726f1c6210b81378631285869bbf196c3444ddd804a14741c14ddb8d1a1a2c2fd865a998f0ce4303865a8eab1434663471989fe1d5438c4dd999ea01f4040803f04e20afa6d6c07d007e0afa6bac3d11b59335e00b822b052e35d414e826f19ae315e0748c569baf1abc0304dd58d4a01826e6c4f71b99374e27b837c9ba331a46e7c1cb06f937361be852d0e0a1c3c1c54dcb837a0a126e4cd6b0e21371e2ea86369b8b1c3c34e4dc38a1e16226e0c01d00c536fe119805c9b7b192c24c4dbb857e36e606480cd002136de62c80709b6b18142e04db39b120df26d8c03b00b936be116829c9b5b00a46374dab8cb61a1a3cac1bf0f2906de1b481b69b53048c6c94da784720a6a6d2c27105d9368e0de80108f2310042e046fd8dfa1e426d0c0230705367e09187889b3b142c28f85c09b1700846c54d9b8ede16726ccc52d0715365e2ce876f0e29365600b822b00b9364e04581009af70d446bd491181c624426c8c023080a0e0a6c7c27500fd353629c85aa9a2f00a40384cd79af601725ffc0dd1a2d2fbe29d85688f2b141429a84e88f2709d4040478f805201ca3c5c04301051e2604580ac8f0f12743c0c60706720bb23bec26318b91dee0ab8cd7000300040384779801e02aa3bbc223046a0afa3bac04300f91dc61df8d6e8edb0efc1ec474f849e356238dc1231a991c0e5f783bf17fd1bf638186fc8d8b1c0c36247018f021c6a37ac7810de91ae638086b88def1e2437b40038f12000a39dc74f0e751cce3a787328eab1dc43aa47538f161dd2348c78b0d211d2e3c587528d9b1e2c36640878f1e021a3a2c74b0f291bfe3a586fe8e3f1db43c946938efa1a4a389c77d0e251af63c386bc8d1f1e1c347471d8f0e1d122d9c77b0b651c6e3bb85b28e331de42d943b98e3a) (ReplayFast.packedGroup 6 0x421e6728f44a10b1904841c8010fbe42063368802a0ff41ec1ec507d86ba0a7283dcce506f941e611c80170a22076c63881dd037a06fc2c7862520ef0e742a58e070ad139d673a8d92830f030c0c34129887604a42374283865e0a0a83ac63120b541ce1be907199ca3bb2837c161035d12062128480a0db18242be4ccb884a12942cb8fb71996120a7ebc0c7082e3f5a835c6570b5941a611f82dc9b3f00540718d9e8f0b1e142d4506789ba15746285065897a11b27e4c0211f91418e5ff8f3a9b1b0dec6c680609a0f04bc6835061887239da82fc02d009941761df8fa8a0b710ec09a8470a0b3049c172816501fd415e2b985aaa0ab14b42ce505381c63652828c16d044d413e383876a8ec714b43b1504d812e0042825c45f07794126625829c9ef70f047bd4bf1a0462fc2823c0291c81411669182ed0aee162a821c2171bfe31ea820c4590ad63a5a81fc3b307ad40f62e785eca077384434e503987fa11746974e9584ba3a5281bc425078e1af281ac445010236948134f8b8b5616bc19f857b0922195a766c4411d99115e22b83c10e823e2a819c2111fa940c61e28eb4a05f0f3c038502d87ce106a732c4251cc940ae01b8d8ea05306847c146fd864e17e417086fd0c89409e04580fea04b048c06e81611fb1408e0238da2a043196465d83330639407e2d283bc91fb23e447e45e3858a178a784c5cf1e11407612b8b62a0370b2480cc5d7055d405e34082d518cd405606180eaa027095c56050118b9617b2807c33d0cb1403619a82f0a0170cd42d6500982d605c46f24db79b6e0182803cebb1c41401623884eb07ea0dfa323c5f90c8d400e0a98a449c9b00a4726804ea0032c541268b228be713ac34a42cf8ba20b3c2f94fff859e17441574e11879638427fec6f50dd209aa7fccff91ff727cc0898a9e9ff3042c08c8a429fef28bc0858a849feb04447f9c11713e50bf617e8b229fe3189c2c54fef8cf212727f6cfed132e05444ed4fed82ae053c5504feb84a22d8a7f4c6310b15320e2e78c82999b33346ae474d8d721d327f3c3450c2a19ca0a4c1491b8114f629e8cb08c5f18bc2e04fe58c523f127f1c12b19313d5662c8f549eeb0f3c7ba4fe182ee022c6894fbb80861cac7dd876f076e166a7efc40d07213f7613a8ef89d733ae41ea4fdb829a03540d94fd9811636a4221863d1faf177420580ac9a6f001469b4d978792365c7d4454389ba150a7eac3c500523f4e1ec8eb3009d3f463b68eb318d137160168c691b8a35727e7c13300c93f36047816102013f2e09e80629f930a9c0ec4fc7825a24327e2c13906c20c827e1c21f037a07627e0c08901be02c27dfc22b05393ef628d85090b813eee39587230ede1c74241847f029a1034041839104ba14ac2d04fb9833e1dd27dbc4a507820f6a7dac3c307822f9276ec3bf1db93ece00781bd1b153ec626c85329d4b1c9439187270e0e1c3c3508ea506f93ebe1e183da9e430f2c7904fad8a36142460b47198ada15c438c4fab8ae63bbc6a583bc9e873d0c63d4f338a2231c2708c03118b21c3c7088072855307740ed81bf0552170207ac42b021e03d26b1c11b095210946b14f218e1e31640188f2100e210347994e01805238027d4c02d071536360848d8c9f4f033c20e4fa58a22163a6ebc1190e8711646eb87429f47024c1f94fa182de1dd27cfc6270b1d3e761ab8f9b84520a72757c43509763aba721c0451c853e66670876c9f2f1dec3524f95816e0ca40f482c30d7d3b4e01483c51da601327c9cebb07b53e46007800901612a1e0108a8703c13e3e1f083fa9f1b0bb40824f8b8e520f5a7c4cce300c13e1e0e58a668d631ac468b4f85821601827c1c2d306dd3e06063841e9eff0aec15980ea9c8b00147224f7d801e077a7bdc4ad07ad006600c83829ef30f2c7904f77878a0f5a7bac1571a2d3dce0a380ae9ee311942ea86329edf124419f86589edb05240314f6b9b3a3da601283829ec709647b14ecf80523b3c0274f6796f62c6e12c8b288c47093465b8b1a8bd3188c2f44f6582820c727b1c25315953d866d9804c8183031406080109ebf0df467283d69ebb0f140394f5b878a00a435880729eb305047abc62908e53d5639183d88ef71b1c62c83cf0ef53d4e353872507b13d462808c169deb00c477a4f4f819600427a6c53f07213d2e06480109e9300a40374f47878a01d203bc031079601da7a2c3c507b13d0e67283d89e83154c4104f3f8052013a79ec0291de93cee01080aa9e7302240554f378ab632f274cc0211d3202b279ac56d07861af26dbc0291b6e1a92242c14d081a1212799c14d09353cc621283c10ded3cbe018838a9e5b0cec13e4f2b8026019a794c64109053c9e16b82409e4b0d7414c4f23825218f2790c03107113c7e220816709353c7662b8de49e3703941b181b89e33038c00a835106ba0d8c709803b0112379278bc16300f93c560b18d049aef00a43c78071009e013419480b7051235da789c0e71e230a8c0554f0f805a0e22786cce506f53c2e089806099bf196432982b319bd3c262b38c849e0f07f42a2448d891a32842de8c4c9e0b00440fb82be9e0717f42ff83bc9e03001400681e09dff09e477ec16d01013bee34586890b963212171c5f905c53be6021807e9def02dc06c4ef5878a0f6475d80729de715cc2c54ef18bf6))) (q (ReplayFast.packedGroup 6 0x10c8a18bff1f1d1d666b08eff0b22092c025837722e204dc3ac8af917ea314c0219143056e33ac6c54759826e3e847638e9115d2002c6c546c59a022d72109cb97003606243ac83c10d8a44b42528fb718061c8c021871d04251b163ac83c108ea012c0c483771dfe35848968fb70e4a1b143838bf906f6010c8a183f51fbd44b66808c209fbf33ac09b91368eb306243ac8c031f4230a2601cc0317f230d43628eec8eb330a47d0859122d62fe2240c3c107b21c8c23a824b1a42325c896440f800a3c5a109c7751df23cb40a681fd1fbe1202103cfb70e461c3c1e08f0f1f6e1c9c35087230e1e3f4482e905f081e084c10387590a6145c601683bf0e731db439287230e4e1c1c38786a106f61ce41be516f80fa002c05582c9035d45b615280aea2d73f443b6820b1be945660a1892f16c622b48b58e1d22b22d7a8b5cd7116b945661bb8fb70e4a1c1c63c9159158545a61ba87f68ed710bc37b876aa2cf12c41ee513797fe02b27c7cceb01591d663ac80d88d8b1c9c36286a118d51b16392870706fa0dec2e487270d421c8c387802d1d4a3c3c1c5905f009e02e426c82130d8a036239cc739009d15467c791370aa11ce6787838b20be02e439c516585aa15a28b1c3a703421dd267acef90eea05b467a91619e0a07f48afcceb072107de01b915d002e07dc02e8775043e33d28aec01701d243128adc32f06d9456601b90e301c6087c11781f719ea1dd28abc32f04f9050e0a18b4ea2ab0534683515387ce313405551518ab60e42213c70f084e1af28a7c00f1e7531961fc83f718c9453619986588287050c497514b8e4a33ca8a4c4b31721050e0a18b14a28f1824177514582a210bc2415143872214e41d851418a820e426fac02d077e1c9439187271d4a1c1c38786a106f60df47d48df5009d050e0a18a74a27f022c0c1473998aa1ce42a8512d958e2b344fd83c12259091667580b3015a0b34122414382862d8c89ec24b158516ce0df84e882872d8c0a4814319e62d720a1c7250e0e0dec1be83f509d6050c2d94149829216ce1278b2287c30f842d98f8ea27722c4486887e828700740a182a7227302cc00781e09be713646f98530a26f1ccc3af512b81ce44aa2abc2030aad39fe2158f349b7f0aec73f41f79b7e0e9a04ac1f70129300e1e183bf180544d60a18062a267005406f808901593dce07382a31ee544c66728dd2a25f0ae40c15125845e087c15f4d3b825a04120bdc17b1a764492896c56d21a144ae1528f3aa253037c04480d2a24f051c2365123899e448c5525125a12a060a891c7ef224312b467d511b866a09f20bdc017006e05ec88d4d3b802e00dc69d8cb4a23f003c0ec511d854e3dca88dcd3b057d44660be911784f21e2a5f8c12f1a0e022c059817302ee2fc288ac1791a66041a889c2a70631023e061808f0c793ad62158eb522233cd439141e38442078a658c43b08e114ee29d8cb0a21f022c0968f3a8e8f10942548746a15711048554f2d8eea3cb477c510d822e065a7f0c43b1fc1395621d8e54a21700dc02183aca21309c404083310531391e0eb8e469c07001c701510784520a940ed510590be0e642a2510394f229fc73389ee93e304140498e1491f3017c47c89f0a203094c5604e91807e3a4287fc00b020d43f6153813921f70d7419050f98776162a6eccdd921ef0af487ac0411b0543ce1388080a1e3010c3ba81691b052f06021839094a32f04088811d14a12f0651c811317812eee084811713e224345dd50ef87ce102a874d0e9159943b6138816d00f5238625284b111c143ae1ae8369177143a61298b2ca1cf314c872c363046e0a72871c0e313e94386318858ea1bf2254258888ea17b18c485e8fe8956b12942588ab4a1bb016477c90db84e242547364059846a08e477c827104da1dd48158037213e0e442928058a1b3161c1dd846aa1af0f247874ea5877e00b475250d5a0f63dea869c3c121a310bc35e4a87854e2a1c0ed90cf81aa080c02850cd805a3572856c229215940fe81f8458a19712cc2568b68819303240618f3a93db298408989ec9b1300840ed81e10406003c79d80b301aa0fd40288d8906f530f625684b71879432603e81731b05431e0bc807ca18b08bc02e50c385e20cd403f50bf811604b485f50c1811642fe01082a7016537e62228df8a17b0eec23750bb86f642e667283dca16f1c947db4fe19a0e04bc7f050b59cc211c2859c56518e142c60fe8c670ad142be0b780809b2f14b46cb50ad8542076a855c08b020d42a670a858ca14f176c15750a58b6a16ec2934dad80861dd484f839098a733d46d640cd84ea15cc6bf8d8f0b5a0a5c14c8081019a0cfc1688c52a1471c9c7db50a18c82216284fc0cf057d03e618c80f9064142763138ef0a13713dc8395099852e0a6416882409e971a3c34e4ce78c6205046734d81879a360202cc0370eee01647a5509786ae0a7284ac0df13e9424e32087fea12341ec3b6508f86fa42366728fb6a1170a9c0ed4ccb876a332a7ebc0cb1fad3f660918fd89d370f3c74d50218e624082844c3bf1d69188e1798622996f094465b4f13802a3c4a6b4c2591ad140a6273906c9f870cc48144fc1802a3f027acc0171f853cbe1e58f2e8c8f0c9c3234c4789923d62171c32705c515462a88c46a0370c4480d47958af21e52661c5cd1985) (q (ReplayFast.packedGroup 6 0x7da8d7d1a5235d46c68d2837700ee46448d78059074d46be1bb83b0a35b012c1d851ab89d6422a8d4c76f0e563bb28d3c257159946968d28077045a4424872829704da314a8d2c077221243948c8822518a51d9e1be8767232d468e2129110a3430d74149518d9a922bda1eac4ab07a944b61be87050e124634896519f885e44428cec3cf0d7939fe1fa8109199d317e36d8060937b390c20c8390916f08ac69b905280ef317c03b857f04b226f445b8bb9163613c41be87090e4e3d145d78d490c7239fa8cacd7b1b2922de4de919500ee15fc1ae8139054e43ec18b8601233a13c41be87050e1a1c2462c86a30e4e22dc7a2919f05323524139863305e21754860519fa2fa467c45548b789e20a9c09c90fb0c1e0df43858cf1232e1c34351870518b20d748be88b7233f0084071822b1a6a36528cec13906ba26f48ca8c5f00ee46741be87050e1a31643518fbf22fa22ca8cec35d02720a9c18b90fb0c0200842bf84eb03b6078410e800f1e7602cc5ff8f71066e06d24dec259137a26b28cdc4c708dd26f662f9195137213c41be870b19e2008403b857f06ba04e415390fb062e183c3009197137a160c1da8f43136241f47ce82991a9208741398633057e2ffc04485dca32f15b42c1517d805238a402780d5040645f40d746b180521ac28cacc5f232d1156212845489f713ec8ca5197a32e46662bf837722d1465e12b919589e22b22888d1111dd9464e00780090165418e34f86b31aed3bd62518f7698bf26cc12b8c5f074a3bd46b4835d05320a7412e8203112e00a4027869d18b231748314ef584b208b483e8b2298bf095c4d98ef518be08e48c8c25904ae41f456a4ef59dea18a28c7c3c51e8a3aec03a4ef584b23bd44d9518b84b22c8a77ac22d073a41f414b8baf1642097477a506387322ba273fc7fd1a571844592462984ae18a44d98c5f9582095c44b85e99a5617a2314c9b30c522d3a575c33520c518a611688ad0bd3317c79e41b7a11626b203bc6290bd20da473f84cb073626cc12b8fbf053a0a6402d825d037206dc084814d15d613c41be870518b201dc55f4aeb80c21a943548c590e1231e462e8aea9cff17a48c58e7f04ae2b0412b83c51e862b2273fce7f231718a41b48fbea30300f41d3406f853a0a64101825d00dd1b6e1e880290d4a1aa462c86a100e201cc36d804c8c5334642f4862913664604278837d0e1a1a8c3828c5906d2462c26188ab0052013c101829504ba01cc1e78b52a31722ac278837d0e1a1a8c3828c5900520134713804f01aa042410181b322fb45f414a518186d22d54265829d0532080c12e88b300df00a4726804f02121a740da8c5900dd1a2662c86a11aed18a62f48629078a3d0c1b49181116518a62f4918b231e462c26485e906d209644dc89ad1e8618a41e086890c9626da8c7c259231e31ec1bd89cd07ea311a8c5c5e923161c2c386870919e21abc3938061137226d42788f4307ba0ed42288582a31f41c44de518d8e4e3bb28c5cc7b13b917a62f4918984ae2b0a8c3cdf9020d46161fa8f0d9e1a0f622f4c5e906d23efc4565183874a22b28a7c14d036932ce0718cb28bd334641b485e9229e095c8c1514f8bd239fe12b89a48bd334641b4822d0bd226cc12c9181052a2ebc137827317fe181e7e48139054e453a2f4c22d1a320da42f4825923022ebc14a825d0c0e1e3c1e88b588c0f1acc35a87070d420dec73f837c8bd317a468c86071361145628a85d703b5181e4de8eed0ada0f0c39287230d7a1a9c383806106f6112c4da45e984ae34641b485e90c0e460e56091819e7a097414a8d2b84063f52303c369045a0a5412e8f3d169d17a612c82572302267c26483690bd21e5411689ad052a05043148f65182e09bc13986890c0e0bc47e68d2aa303096468c89b1137a3bb4392870706f60fd462389aca2ff09cc32685aea2fb053412e8f488db702dc19482650db5363635387071b1901be0a6806ea2f707ec7825179887604d4237510f854e443a658c12f1961393e25c8e4e8287050c58a517782c606d28bac10b1ad90f9e894841b0b720f9c8998fc102720aba67ac03722ba005c70e8cf4a2e7094457e517184a245ae1248afca2b300dc8ae8e1a82873fac0a1513f825e243289bc11102162a2a7abc1471ead10c621584308ec713c43b1512d96a6399c50850bb811244fa7efc32d0612348a7c7c13b08e537d610b8dc48eaf06fc008442d8ae210b435e473983fa1522103c3c3040d1cde12b83bf005a42443b68f430e7213e439b85810e4a1c8c393903706f61bdc38786a107c61b8239bc7050e1a1c3c351905d18d2417c16181cb0e6d1cce39287270eae37d2370cfd120ba417c16181eb04360fec39986e09cff0fd42758a868e330504239456f8ade1c62690c2c9057d310e1e08c429a0312dc1ee4c03803a3f2a3accef903fa3cb2207c40f1a41050e0a18b4e8d8b023420544818b4e15a2109c52b0de5081e2b6859c8287050c4979159162a084c103801d2279081e10982070902084c3ac82071a42012c6018d010d8a3bb2680cc2b1f422fea601c2130eb23484025876d22e21b163918e7f0d8a29123acc20704261204680804b183a1b161bb8fa10751081e109804b03120ddc2c88eff1ac21b143ac8475078212947db8f4321761c941fa870706fa13bc10381371682) (ReplayFast.packedGroup 6 0x32c22c0cd8f01020a6c002800d007e0cc469081de86df02e4208402b80ee15fc1bb8699231200ac7b3836f0b02018434a8ccf0d5213ac1fa86a1150d1606084810b023228645b5910f1a0e05cc677852086df15fc8c4802b1ece1a6403b89b906de19a41018e4c86df04240858119076a28645b58229221e4054683402b8056462434c825900ee017c116858122120a5c14e826d0dc21a542758d3703b61eac03e82c9061e0dbc65a8d6502951b86084810b02321b84373ca0b1fc22c92370c22d053a0a9c7e4800f001a3cec1b2807c8b0308b434c82590b0219a634a84eb04b218a68458b228b0304640858109045a09a424bcb23076b422c1538fc909d6003c1be8f3b0e1a03543518e2884d308b44d68987136a06dc72a8497218100ae13488ab076a31ec38686a304d200ac2bf83771c4e042412c8baf0cd2042c80985210406014406a910f14210ed6134802b181109a6015826900ee22cc2788c7b0e121c9c7a2888721aa389c084810b227621d2134c02b0afe0ddc12c86290dc20ed43b386e704d213c463d8e2721aa1c34384810902161a8c39383dd032601441018521164e2434505452180420a9c8458fc9001e06fc29080b284d309641da87670dce0a1c13485910b021cdc3c58b468b0309643b386e70b021a5486a810902162dcc4868a188b0315fc7b382a709d61604856908b1b120874084812d1cb6018450c8b7321a61a923b3c3c50e5f3d0c5b043b580ee15fc1bb8a7b14da13c463d8f431c4e41cc848870b0e120ed41e283c1021229fc5388cf10e4e264c53c878b2232160c1ee81790c1e11442518a7708e60a9c6c4831f0a4216ec17846e180ee0a1c12e8f3d0dc21b9c13a826984d213c4713907321aa04240858b77121a2872134c26916f91b9e4d689b909e231ec7a18e270e161c241da810919e21c9c2c18d01054e183c4df835f06411b8653d899309e209d48398a7e8c5300ac314832b04ae2b242788e2721aa04240858ac7121a27ea314c2571592267c29ec3c51e8514ee09a8e030c79125e1ff84070a0a0b9c2e0402b969e00ac45643e3808214ea06bc27514fd00ae314854d050e096406b822d0056125c37083e30e6e2c8414a835f169a340429e87248dc30964143827507c61cdc5a543e3850e3bb41f18725164214f638391ab06f9125e2a68077050e125c39b8a70892f01dc1438a7107c73bb439286a700c24444383837b08960f8c1be84f90e4e1a84391870f04ae1b82015c0d7045a18a41bb80430d321b9c29e878b005614e414a91430b5e125c06783528dcf09d4015cb65070a01b42a6828700551a6603b8a7481af095c314806d0a9a01dc14380d704ea29641348acc81af18a4036854d050e035c19582690e6e0fee12b8abe84d3095c1e191111dda3b5c39287230e4e1c1c38786a106fa0dec27c83e30dc200aa06bc25904ae2aec31480430f160ddc06b8539228616bc067833f092e312c0f3c35f0529035e143854d0c5201b41c2832b234e00ae1e191111dda3b5c392872b0e461c9c35387070ede1a84030837d06f6042c27c83e301ae00ac134869907f5035e027804d01ae0fec3978699010e09a40f3868e8657095c03b8a5884d30f0c2b6875b0dce3ec4103859b065609a20c5c3c50e4a1c8c39386a718b21a840308d17031638a2334c07714e507de31f87db0cce19a43f8407780ee07dc68a807703ee00dc876826d0ece469403b81f72056095c8c891a7040601643b148b1824e06ba0fbc07706ee07dc13a8ef911620eb250fceff1ac2314a458c0771bee07da3b5cddb1df632142da865a8e33111c1de41f783ee1c64458876b170522c612c807704da09c48d38a1f16591dae1b482988e331c640fb825921d60a6238cc56d04b2095c03b825d04da09c438c876b11622d14278837d0e161dbc6c583c920a9362e50f8b20968b2ca450fcf9d18a522c62b68ac9112e365c55f476b80ee07dc38c876b0ada096412b8fa10eea058c5a284f106fa1c146c588b1079a43447328a1f1aca2852458cfa111622c9a6c5cac71cce27ea5a2cb29159222c67ce90f08ed70ddc1d5856d1f421dd40b1876b09e244b23b5cb5516e6467c50c471980ee09c413690e683ef07dc03b803721da345413687190ecf315c72f471980ee07dc68a825d1e2a40ac70e8257234e2b1c4fd856d0ed507de03b91a506ee07dc13a8ef9075918461b18c5283ef2d9438c8259235e01dc0fb856d1b1613c41be87670e161c1430786110ede1c3c458807f215e020401381631aba283c7338b44916309746c08ec7168a43344584ec79d8e009c6ae8b21168610d40a0919a9b17096403b91a51b1601fc040804102da2ca462982292341362e12c8077234a09b41388b2918a60d7485682a109d61d9c3078611064205045b5471984b246bc03b91a51f421dd477c804302da05a41368719165a43c48568c7f072233ac09c8d8a8e3301dc77c825d0eea058c7d0825903ee46942b691b109e20df43b3870b0c1e18443b78d81164e2da41ae84c70e3205040dc80a521f546c65b98a190ed70f343b58d80a35f46bc12b91b109e20df438291a70e1e225c8668abea363095c8d28ac8a35f095c8d280771f423be48d38ac7159209742b68d81209f413c63d4763957e1d8c564516384060a4a752cea50ed907de8d891a500ee0ddc8d78fbf22c6)))) (q (q (ReplayFast.packedGroup 6 0x80c79f487f9b12234a365c1c511c6306c4f48d89078a13ac74790628ac70a9c0e2802b045a076c275851106fa1c143868c590d46158c365889315360f146bb46cb845a41f22b1c22d005641f44ce406f80de26e42b1837d0d2a1c143868c590d4621fc54c86cb112121fe38686a30e0a3164084835d210e45f4465456394f62d540ba84eb06ba04e4870856300c21a9c3928f770b1e183c3138aef039639342c6c8dd096223922b1c13909d605d487088b3078a13ac57d81c9039621fc767814d0e96364a0bac02b16f502ee318858c80df01bc05d817511160df438487270e1a1a8c3828c590d2a042453983c51eee128c85e888f21be0d7c313868d053a158c2c7488f9e7e3a543c7488b86ba0a6412e813906fa1c34351870518b245f4384872711560f147bb80750946453a0bac37d0e1a1a8c3828c59005605d44498a9b0d9700a479f83c51d2a01ca0bac37d0e1a1a8c3828c59005604e41ae917d0d96233205dc37d0e121c9c5ba8695132602ec0ba89b08d970d7409c87090e4e1c34351870518b200ac7bb84a3116a38a47ed8aca8abf2bcc1e288a082eb26d40898fb7130e3b344db40bb8272021e8708fe90c6214341dd90b480df13ac5be806f010e163c870860f0c4e02ec0e58e4d00c21a9c3928175112a223c5a8888a82eb04e43d540bb80c21a9c39280bb14ba29ac5a88a60817704e41ae8aee810f00ac04383c500c21a9c59388a080df2df427581090176163c3a590e10c4e01bc0e481cb10fe022c6c9810505ca0c2414e8299044a08dc142855f0ae609bc2d48175213901be084806f14ba29ac4f6888514c20f142588d9300523ddc0a68ebc80df04241ae90e5053a0a64101825d00de228c44d889f09620f147bb81130e4621f462c8e7480df0974014806f009e128c34e86a118b21c9c3c78c5d1eee0f441e78ae715ea2bc429c8273137a09ba05dc02b14fa02ec0e581c900561b2c5ab88b508920f140014b7d89d600ac5be8b7521c226fa5bec4eb16ea264c870874b02120d7414e89b50226261c0458fcd20b2312a450d0631141021e57988cd03963932001c029010e013c34f870700060f941bd4b75805626ea577c0610d4e1c9457788a31136227c5a8c4b11eed2bbe03086a70e4a1aac3a086a90d421a9462c8e4d1c522b2c10180d5029a0a540d9825d09461e3c7bb83b308b22bba4dfc0610d4e1c94355874109d626ec2c7860f0c4e26d44d889bf096240fa593c1cb1637393445a487f90fe00a4027869f0d421c1c001872706f60f9458d8113089e3ddc5084b1b96a20f140434acb80523d24027825d22c51b2e56581cb16da2d5c45a81130052286c0278ecd0d42428c5ba411f98b21e3a05dc02b15f9021e014804f0d3e000c76781b70176047c04386ca90ff21fc08988ae8e17044c4fd432ba0c6227a134c3d1085e055c79441b780523b3c02780ef1e9505ee115817a80570cac0db8269005615fc12c8b1b2056345412e8f67165a0e6c278856d16420df41e4852d1b361c2a58dc02b065609a403b825914da2c6c1cd89ad164213c41be870d0d5e1c1462c82591c4e3b540858b25164e282a58dc269036e2c6a195c1b704d200ac1bb8259175e0cac12c81b704d22e0c6728b7c970709647a289ac96fb31ec5944b77852e0a7419783531f052d1e1ce8b40967f437459f4b45857e09bc14d8699866616b20dbc02b04d209640db83a5175d06de12c802b04d22d143928eed036e40ac59641b78d322d1439286b304b24624015823904d206dc34a839d135a2c847bb818f08512d1634c802b2312005c11c825904d21a9c3838ed500c20df41bd8109021613ac1fa910703ba380c89981bd14162c9415f843b1cf906de12c84eb1e8a06da43ac37d06f613ac1fa8de884df09bc43a4a79825a364a290c35f05390cae86e83a684d300ac134852106551d8e1af8dae8a43397c11582a7212a039c7ac82bf04e20a5a195c02b04d2095c1958d1504e20e948158acd21ba39b43b1820321290cae12b802b04d240ac566807714b200dc5608eed0e4a1a9c3838ed500c20dec562810b07ea27ec7b990c884d300ac2bf837714f21534134822b0a42389a134ca79005609a4278837d0e1a1abc3828c5904ae0cac4cf8e271daa042c562839b13f62afc593cd07029a10a253cc02b04d229c61d28b608dcf0e9453d426980564624115857f06ee422c27586e70d2a09a4290c1090a4109a6015822b1f92422c275837d0e121c9c38686af001e0a9c7ac801705e61a5476a8109021602ac789826901be3d145a88a11057e0b9472a487584e60afa373c02b231208ac84584eb06fa1c24393807713263d145394497a0620a4e6708ed4805700ac45640d798960a5a015c02b18f61c3435786a3092e21d406b8ed51c4e045c08586e7010201fc002800d004e010401f804f04060a4c0ec83311a411b9e278854d06ee1b9c138826d04ea1fdc7ce8c811b5a0eb206bc02b092e21d403b825914e2035c03f8041007e29b47ce9109057d29c612c8c7b0e0a1c3c03b90cd14f23be45384a798ada16441368a6d14e21dd47ce8cb51cb6440a43ac02b09e215348cc473784ae296224bcc7b0e1a1a8c2a6857f06ee389c084825923121a6408587370052013c10184968e6f26b4290820300a20354887898c8dc30084006803f1a1119a66838e551a4a) (q (ReplayFast.packedGroup 6 0x15cc6388ef3073632f404e85a8836b41f43734075800601d40da8109027222444cd8e4d0d2a080c27581cb211629920dac003036a01d40f38a7b06ee0d7414c81f10576008415390fd04520c5c30e8335050a0bc4812826e85770d7414c81f110ca090416b82a3037202bc87d84c70baa102c2df82850a4e31c20f3d07d14f506d6001817500eb06d40f38075021204e41b2822d065501d60f381b505760d94116807506550d962b1907d06571a5414384eb18e20cac0e58e4d110d0cae4428c5f14d10aee0f38087036a0cac101822d00ea3fec52c888705763cfc2758db280eb089403a432b83ce021c0da856320fa3fec52c888700520aec27585010a1a0df43828c591bf2364c0a6807107a231d453f42bb805231c43a58a7f1b260f440a68ecf00e2072c66a41e7836a00ac0f381090272224c7268695040613ac0e5908b14cd079e0da802b03ce0aec1018b1a83cf079c01583650656022c53e835d20b208946258bff20dd0cae0158a1b02262db215dc02b20fa224c1da8e4d1f0e1a520f3c02b1a9229f20dac1b50272264a0dac32b005626ec112899300eb0d741cc90b305320a1415d833b066a06bc0da831d062e130431680a5012e10842b2806f8e963b92001c00300de1b2c03a8bb502ea079c6044879829e03d20f3c49703ce051c60f41e790fe125c60f4075805601d45d78497176e079c084869500c213ac353858f0e4a3ddc25b8bb90c4a2ec20f3c4971762079c505810b199e1a5403083f509d61a9c3a587251dea11b20f3c43b1a0e395419b818f09d60df438487271eee128c25b887908dd063e691858e80eb08e4444818f021204b40a3869500c213ac35286a70b1e3164392862706260a5412e8c5d00ea0e745f64075878a40c47bb8075096e053c529418f969e21fc0c7869500c213ac353858f0e4a189c8188cff1eed063e43f83c5047200540858119142a226c382870918b21c9c7bb84b7031e01d412e81e71849226e045837d06f613ac1fa874b0b1e041444ac30b016522260158b628d9701bc00186cb165222245aa488f81c600548c0805c91132a8c1e2813901c60d740d781b9029a128c7bb872318b201d412e82988d9708e43658baf078a2a14374c01501c60a5c02e825d004e01cc35986a70e0e01841bd810907ea35ca365c2390d9641f453946cb84721b2c83e86e90d2a018427586a721c2163c39286271eee29dc2588a808dd308e4365907d078a042443f8a7702261ba444787251eee12c4444825d03ce2a02444c88921f2189c554488f821208e483e870706fa13ac3a5858f1112097414a89ef0612394a444c075029a364c4f9487fa1c242f427584a306fa33947bb46e98d663164383872306f6113c7bb46cb84720d96015907d154901be1b289b900de27222b1c51121150d9600183651371157e85c837c86cb005411c8365132a038c02e8d7b05390d9611c832ba0fa264a001c00306560d945d788c5139a0f1437485630d290d96195800306ca2d542af86cb078a1a5403084eb0d4a1aa43538c590d421c9481890e1111e2372365c6e91165157e1e2802b11c61b2c37481c511110d9619589b881f3443c683863106ca03e2195c00300560cac5d7855f038a0084116887f0ec60f1446386e9111335ac831487f845a00844e787638a2236bc14b81dd065e06f463882848abf000c1958baf135a0f142af87630d2a018427586a50d521a9c2c78c590d421c9444790311eee230c25b88798c4a2ee23b1c8a70dd30f140c5819307ad157e5d7802b0abe231a195c02b065608b43b1908b09d614441be87090e4e1ba434a8109076a233447384b71eed1ba6116908b09d60df438686af0a22008415381d9001a003c0158ed500c2279c084810b1f3a0a7414b80ab131e0d2c0478f04865701bc5a786cb06561ba434a806109d61a9c870858f0e4a189c8188f77096e237a374c1090232021c457432b878a062c76b81b71eee0df40c984eb00c2393487086a703960caa365c02b116a157e1e2802b03163ddc0db837d0326018472686a70396157a0c9c18f03261ac2037c02b137601bc34a89bf09d64382037c10b023226d44c390e10c623fa42868e6120b5000e0378b2900de2ebc0158003038a08b43658995151622241e29063052e06dc353825d06f601847ad83f5021203546f546cb939223041168021175e1a2428881dd037a0f1437486cb0212018443ac6a50d523164350888e8d9707145d786cb10e91ba65ff835105391b2e1e2870720c51a260158b2a8b1b18642e0400380de000c53641b78e0a1c3462c86a3111d000e0378baf135a000c45383c5005206dc1be8f610e0a1c3462c86a30f1e01c47ca8f3e8ac7018472686a70396418a0dbc4eb078a31c48748eed1faa1c8c39381cb0d11000e1e2802b050e2b5c463802900060df47b087050e1a1c2462c86a30e4e1e3c0388f3f03d20ca405b820f0dea1ba4776826a80070f140e481cb1c9a3cfc0db80030d4228dc3938ecd1f6e2f12037c06f038a0a9c2b1858d13362a6444883c520c61a9c383806106fa04242758d888b1b0a9c015813921fa0d7418b86cb0c4e18c42c6860110f236247de829d0532023410e8aea8b1b16344658c13076a222c101869f1c9a1c1c089837b14820fd4860458d82720a9c43f84eb06fa1c3438486a30e4e3ddc2c6888b876a) (ReplayFast.packedGroup 6 0x941c184eb0a16160c60b8ee2817b02f42084a5d886e4182527c6250b1d28ce02c88ac939f143c870499da1fe020a472c44102f20402470c3850751227602c889c916f00ac49743b9805a0f241dc455784223712098c13100d1086e162821a80b3155c02c8e5f006e43b44728c568fdb325c497455780b200dc1158e5f11c2037c52788b6833704ac6514059933a3cac0cd855711c243745fa819b0aae43744af819b0aae437452780591526437452e8a3e80b3066c2ab80590336155c1d08b3e87cf1a9c3928f7a80b3437402c8b2e8337238400a90dd006e43b48718d7d0eee08d40cd83e68aaf23842ab896711c2155c55088e1149e273c2ab8a611dda1c9435380610216046408b8a4d0fda28ca530c9cf0742155c4708b528fdb10147b98a648aaf29d44e78a4f14c214b423a83a1074629ac2568faf0fda1cac6c88a690d2e13ac2ab47ed88ea437481584cf14ce07d43f64a67a1ba00dc815909514ce11d426781830fda0ae42a44a6b939e0e845a74a69806e425445bc8b714cf436c03d4a65806e10140a391331b0529861d18b60949f00dc52789f501ce42546c147ed8a5a2d3c25687ec94bb45d47bd4a4f846a00dc8644a41870a0e9a51bc525038638241c84a1b89be15f42da852293f30e8459849ef872e2d024f6c5bd0c69031e063842093d33dec5e949e7963e094c55e49cf80b22cc24e6c13700c922de45b8182937f09c478248e19d222382472c22b1cbe09b4472499da0562d924cdd07118f126661a9829c91c3238468a497b9ba625a2471c3c3078225ea46fc94f021a245245bc03704e201ec198829a80b301640f3cf2b125d016668a8d0504e201640b4877721c505ee2c5858f0aea149a02cc02b16c6341468a827104da05ec68a827111be01641ef801503ce0ddc1d28d1504e2341402f902b116e238c0b98e6c91c742ec0c1814b056e030c70948b789a20d7c2908f9f0c4e32a48528daa83cf222402c83771cb2341468a82711a8242ec1ef83a503ce238c06180e7116d238e00a89f5046a384c47184670161264e0b48cf490ff21fc56448b182c622c24c7c5b918c5239e1298ac291cb00dc03d81a105352196383886491bb425473748db8aee195202cc37711ba016446d41e7828e079a471d0a72032163a470c2711cd9237e7488e6c91bb436c68a4293852642222cdc76f0b35236e11c83a6919b030c0c148cb820e040409382ec918f18c48bc462f891e107230fc61f0c5d0fee1fd8b48918b12cc61e48c1896a304245bc0371b05221e6b48886914704e41538316844b08944cc8117139522861ff808d0159220e15380211105226e2928d789127176420585bf0a4d224689b8a37022e27e2445cea10209221e7b18b2a81eb08a410e82be8003053c00080f4910b221408b811d155d22165458119177d220e1be837b09d60fd489c487f84a62ca2432c37d0ec713ac2c747338e4a3bb2386c3bf07ad1ba678281fb057d1b9e31284c921b11b6e4538253112d159614a82b50ac9021e2c790f9010e11ba213c3bf07ae0efc39287230e4e1c1c3508dd10e660df41bd84270d9717241fb856e8d7f044c3bd468986d2192c77d45f38b1e1624638829d052e15d480b8d5a8acb0acc14240f9858600a43c7807103d203e21dac08b024604121b2c8e111b612ac46f432b9d1a023403742d7847241f215dc62d1d1908de21a813b20c9089608c811d132906de30a8d1c831f3954683833721c2063a0dac3bb08e105d607191951e3103e605b83290d7d000e5b08889000603e41d2817520f2144445b89b314ea2d3c24b8b5c82eb094c4cf8175022e1a5403084eb0d4e1c946388acd1dda44020bac25314b208e4374839d07960f1457340f981f200841168763111103e60018253111226cc14380f9022e05d207cc8890006094c4d9828701f204740bac69509d631c40db889681f303e40018253231a296207cc00304a622244d980f900c21a9c8808897078a418a07cc25305e6044408e89fb158a39546838337208901d630a845a80072c8c0018a7100e9021e08485f280eb01d4143808702ea06d407c8ccf0d2a01841fa84eb0d5231c43508225150e234a112c8b31c9a072c36d8b0a81f30ddc084810b0232089401082a7046e1c34351888b110603e446e423786fa226c27590e1149d08965b581e78c6243847f490f90aea38e429341b5810e26e20bac175010f01d40da8203044a08dc44489b3115a021c79f8e4d0d3e042408581190e0e0df41bd84eb07ea1d2c2c7862d142a022c69d8d9305ca427c03741b5911226cc45680750ac60a1c0da86951c9a13ac0e58c71036f317c57f41b5810e027608c8b5c810f051c0434075800601d404e83a5165103ce04581230155027603a809d14da000c5da82030d1208b48598d47073227240da90e9114e00a46a4804f036e1a741be8bab18b21c3c2758f2f18ba1d2c2ca80291c9a013c76781b702121a7c0a6837b0dee364c079844b1461027603a809d00ea29b204ec0030056027446289cd178e351c14b8d49178609745de83cf084a1e3c0db86b306fa1bdc275856b0b11027614e836906a20a5c12e90e50d120e646a389ad013a13ac1be870518b206d43c788c0836b0f2c1e78bac813b31c42c790b1050901d60018075074a06d411186e70272038c1ae81af037205d414c833b050a))) (q (q (ReplayFast.packedGroup 6 0x9240f0422184420f8a55ac4b3156932b60fe910495e314245784c85811639f263cc43d1c9500e601c91289707033c5c140cb8196395a634c3cd1f75318e1498edc98bf180c1de4c3d9ede403c0404c1b811639f45a44c1982c61dd205ac5ad0b52097429580b4982b316c76a4b2b996e2caa000c72500021c8a609d13107b1304627b855e832b14040ca4af1837e14fc5784c0f8c4a43e43644c098da2057a5f8c20b1e7d2fb61ec8eb31c51035e6c7803f04ea442406b4bc78d421c246e78f3e978b363c6b08ed8978716fc2914bbf8f0a09ea5ddcc75176b16a43c28d4a976331f481e8da0975b0f447414b83891e32aa5bec24b12392c16124825116092126575827c8fbb420c42487dd0cce4202148c29105a2456a5bdc43b025e11b22d1c5a303fa2aba58dc4451635225644a905a8d93189470c40018d9231640004b758972449a11bc405046d13e6863817909f22db6020911b01011b5e36b8eee96d7189c7794b5789160f7a041c03701052d560fc84e50a8d22560a3808b112a39525a8c05900052d26045912b002e00ec5a480df1b460afa5a4c08b190e1774887840b07d23e32586c8271046199440e41e184a62c32062c021054e0782061c0c3018a01f259fcb3f184a129460747dd8cbe1f725a1c1f70fe92cfe25384ab18092bce6168c0709623072578c57509d12bae03f833b00f92b5e3128ef2959700a481745cf8b9e17c24ffcee720b927a61e2878e937f08b428881da933704f4034494d8ae63bba486c23d00b921d602c8142824b049403247cb8a1e161a3e3c0fb02951d9621a847085f71f1c3e582fb0fb9064e1e2818b0eca0f5c0c980608ecb0f1443a47158e0e1a8c6e843e787ce01822c1c01b00cd13e6220911489df02b416680b288633a34315858e832b14347064105820a2d3c2a1895f0786016476b819516860f0c2b684051b2213ac1ec82570e4a1a9c3b280610b06042c3078cb10e5228020cac02b165d04164978195020a2d3c21884ef08ea0f0c2c88ed707b2095c39286a700c204240858bbb121a26fc50244ef878615b42028d91086a13ac1ec87250d4e1d942c1860f08e204240304431878615fc2c88ed7005610c438a8a3b22ea0f62218c02b078644fc27783d8832b04145a7899b09f2065402c89e912ca10c4480419580b227a42c88ad71f5e1cb436c80230086022c0088525072206544a6812d048a10047348774929b2b5c7d787250e7e27fc4908255129927fe4ff8255129129fe108805093ff247c6b18918832b010c011808b002215fc3ab8195080210242e0841d088a033c1de9029020d0656011819493d3008c2028a7f0ada2b5c7d787231202399c4b3499b8b2213e401180430786016476b899b22423ebc39286a700c2042c4f483910a4a00440458a1493d304240118059048a100454d499b8b22008c1e1840515e229fc1ec872504b21a9c030810b145d13e602c83b089df1c94353806102162832082c395020910c61e18eb4820b2d3c08284310afe164427c871512a62bac2778fae8e2b3f1c0bc90ab15e61e2c2dd8da489f3254c89f83c309de0f62218cb4f020a3bb427c895315961cb436c87250e0e0dec4cd83f5123a10c44808021032b022c8118775011600840a68cb5054a02cc0588109032913e677689530e4a1c1c1bd899b07ea24740108bf109df2404218c7250e0e0df427c84ef06f61c8c2188f34820b04141e18ed700562f444f48fc700563bb439286a700c2095c085871513fd27a601583c31dae2f4489f8eed0e4a1a9c0308117021628aa082c3c31dae00ac59f89e90e4a1a9c030825702162ccc55e810514192cfe01589e90e4a1a9c0308117163d2c9e3528ed4937f010c5858fc90a4a0e445858fc9054e016420c8415137e367421f83811f223c0c1de80eb0c120d5c8894b0b808608741148b0a8c3f10146c88147086a392c1de847109be187a578c023008610146c88147048a0e442928af09637022c1738d3a8e2b051c021822d21160a9c38a850507fe187c19083571d25041688790bf195a0412585ce5b00f92bd602190c695e711040bc90ab20da0ef2578cc7f1902004415c90bb0f152bbe57383bc95d712cc4b24ae7883a16f47604ad7895a259a565c4b3095a25c2564ccab08e12abe2718544953710740678774953330542548c18820b010c1c8855b02091de63508778950310042048e8c94ff022c683812f1ca21e222a1c3c914e914ee70a8dc28a0714347a841f583ea150c29281dc87930f24645853a879329fc1e48b4f125e3b5c29d85030a1e36445ae450387922d3c4978ed70a76140c5408a7115173084543c25715ed2a066108a7384b22ec2281cb4f125e14ec6c8851714e616442814a7394e63bb439286a700c2045c12b8bb694e72bf412c8ad48e2b008411682a714e5166e2cd871494ff0e1402c83ae8a27051c6fe8d908a07051c2028d910a06144c60b8e9d077929ce059800f1f911de61538021005a31a4026820301aa1de47e44a71845a145c84547299b22145c1d7471f8e3e1ca2535c01b2269158e1168562937f008488381dd1a6e380c0de89bf1cb917ce11685110be529a679890b694cf01644594a6580b222ba29dc05911c1041621d822d1c06076c09a853b020a09b418382948a7742b465a853a893711040bc849a94c318c443244119b0e) (ReplayFast.packedGroup 6 0x11d4063821c81e311e41668185013e0ae41b581a7034206b419680a508e6409c3fe821b0f9e0bfc51880f10f710c961928cdc88f30b340c2809f05720dac0d387aa88ef153402d8c9c88db2e146ac8bb6871f0a243ce41fb8ac20b3a04fc1fb013e1eaa0fdcd2106620cb4084902703f606b42368d21021201947bf41fb82123484198832d03f6409c1c7846d88da11dc0868111121511de7f988fa88db3fdc4934451a1962a7a1c7c1091931086e08487e50f5d07ee19682fd03f6348419883550436381c0849027014a0e3c23b846d08a211e47818aac88f304243e987af01e2290a228c45108f20bfc3e8866b184911e62288bb9146219ac07887d088ef381c3e687f10fea127421f8aad0fe60bfc40f438f8212409c23b8c9b071d11de10e8c4d0b7216f431b84770f9a1f843db87f301e2114c17f8a3088ef11b423d87d5100603c417f8a2e88db1ecc3dd87bd089e1994612421d88fa08743de84770f690e3e6a78bb28437042405282cd08e6175c80c821b037e11b210dc0a50102038c10d8d28855f259c0888a44843b11e423d87ea84370b3408480a508e640642eb8edb0bfe10dc60b8da50c6a3ef4274838f009107ee1978d2083e706841988182839b2cfc5794185859a061405290a71b423ffc04f8c99043a07341b4835301d6016c02a81f30ad207e46d241f3966e2d4449a4047808e45020e6cfc3059a061415785b9014a429c6d0901b013e32640fd821d039a086c03685df0b6e07cc1a88f7f10360e941ce8f810f4a1d9626a876509ad206e5f48b51130107ce0fd809f030a3ffc80d81cd0bbe16dc10d806d1f860b3415785b9014a429c6d080970146326410e8f831a4206b407187a503e6206c6be85688f4b1e9424f897d00062f9a2efc2cd030a0abc2da80a5214e36847ff833305fa19547c1883318962fba2dbc8250cbe209a10dc1cd1f860b340c282af0b6e16e405290a71b42406c7ff809f193207ec10e881d05fa34841a88f7f00b2016c10d85df074a0e7483b8b0d09aa3e045a283bb094120767e182b900f63e0c0d685df103a19ac41245df93aa000c47b41cd830a3ffc4e94185812e028c166818503a2004402a89f701d5061651a85df038a028c04f81fb043a0a1c05282cd15120734445832f030907360e68da49513015469b80eb06a203d251ac2ad01460b344e982cf0ac2159c2f8823906a5274e04f81fb0f59086e02c88f516a2274a0fdc1fb065a395410d41fb821221740fd821d11be27de1a880a3012e07be1668d2103de45ec14b485d8146018a11cc1bd03b907ee166823913ee429c0e88297065e07ec690423982120cb405282cd045a339411c8819014611cc031885d189527de4fb85691ffe35e470381bd06a51e8e69088050ad1086e084832d059a025c64c885d146a34820c2c79d0f461e7c3d681e904360b142e38184946b409c0d090f51b591f9e7de874a88fb1fd43f3847d0f6d27de6b18296920f17c480b868308e5237e4fb88df120d27de5448a35022e27da544c11102162a2210ec54d059e08726d6c33116ed1fe602a881887e70fcc30685c085fb0ccc690421d85fa087414b42fd85fa08746b187bf0aa61fe26b1c32f03fa348217ec32d05fa1f425bbc80b02fd21761988351204e23f217ec09f05fa1eb240cc1ad01d5087640c81d30fee206442e821d16ee0d446704b7790ba20641158e2a90bb2064010881909d607740de885d16ed11b660b846c911707740de8d2090bb0d442758807106f20146904833835a038c40dc3df0761206640c881a903f197c5dc481b859a153440d805b0481206e16682af0b6e3ffc853854d100e151c1c78e711b492066166809701463ffc8538d7d100a201a405c88b01fd20160fc8804900f20cc41b885c900b07fc6d2432d813e0cb23f2c45308a21f820fdc1fb1b490cb61968d628f4b1e943f2881908fa207a3f2c47b08f2206a3d2c807100a11dc405426d808201f203dc04104da01ea226c7af0f4a11343d147af8f5e1f9422787f283e70e3420f41ef859a0afc0f981ef1b4b028c8264d7d83e635f26d1cf070721366e3b68ea91ef133b608987708b4b0eec2508ced0b4a0cf425f86549b2f15ec1de4d9398f23daa67ac03119ea35726c5c7851de102d601883cb016936262f68c7d0b96161a0ccced5023206626c1c153175935f60f78010931b180c329446f886a18947578e7f08dd262608989888c431dd403e803f084116367f689f320062632280c5011c2a1884286c50d0b1d14062c4858b0a1a14042c64d7b828a2d726b9ca6b164513ce2798bd489c313840e14d6b8b7e16ec2234d69896a12bc60e4a558d06134238cc1c30b7e16ec273871890b716fc2db840a906b054c0a78a549067216c419854f1069216e2aa855310b5358e17582ed011611146894d5b82ae3b3a6a2ce8b1c6934ee745874a80030f1400090308f0f11048558a790f0d34ae07c804c9a4b37247974d1d8b5a16a40fe85469a1310d46c8840516ea393c1de85d31e06161431a4cc182163302466cf7f119933063bd86a51f0905460a8810b19823e1267fc33106d933d67548f4499e33c2c0898f9699cb0b2c80c4ce185960afa420c55b18fd184e3098d2b176d184e3098d4486070bd418183011081335615a82bd01d52cae7208ebb1ef5188e105821715f50f8e3118b2a83c3)) (q (ReplayFast.packedGroup 6 0x11b61318b3a865b11b41f1824f124903c619680f08bc7401c7db45e1982e31d22efc50318e9174631382a71f890556318815487e736441f98d9c869f10e4781847082ab3fa41a781548b8f0a9c8c980c48b87215442b866d108d166e2cd86c88b6f31f481e83828b37140c762459982d241422c0c641079a14b42cd90cc8ac32974761455f84ea0a622a9c023080a2252291c2c905a2077a272c2b90566090a24fc4eb0abd124e2498fa6893b15cc6c4448d8e7e1bdc7708458890f10948ce4457894a109422b447d873217ca23dc0f5053511e6353914a88ef120c12e863f0b5911ce75f8de088df37b40b181232069114e4a4824915a911362148ebb0ed9015e02b890a87df0fbc1c843f3811a0fca201c41507210fce0108147054e0ffc059438f887a0ef21a7c3bb1c7239821a5c8650e490c9e25d846e864b00a45e386b51eb90c8e1e782630c82168218acaeb03050c460149042861f36cc79f43078ae63fa217fc40320710bf60c1833f0b5e0b8e2d684e30a8d0b86016903b009d0b16011838318f2016a110c275044208b42c042af8cea3bc2155c2d50bdd0aa619d8dba840f0c5455640d181a23d3a0f9c98d0e62162a0f7c0ad01620a9c0a541e58ada0f4439041cb9c221a920d3c52b040d068621284a50e8505be085814f0f35028e25e816f1a15027e13e808080b714646a2403b80760b3402980ea80ab1fc43f9865f0fe9014e04f830f10ba027c1ae805b00a60c3c18880a5054e015202dc053034100ee071809f054e0294029809f00763d5c02d835f061e0c4402a4097839629da02dc09f061e019201dc09f054e00ea02ac1a7043900ee166803b012e016c05181e500aa0a5c744801083cb0dcc15c805503c905ee0bd837483cb138400841b5865a24ba029c053035a029401d85db013e0c3c18882cd054e20640da8765074a0e841ba41b5a1f2162c23884d7074a0e8426f852682ab06d47f4405382aa014c33e865d014a07bc04f830706220bcc15481e50efe1bec3c681f308a6219c157884483e7214c42185f905c6191c19280ed08ea07cc41442a990c6114c42741e582aa014c04f80a506220b340f282ab08a60aa441742ab855220e20f2c09f062202940f2815500a60d3c32e85e30aa60aac229883710990aae04f834f0cba029418882ab10a107962e385c310a1055633e809f069e1974187830705e620444138155101e1bf42cc88371041055604f82f3061e19741af834f06220c1c0f7867d1022208c41388250bee05543bf85c31ac6079440681f108ee17820f2cf410bc5055619386fb0f1a0b8417186470c8a203c07684750b2207cc13e880903ca07c40aa880d058a1bc2170c32305c10abe04f831105e617e419282e30c8e03b423a81f310590aae04f83110b8e178c2a9883710c10aa602d881880a7027c1af81ad061e0b3407582a700a6019410e4053813e19f41a781ad014a0c3c18882cd036a12ec0758fe9013e0c4418781b5054e025c051803b0bb60b3417f8c1700a6148a10ec93104372c5c1248ac483f7181463941ef83f600ee052803a82a3005c10d40f196fa32e202bc73714f900ee01d80f1013e0c3c18882cd00ae17442f8835f0d06028c153821c821f0f145f64057821e00ec04f830f03de0544154805700c6259401d80f1013e0a9c54542a9807603c404f830f059a03ac05182a706ba018c5688b9f04ae25020f7c0f1013e0b3440c80571e56025c1538cb9069607ba0a8c09f061e0c440d3410f807603c404f830f0622043c0d680a3054e018c0d38150821f0a1c087803b01e2027c1878311059a03ac1b980a3054e016c197806302a20aa4155838f0f3d0aae22987e285531f0414487c482a32c140a8410f813e0b341b080eb00b60154087421d962a018c19681a702a325d4125891e821f027c18782cd06c2028c03182a7012e0d3c01d83070f4620dc4038f0515f601fc405810e8077027c187830706220b340d080a5036a0abc01d8151086e10e421a8c4d1942028c04b82ab120e016c3fc85690022139410e4151813e0c44052830f08e1014e04f82ab012e028c1838311059a0bfc1ce80c707e500ee04b81a1013e0c3c188803b00a612e462683ed1591014e166809f014a00ec15380a305520b3c157801901e2014c0a882fd100e0e341d342fd95f632e4196824b12fd014e166809f06220c3c0d081ad014a00ec0518307055612341578019036a0d7c1a584d505fe121c30685c118f20e9a01dc1a1014a027c187831100a60ccc33e803b0972352c238403b80a60ccc15782fd014a0064166803b074e20141c84053813e0aac029415180263db2029c09f06220c3c0d081ad014a0abc0da84a301e20c1c16680d5043a014c0518e55028a241c15483bd086a01540a8432da2e232e20a8c01109ca201c57d893504ae295c6208151156d0bfe690803b03820042154cd7d1a420d2c11e40538b7616fc00b805305510abe0d081ad1c55087660b83f28437087c11c41a1813e0c3c18880a508e5014e00b80531c3d043e08781a08397042c521410f8eba291c08781131229069e10d844c83431e740e587a6830b2aac4b8810b149903c604f83110b1d027e1668185013e0cb423c80f12032028c04b82b906d606840d381bd06da19e40d680111c860874157849f083e0fb424e42afa04e32641578bb2843b) (ReplayFast.packedGroup 6 0x2f605c80bf00060efc1e981ed05260f241f0802d0a62318c08d83890e0e12b41bd837d1ba213f40e480bd0d390f8605c83d3017e000c0f683c9052600ac5a88253116622bc45a85350e2a23220f6ca7503263e6412980bf00c2042405c8003005607b4591835d16ba109c78584a322ee284a0f6c02b16461c545b14193817202fc5a888ac817f2b0c5b083e109fe2cc405f80b9032620a205fc3bf16ba20a41ec80bf03d913fe1f080b90a5e2d741498a7504a62c8c1ae84ff053914be51989b289ff080c7e843e196c20f8453a80b904ae13fc0c98b3116c6273c1d186da89ff095c27f852f1d922d8a297c53517ad13fe05c83e104ae14bc1e9880909fd14be29a828707a63b2c2a18bd889ff095c4ef43e196c240741f089cf08e7094c59143e181720f4c1c2881f04a622a416b8b2281f3316407c423b8a1e11ca0f5c253135902e658a836f049208ec05c86e704a207ac44b423b81721b9c2c183e1049213fc11d8a750526087227fc25104bd08ee05c824915f62bfc11d89a487c302e4373824922e6021c3189091049a13ac6388ad884bf0efc3b6872318b21c3c62e8f2f04be13fa05cc3bf0dce094436e83d90ee24244786872704920934350880d10860f8405c85c9077e15ba05cc7230e1e0efc78690910b9202e444f43e18e461c3c1df8f0d21221724275844921c2226405cc9ff21ae02e429783e090870f4c0a18842901b1b9c12490910ee2203437383bf1e1a1724431856f87ee113c225856f1d71218e2c1821c901b0f4c36e825106ee0924406909109d609348708aba8dcf160c373893f0dce2b3c43186e710ce2e5243bd14907ae1c943538ed51721219e12b8b970a1e2a046d048638dce2e1a236c46d00e51b9e1b78249158511ce23986e6836f04740db48618492225a42ec77106dd1bae375826a90ab01644d946f58dea3eda429c3d311c121462fc8b3d0c962cd2427c3d3148121360ba81ae908b45b474c4843938621ec63589a69073050c4d9423b9c3608ec8714837887e0ef20f5c9ff1fa2082c0f54833867e3a7a0f5c3bf1fa207ac27f482f88023a32416c3d3075d20a61d188ac904f3a9c2159040904b22744d248238ae63782410c14313bd02e605c8fd08a8727442a18b86903f012c1d4481d896e30e240dc4ad185520661a18b9b068e2e12374c8d70a8621da2a8c2b50dd10e2e25b84ad1889046e01683bf07161c3439287230e4e046c383870f0d4243541bd8f0f009e13f42a84811896e12b458444d789ae1282113c22711b920364d3887515c1202e0458c851a2520262a18b8086df160c497411b877e1c9439187270e0e1c3c350837b06fa3c3c82f84fd06dd01d608d807486870d0c6a9480598e60ef2401c56f0ded02f605e868e8ec3187477944d78c96135c79047519e06111a38ac631010d1c4655a8ab0810f2194392870d0946021a37cc5111f4a380c3a58e8082a308ac02c85111b5e0a5c0a88c608dbb0f1436e46f58ef61c8a36ecf550ef91b467e78e87006e004c6828d61192e25340c182b7018614d448645df9a0a31d407d806485df182c1774459884a129422c459587e23ef229ac57318ea25342ef85030a6a161c6f08d8b0bf114c638887150e2d02fe1df87250e4631643878c5d085241747878fd104ca165413380bf041e1bdc73286dc83db00b41df87250e461c9c62c870f0d423174214905d1e1e013c0f68329017e083c37a86f90da21d8429884db0dee3cc4215815e8dbb1bd42158c088443145c11044d9877e41fc786876d1d4a27fc7e884d90b921c9c0f586a10dba0b0c82f442d886a36f21f0c42d07c11cd628e858e89ff41fc78685c91be502e61df876d20fe3c344ff87230e4e172426c81eb0e1e1a8427f8df321ae417c3a880b90e691fe67598fb68bbf15cc2ef8df08fa302dc3e840df81be00ea3fac08b004600423f9c123204d1fc631280868fd7055c1e781131c791f962ba83bc8fc7176469e47e19d76360a3e4d0750cd10be66b68d0085071f3c3d582f90f9107fe3d2828283f307e40ff80108fab352c62f86568fa71fdc2aa87fa834f010c77c825d034e0e423e8c3291ff91e7608c879c87170efc3868ea907151716126895e81b7171406d47358e6a31523e6d0e912711f1657d8aff0a5a2ba23e0cb1304c626c23dec2b7057a090a3ddc04b0759176e2ed85268f6f0eec76f47b585a6206229bc43516e9141628285368557172c155449387da124a3d9c0e522dd1b8602086e08ddb0adc4de410583120412216c3cd08591b4e1dd89f08d33055c4f946358da61bb2185c5d70c020c2c31a432f865e1a622eac5d501651ebe3aa858888db26bc2368b0e8f4b0ad464847a393ce24a23cfc11314551e760a98e3c8bcb0f2c6b742c7887e365a095c0150256018a06dc0b9058e036c2f2478d910e24ba3bfc43b18e91d962dc89ec8d8b02bc36280aa8d03109434043d587820f523aec1fd197a16a239bc52d1a491a06253874285571a041554721887e3ef237ecbb9049a2e6a328c5470a92138c32885ac86630cc40ce836a8df70acc15a82b71e391bc65ca8a6713b9102e1c085d908ba0fa4205467d86620cbc040462f819e18ba33ace43072119ae16a85ce8c8f037401d41fd8b5207f42d646458a3a1622306cb55002117e62b985a880eb12d403a45f787fe350a2f9c2491251))))) (q (q (q (ReplayFast.packedGroup 6 0x1c641f8801087f335ac22385b90a4d0f26327864909a10efe046808b088d0e8e6b583bc870f374c48e432b8bf619dc31b42e78cee3bc2158cbbf0b55098673c83bc844306fc01086e10eae077c6d28099013621120c9c9a5048e2722043c087127902e66ff837c810f17cc48d404f857232f43c24033810e00cc05c83d3070a1ca45ae8193077e013c11083bf06de3b5c53a8449010e02e4158885d0212044c08e8261074629c426c89ad141644442118dec85630ac413080870172145c1b7885d023a044c08483bf1dae29d404380b91bba1024200819313fe0e1c29589ad14160fb417385c08443064c1df804f06de0cac42e811d0212021c1c2803301720f4c1d183c9135a08841d743c986560dbc42e8109023a0efc76b8a7507460d742af89b287470dbc1288b85070f064c05c83bf07b21de4393404f809e0f62195c261010e3b24158c36f032602e41df877107b2042408e87270ef22eda130c385006620b211ac7911c0907a66c383af09fe14ea0e2c08b004a0a9c2f287570a163c02027c02d017207141df87230e4e31643508c5d0852013c026828903d202dc1948d7705860ac477586ea844b15cc56b8bba842b1c1c0fdc37d03eb13ac6384193806622b2043c8530067064c1d1836f0066021c0158b308327064c019918b06dd064e0fd884f010e02e4115838521163f24285800d16aa414c53a819306de02e471f85e51431064e05c808704563f24006905314ea422c285851f032600c41e9876d089a33d46cd8b2b0e46053c206821503ea179450e42158bca285a0fdc855010d064e202856e810f021c58a40ef854e04e479d408786de0944019cb630066021c05c8e310c85021e05c803301de16440a880b90066016411580ef06de213c75682a71c1e29d40fd8225022e046467a8bbc806b2f7c08e8ba6806700d40c98b85017200cc7188b0f06de0efc42e8111022e29d48c286dc806b02e401980ef006a021c1198511211602e4718836f1dda1c8c62c877d042a26bc58f90e3022e29d210ac36f077e3c3412683f5135a1f248718ff6810f0dbc07780b9006638c40c981bb06de3bb4391870f077e021c78690910c5609341fa84eb16520cac2068386832702e40198e3106de1c54598403380660a4c05c403583f603ba019c0ef006602e41b7885d006a02e42888233211615341b78193089e2e120c9c36f017207141df83d91e1a424439286e702bb0fe422581928067217401980b906de00d659981190226047453a8a0d0b922c7a019c0b906de00d40198b9d0232044c08e8a750c6a2892019c0ef0b6200cc58b4035821203bc05c83bf1e1a42441fa84eb0b8e0dbc1268b2906de1b9c2d8803386de047408983bf1dda1c8c38783870e561a5c3b786ef0e4a1c1c7748033006a33d429680b9038a3c341be852f08960fdc27686f70ae231943a9869b0d9e1b8c12d826102ba1aec6658215051e0b042ac41fb86de07766b68eec81df03bc0ee8b6283eb3164214814d18ba09741e481fb0469077605c822b03ba005c7198385074607d4756851d059e201c6184643a0f2213a0eec85d03ba02e41e9838502a20e9a0eec0b907a60e140ee80b9021208ac1b78cd7109e158c37c88f883bb41e41d340ef81de07745b145e596361e4485f41dd83ba2d9226ccb2d023a2dba227c11d17210a4e6ee840908023854322425f909201fa0f6c9cb022613620eec5730c8a02e2077cb3116c603bc427836f010e18ac05c81dd163a1e542f041dd86de1c543c98f33017103be0778b308377093458f40ef86de0f4c077814303762e7c4e18643092e29d20ddc84f04be0f4c41080ef86de02e44278233002e14440f680310bca042470181dd0376097c1498c590e1e1a3c62e84291e5e09740a680ef0a561d2c080905714510a4e1b785e50e0a1c8c1bd870d089e2c5a12fc54d04bd07b605c884f04660dbc14986e9138a07b48718a748dd30dbc3748793849a2cb2374c0b90a2208cc845429381720a4c53a915913650a4e1b7829316b91b9e1268b248dbb367c504464386de179405c8b9f19da04745138635970a1726071910e84bf02e40e2825e8b630dbc14980b9077e1dc48488f0d0212045c27583f50b8e2c92203c4071cc1168620285530cd115be7e48147054e464a1f9c405069e0fca2a1cc751f5a208a298c5c7170914be27a83f906f102d632780b488ab129422a42e7888a37b2081c12705ce040a27fc3fd1bb913f60038f7c89af15dc41b43ed8aea16ca1f0c3ed0835098613086430b410f2625083bb0b6102e605c836e846b1c3c7bc840d18b210a40a684d681732b0c05c823504223f4211ac0b907920e2427e83bf1dae29d480e825316460f842b982350397072c785423586ba22b4509907d024e0a6411a822304e60afc62b906e89fb14bc1c444d997663b344c5415f84d618d40af43c987922d72239ca6513b10f2680e80b907120f242b98fe908e50f261f083c907a62154374442799f2334475743c98eda1c9412986a700c20424607854d164618c4673835d204243ec16783c907c333d45b243c987920f8446b908511a10f8602c89db210a27821e4c9e300b223621c4c249162907b61498ba083930924587419387ee200a08dc4350f2642bc05183bd04e2236a05fc439077902f626687ee81730dbc05c8287017e00ac05e84d90325) (q (ReplayFast.packedGroup 6 0x11e01487ea80132d3c227800915d201cc4a685730b16089429f8dee8013011c0048494808f01cc0048047060e1b6a004c1650b9201cc2b981c90012082c0f5807302ca0f043bf89350422021c135830f07aa1c9c35085de861f23dc6ad890884d7208c28c85070bc1021e4778d5b11fd0026105816500e631d421b84391fba15cc0438e770ac237bc231853f07060024274420b82ca09ac105896884d707ac1e0816500e63f7460985731286091c56b894f130202ec255849e8417084427b830f11d907ae0b28073129a259a0b2c0730a6a059402383ae839314e42fc87850ae60ef47d585031045059603981650ae63fa40f04165860e3f740b281c9072a279a0e4c30710fe40cc0f54165860e000c32b81ea81f30f14014879d094a0f5c769872301f23f52039cac316ba01cc02388ac80e701cc0b28211008e15340c5c23f0f7d059603982110a9a19dc023857302ca3cfc34e8c5913d209742d58541213105961c489b280e724bc1c4867700e60f0425281651a9a09740e4818b1f261e3a0e4c4a5084a353412e85390bf218fc2d885730f0a0e541e08475000629bc4d780290f1e1fac35b8a0d0e92094c2418b1f029a36a484e90f882cb01cc1c4804702ca072411f8b9504161efa0e4c573050e06244ee8425094a16447db8ed30e461c9c62c85590d4227a40ac815b1e7e083c10280d981b23434135416580e624bc2d88aa280e724bc1c4867700e605946a6839504ba0724192818b84922702039c389125e19dc03984b10006062c1ca853910a1062e2b9887f1fe22dfa039c677071224bc2c8818b03122d841ca8287000626bc1e280291da63ddc39287230e4e1a9c62c86a11e1601c40398f3f016e0ca4102815e831719dc1c4892f00061b3c1ca89af031629ba367c9b914f6062e0c58f768d773c0c2c34389925e19dc7ee83888d1f103423f463591e2030e11380c28bbf3cfc4764559878a316438e84771e8d136608a877a892b011c437444d8ff22fc213bc0290f39089e0ab84a51d6d030e01484a51f6e3adc392872702b2056c38386a106f60df479f83f7041e08140e38eb0808f2d3c023803700b2113431a85df002615640328d051a2a3a1c1138c75026e09dc06188dd062a398c168848b092a3bec57b8acf14be13645804635808e1a3c31a844d008e1b3c48e86bb00b2387410e8af907821294368c70b1f111b3e78a891d0d77297c23c8af68c6b00dc31a468f889e1134574447988f23b5231ac6351a091136795868e844f345413b80590ab23a1c00985df006e23741138e9108991a3e49782490d1d0c5618a807c8d1f011c02c8b148c6b31d424985731e9a37bc77945b187823b5a1f3c5f3161d011e5a78f2b0cee011c2d883e70c6a1a3c183839d0efe1aec4ee86cf130a094c4c546cf82163e1434a8ad70d4e13dc3928d0113511aee4c88253060e2652347c8f107cf19dc2d8877f073a011c31a892f07ce2d8419386570d1e280c0858d6d1a022c02347c65714b10f9e49786350cee16c43bf839d008e060434783e7106a1aec367810b028e1e6a367c39d148d1aee1ce877f11be35b47a243e78ae63fa432b83e7021635b456b88111eed0f9e4fe8a07022e0f9a347c92f0c6a19dc2d8877f073a011c4f98aa30ae63fa432b8a6314b604447cb80608c6b16c4183892f047a279a2d8c677073a16c431a868f0d7626d476a86a9134a27743848dd28d7716c4478468f8b62011c4cb46358b6208f44d745b18cee0e742d8863516ba125c3474699802a33a2347d0310e4a1c1c4bd891c8d1339c41c846358c6a19dc1cb8bd08c6b16c424b8677072e254a2d8c04714e9169e8468dd2870f12dc2568c008447113c5c54161957e18d44954047939a2d3c023830702c105d647a88eb11de23cc47b816b89ee41ec1ea416182d605d40b0869882eb23c40b5c047060e19dc0b0839d047a2cc48008969078a0f643928707070d058633b8047007a0054071813b12221bec1118e13001e02240ba40478cee08f4497868902c205ac4ec839d13ba274402389a509ee09244c4869482d719dc11e816a82c31a244978677047a169c0b5839d008e08740b08afb02cb09245ca4161878a195c5018f531e15049e60f865715ed011e093801501c63f640798d9f011617740b28161054643bc02382be82d70e74792907d0b621ddc0b5868f0d37073405e4689925e19dc11e868903d62692344cb310d120784567824d15a91a261ce803d0d122bdc1298b248d132c8c08e80610d521a9c384872516a2459c6e98f771f6e244458084a30d122be234cc1e1134609344d04697823a3e222d3c23d16611066123892482d715cc376816b083214fc2d384a121f218b428f468f9f3e224c09c91328cef113c5a04657878a304a321c113141d18d61298b208bcb0adc20e45c9889e24aa11ec44f13dd030e01b8aeb056e030c11e8db08b8f0084153813901ba3ce22d8c27306a20a62154c7250e7e11520bac0e3002a05d40d782a9106637922b7d0a5009e195c3ae455f8b1e1d2c755455d802e038c6cf81231fb205945a4444d8ae60ef422685ff0c0a161c2ae85a88ab335c4368442182a61a62068c0d1084114ee077800f018914be0b187f282e305c4693451f858e201228bc349096a065a27fc791070513661a484b5108d113e0198b4e87f342941fc444d888e) (ReplayFast.packedGroup 6 0xcb62b3828a86332ebc0198b2085171efc3ec828b0f850b9e09f8dc081331a6c04c851d1bba0ff46c390a8813302641d34039877600e204cc09905ce0c6434d87a50012163c87c858b0a1231fc2bb832d0fc60e4401e83b0865b11ac0d5847086330e9c17383b100a70d4401e80531b290b9e173832d01320b9c5dc869b076200f42c7858b0a360c6470a82fb011a391a196cb4d00662d6a173c457074e002417383b0863315dc17683371a0e451a187cd3522b90abe26682ae860708941de42e798fa32243b98017007a077c29285ed0bea0e442dc85e485b7098c3e142d38cb2194c15985b50bdd0a360ea869520e6260a0eac9d517ce2f8c37a8a3c813302642c7851d074d02660aa858f0a361424004858b1c2a43f413f828d06b20d3472181d501310a3687e80090b1626342c7851b1c2a142428e85ed039a13343ee83b1173600f414681d598a20fbc0ea4099801245341748b9b013206b430342af8fde1fec33287fe855b094c20c42a9887a3922150c50907d909ee2bf832c83df00840f74155828e0552078c57f01e108be15c865083c713ec27941d39c0e319c11881da839f04743a140e98b762ab2004c44f00122d02073c0170ee61b0c72282db00b90386722915c8137026c27e407396421714588400f85420c62004c009001e01cc29c85f90bf615cc3c2851115e20384376864b03c615a470385cb1c8a100c2e040e18ae614e43c285f90a2235345788ef105ce0abc33c8481061e08c40f184170ce901ce0078573001214442c3400f8012003c57885731bde0ef401cc439086e3ef42c3400f98e2002413d80e10012118c0078b6b0ae600e4039822b045e0cbc1b94073807215cc197807281230aa4181833111822a5a039c009001e118c00b8b6b0072038401e8073055a0dca039c009001e2dac23180170a3600e40708af100e60e5c2b9805906ae1d847798181193e0c4c0fe83788073003c23180910012073c01c8009039e074c0748318812300240078b6b01c2134c231857318fa073404882d307aa2bc428d80730b1a20aa048c00901ce00f42b98ef30c3a42747de81fd057e024463a8e4707d23f02073c2a101ce0b72070c0e104f6002201cc61d007109ee2b983bf07790386007846301c2002466b9159069a15cc13d858a81c3003c5b584cd01c103a663a860b00710386004800f08c615cc2c5861d01c2073c01c40e1801e00245b58463039a146c07085ef19ae03a45a18cbb114503a61468b9a81c331f411782a106b203a416e405381c2014c7ac8c56851b211c1468830877f10f439042a985522a6454e41f78fb607dc5a1866f10010cc625784a7152909ee84e827a860712dc55a84ab15550bae5e684a7179d0ba63df821f85121f0a04cc0990fdd065e3fd87ff0cbe1ff206fc85910ae198c42340998ffe19843fe400f8012325c0074039807a005c008859518e9003e231803d0012005c6388099001e037c0e9805c801f118c04c800918e2003c01e80170a3614742b9832f032e038c8ae86c5066200e20cbc01706d6347c862409988c600f4004801718e202640e981d1209a017204ccc711de608040048463007a02642b98af118e2146c7ac82e90296003c4888ef3195e32a40718109032e186410f83bf18e9087e00b821e85d300f400b86990116073c174830281330024231801718e2146c28e8af10d8a038c03982ea800f026400342f78fb21f3c17b87fc800f001c88f44598fb21fec33387fe88af1ff43fd866d0fb1114640b88150cbe204a1eac2d3222d0cfe0d88cff03710c0619f87d485631bf4497421f81620fd41804039a2b200f4488821f05620e3401c912486030bd45d78b851766115c180433b83921fba174c2d3230e0ba40f543258fa61efa180c6e7129509ee0fe827b0b590bd63ec830105ea20fa187c68d0c92378a175c8fd0f550b4e19f833b0b59032616980c912ed0b4e08e811114a5003e0078b4e855b0b4c02e42019e061b7a007c00f055a00220cbc64b09861a2a064c1151211003e0cb80091fba0c94175814b1c6631c4007830f00120c940078cdb16ee390c72380c8801f0084005800f011203d40ec82a5057e09bc100430f87aa0c3c152829d05a63cea1eac02120460de615f8fd700720ec20cbce37032d0c0e1bc80a100b90bee18182fa871326040018be8861f08a472181d4832f00240cb82ad99ae11420cbcb231fba15cc0048af10042022c81183d508c600f411581c90712065c15682a5061e391c6fc82bf021202a42c7855f0c1e05340678e050b8217ec2d6825d092a0f041eb87250e461cfc62c84591e8e11ca24ac967183a276c24b8aa0832f00241158389007a1a64010808b2046065c1bc438984e60e220cbc0091c6608ac578857303b6146c6fc8483021237ec275808b032d0de67c88fc11a35065e0e483f5190e07ac8c3814d060612541e0845707ae1c9439687070db20de40cb8a8e892b12540cb86d50db21c1c67b837917b9125648986951521120e0458021183602ca231c00908a338cc1d843d5801238cc8d643899d3e0ccc14a432584e63a7c1998298861f022c15682a51bf232147408e431c8e163a154c8c50e2101ae0358f2284d7091c58f42258c160bb2004c5830011082e1548fb683d71e0480582ec839333ec252845082cb0cfc77840878cba1332039cdf918e9))) (q (q (ReplayFast.packedGroup 6 0xf6c391871d04d206dc4528125141106de1e083db0e4a1c1c39380291d6e0dec83f8fd502b605641078205038e1a4c1f2869082d70f042558b891f6e1c8c62c871d04d2288409288bb005211b2090c00916c903a600489e0813302644b380350cba014404c8b1904922b1a04cc0990cba014401a800902d606dc0cb812101d1068642c914d108d048625583c1049211240c48263006617cc32b824707b61cac391876f18b20c8c6c08d7518de388426d886b005e14cc3ad86cd024206844a7839d128d06860a0827f101d065e01a8b1482d7065c56640998cba014401a8099158e2c641248932813300d40db8099135603a612488ec813306dc074816b006a197402881a10c820f04255809904c6092401983db0e4a1cac391873f0e0e1dbc62c871d064636045d68c6f09b60edc017847f0a661d7c39d8931037f00cc209845506fe183c3b14099836e00d432e8051034219042558009124a0f047c4810903c2408404c41b78cba01444cf80350cba01440d083c109560024567826307b61c8c62c8bad1c42245c0a684ab159e19041e0865d1f12042412687ff198e40843f989fc8343002457f8009032f25b41248b9881d319740288abd07ce00d664d8035125d039e0048c0c806b03a42a68003001200d4073865d00a2279a074c009006a039c32e8051076203a45d98253158d03a607390e90c8203a2073c65d0c623fa40a0835d21f6263470387dc806b00d44968035180e00d40738baf03aa3012074c0e90ffd05d630a81ce806b00d4004817501d2259c849896c82eb00d432e80510012039c0748175176630ac1e18b6909621a5a0bad09321d103a632e914d0ca61cc48078da70b6a115c66c829a81cf00d432e82d701d100d601a8b4e81873dd43a68268806b00d42a6865d00a2002406180e7000621bc49986351261039e07383c30006248448f8a691e1a1b2c83f40e78006248a061c0330cba0144004832f1f6a030c07383db0e4a1cac391873f0e8a316438e89e7128a255443688ef12ae185421280290c822b2c22a86710ce63d7423f815b02b2104c16082650e79039e5f28ba917c2256c30a811d0341030e49480090cba0cbc7da8f8902124084197865d16762cd43208099899a216201ac65d00a203a404c834101ce19740048197006a030c32e8afb07ba1c9439587270d4e1c1c3a286a1036e05d448c88691246248448f8f3f20e6190430a85550ce106de030837d09d6163c3078673036e04745818641160d06de5d9864115b100d632e81971f6a00d41ed87250e7e06dc7c481cc8133197407480510132039e5d780e703a606fc45541d5823a185434041d3979a25441758bcf0c2a10940e740e795f6094c4b140998cba002404c80e708ad030e0e988e307b61c943838dd3018621c20e9cc11000500d632e81971f6a0f6c39287270e7e1a840db81cd04a600d445f8f3f138d07360ba8959206621b201ac03504a6084445f41b795a62b7c56e81b712350266004865d05a601440cb80990cba404204cc65d013106fe5608e01136103a607481bf06ba0024398833081872bec001817512f2030c4b941bf86ba03a4004834c832f0d9419784ab096227945818e01187503a600480e9229a323c0cb40e988ae002416981cd0131038622b914d032d026626680de80a3325c02840539bba19142fe8dc680a3014402980990d3618c4158405380a6005c04c80e301c2186c09d88a11f7a10c2070c09900a6038400482ae81cf1cc422c40e181d2039c1198c671c0e0382073ccc501cd03a600b851119861b0c3b9830e819315d42a5405396ce1a6c010813b013218ac318861b00a2002413f873103a603a428880c91fbe014c70a85c10a0a06fc29183190506412c323833e8193032422c41d38d36008404c862b0c3601440ea81d300a638542e085050445074e04c80510d36075428880090e62074c22c41d58c620084315861b00121cc40ea82ab00a6324c7de8325172907562f6845881930a2c1188c6680a704ec450808d07fe191c059405180a214444df8053086236bc09d80210c8e2282029c0510a2208b404c851500a620bc6ee40538132014411685110e9600240a8854d050a0a54029828d1bce2ee41da80c916b607544bb88f712fa21cc113890883ab000c0ea428d8ac60142142c22d06a235e40de8285052d014e02885110012026439881d3066101460288e3100a63efc074ce310761014e02983b080a302640288ddd0c8a17f42ba879080a301441bc809901d20a34029829116b5014e02983a6852303a415580090e620e2419b820305220f543e187ff07863bb42cb87230d7a2dc42128b78866f226c403428d80120a32074cbb900123efc1a68b5b07120a343a5833701d2080c1ea8eed0e4a1a9c1da80c906b103a60ed80e9077d0cde6578d23066e36a21acc06112750a365ad8bb909d61b7c30085ff076a0324146405186f20d747df809900122d6c1ac908b04060f54776872711721a8402880d50a750f564f58fd511d10d6630e802109d60d747df83d51dda1c9c35088b902720a9c4518359219e0a540ec83351b950f566228c3f211e2faa1bcc09906f2002415582af8e620aba1dfc2951e0e201a1bcc09900121cc41a6833086b30a9c79d80af07d63ef21a6ccc50aca1b0a198c1cd099a2d0a197c4b109562f7204ccfa50131) (ReplayFast.packedGroup 6 0x50c0198bcb0492088c57240db803a01440598b4f041e074c11180f28167014400e800901661a6a028c01d01b601445cd84c90fe22e1a028c0db00a22d7c00e8127099218942cd8129021205040b4824d139105a603086a50ef6284a028cb4f01b62cc400e8051041e30b2028c01d078201440848d6e80a300240b4820f1866426c0288b00841f13243f84169987205a431280390d91036e58a8b5f169e007406d800913a22f445ec82630492178c1078ada81b72d3c06d81b180662d1a06dcb4f003a036c093c05101e7092458040db81b603cc2e8900081e703cc09389d881e70f0425282490da1036e07180150096048c6cf808b0aba03cc44985dd059e43bc3f487970ff6036c3fb416993c230c432b8afe8293038c4fa85991a09050e26480e313ea04ec65983a70d923b140d8835506ce124c8338674816700dc00a80e313ea0e9c77c877515d607c40b48ce119fa1dac7dc80af0166216c6288390827f04fc5d28111147504fe08e879e803b007458a4135873a2e52099c139037103e60198b8a81e304d421d8148803b08c400e8b62810712b407c401d82860074078813f05ce04cc041413f828604fc125899e83a700cc5a6413f803a03c45af81d3027e370489e423387821cba0e9c1430266074a0e7c42100e103c60a1825111e22d7c5a780f1039e09441e081c707b61c8c62c890f208e21aa0e7cb4f16be09440e6839d07823d0c49a40f181e200743a781cf044f09444b741cf854e3f920a4cd07190a061c8874133826601a200ec149039e2f5c0e78c21003a08cc0e7912281f31f847d7401d96be08cc0a181cf029209a407c827713be007425288d5044e3adc7698a49029a03547ec42778286277c46a844d15f903e60a18b5f13be235407c896a84d32d7c1198143039e052413b826913be300c5db83c107b21c8c26c828284d32d7c11981cf040a0e741348afc84ef2d7c1198143039e052413b89df07820f64391896b0d7e0a0e2ae8a4884ef073c8b5896a84d3169c6174233839e302a118c149166108b634683330d09088e4c98774841f1574506420d879e09da102c03317f107fe0218f2d0eb2457c81141f3895a2a920f0c31301fd05265b18677072e2d3c0a481d580662d020e9c42103021ee20a4c395029208fc3df86231166083444b4149837e05240e7cb4f00a6326c0df41cd8066257a0e3c4ad121d06fe128892e836f354431040b399d6454c05940e18b722f0a05ec5a30721021e27d9168810706042c687b880ab00cc5fa4053899e0cea01ac63b0a52361200cc65d0032002439890930066024400c8083191601540298009006a11946ee839515da25841248b8c80ab020c32e84d50106002432e80190e620244043862b08d211942f68ddd036d006604880190a1e163a00cc0090cba006407040538956024432e800900a6190402a80bd10b23b2c043405580a6190402a41938a3a429a00cc0910cba002481e8c7d1b1217d42f685b700320adc15a85b9000a0ebc20e8aaf0721015632e800900aa1cc43ff40558012197402a87ff229a115a02ac2d30ffd014e04880550012014c7188192836f11640d6901b015d064e64587cc80a700240488055191619740c980530f99064e2c7851d0f9902f64c687310f9501ae0048c3080ab01ac32e800903e612ac05e84d500a902f632e84ab017905b61b888190fb1037e08b82f8812302440a280de821b0f4473940df8326301c0488193005e197400480df036e05b45d9810d1856063c2759072821b0d1c25b89571a021cb436c91552219037e0c9802f1542037c5d981bf022e043448241bf85f2259a06fc1550121015631890f90cba11ac02a866b01bd0246017865d0122134c3f741b7805e2a840c9c193169d06864c686530c0a0ef20cbc0610212163c87c9004832700bc32e84d5010505ae0218641078212ac391816b18d21c7412e852b0f1612141c8416d89aa231a073c0091675020e25587ee805f2d7c017865d0012039c32c900f010605b43c583a882d7010c25583cd0c821cac3918c690ede1c742958d8107220edc347412580662cba073d093024101ae09086410cba002403540838cb2403c0b6808280d73c9480787fe806b048425586410cba002426681a110b20d043988cdf0b8500be0178b53005e00d4073806b032e19043e0865d0012266c5d78345024a403c0ff884a824b20f48a6883a81cf00bc0cb80e7049224b2073c65d00a22b02035c0e7005f00bc4db806b001200d40178c2b04c6026613f87c280d700d45c9802f813219740288121005e266c0928193133635c409f83c10956098c0b583db0e4631645d68e21029a06dc123806b10f906de6b888a682d73e4c6ba4125806a26ac01a865d00a202640178121024a35c41e084ab07b61c8c38e8269157206dc4524125806a2c3a017c12101321974028816b005e266c32083c109560f6c3958745135a3f9c4da402f8c820f0425582630066266c0e383db0e4a1cac391873f0e0e1dbc3a28c590e3a0c8c2cf8bad1aea31bc71084db076e00bc23f81cd1826091c299875f0e7606fc4618125146107360e68fe7140a049444f41cd913204944fe41c78c82071c1238263174a178c7db8a2b0e46049462c8d75117d071e2558add15a63edc38f8fe682d700d44d580350cba014404c812115720f04255800902d6)) (q (ReplayFast.packedGroup 6 0xeba06dcb31003207540e989b30b220f1479e8f45021e3f5439182c3041231643e88d16816f101421d812f0aa610ca059c043032a10548a8405789920da40218fa121e243b42f58dda80332cc4029820500ae036c0e6801901660f4c0f483af0066273c0b040b394ea02cc01983d3020a2fe200cc3d3023602dc1d7803304762fd401983d300322ff208dc3d30e5200cc1fd40b79d22109c08d40ad92ce434c4804057840a014c5ae8057072a02b44978127026a38c405b4141857a44ba09ac20b21e1049e09a814903e60f5c39286a700c204240218023080a36441228127072232043c54127804610141228e2d024e0e4209ac04321e2089c77c8775056e0d8c11183910b463c1c1de85bb026a05020a4c3c31885050644381411eca117c0dc40b78086008c2028d910a2614642838e0d011a004405b81488417008c2028d9102760394450834f1ced02b61ca8231041630d47d083c3086a0ef489f80ad080a364430f8a1b1122086403084a319c508c6105896a834f10d40d3420b886a0ef475f8575086a010c77c87750b460e440d3c415091e3834315846a80af2d74021857f072a24bc1188057004a361c11384051b22069c285878b182e0ef42be85bd043218bc1c88525024e00420d3c0431b223204105839080af08c402b857f21e21dd415b8223234e46a40d342319f4208c411e8aa7086a02b42028f6b04320d3c25d810900c21a9c3928d01187108f67d083d3020a096430f8a6c84633e8402bd1a70afe0f4c0828056824f364409390ba841700946c3804319d61d5c60b820b0779089e02190f121da3be43ba82b7056a08a411183911e0e3204110422389262bba10ccf6b1e0611aa105c57d0b7a2a6a102c5e91365071e0e3896683e707cc61441e5880a2dea0e0c0430eea3be47968aeb02e603dc2a8416b82d634020adcdbf008609f415a91608137026c3ab412589ca34c206cc5a319021622029cb1500a622b205bc39500860a4c05b40539662322c598805301b101c6304812480a70f4c0ea8071038207940ea805316c634ec0ad41e5820a29d2029c1d500e2070422483d300a506e618b82cd0371070622485911f4243c460c804321da3be415a82b7008607041c8839503c907065ff81c083cb3c1c2d183a28383008c675841d002216fc20081c3054a3e420dfc51903c906ce030892e83270bb4304830282b7135c16287e50f2105260118da109c2064c66a80b0816f0adc15a8a3680e3322c03840ad880231e2038c92f00e22c8c08e81dc80e301c449783c31dae29d2038c0ad02b624bc17983c300e2095c1ec87250d4e3c2c4c381b3133d01c60c483c30052468c5b08f451e7a3f4c08787250e46099413382190d4e31647858071016e1e0a056c15b125e0bcc1e18205137626e41ec87250e4e1a9c3508f0b00c204240df8023133e261c0a48c7701163b3458d80d5004e02b44db87f507ea1e440e084e109ce3a5c105420583120bcc1e1802916c20f648198fd5021e1c8c12d821918b21b9403886c11ded07b60198a0e83cb385413040d981b22d920f1cda10a1e0eba06cc0d91fba075206ccb3101b226ca0e9c39516c1057e1e9815980122d8a06cc0d903a606240ac8b6102b70e540ea415980520f147a28f3d02be1c8c7ea8c5904120864038815b02b23ff20afc029078a3d1479e87250e46043c7ea86a718b208247858071065202dc0af41d3991624ba0dfc1b3130d03664d983c51916036453a8ed70399036664589b3125e125c0df8029078a3d1479e8fd30e46043c10c820918b201c419480b701b106fe1ca8aa2836707144d6416986c63e6a0a4ceed1d6629fa0a1c2e517fd04d660c900d1df1049630583bc81330a9c85f812d01322d2442d8df905ca18b418f4099854e120a04ac0371d0a3454032827d1a6202544fa4087878230aa02ac34b1dd901461268d54805f316c5d6401d962a00741cb8050803b021c004801d005e387413f89b305b62d92028c051171600cc5c78051810e2d3c0288e1d003a006470e805480a302640288b4e8133021c004806d169e00cc5fd826300120262079c48d0d65021e11e80871672007409a812510ea021c5a789df040a0e740794087826a007404381259ae2197460186390c261ff2043cb4f010e04941ce837503c61fda043c1b1010d04d658a80f9837e2d8a079cafd0cae30ba039c639163618ca00ec9cd0039014601989d6803b2d9c5a7801d072e014407c401d80a22d3c079801d1c3a24fc0398327161d01ce4e08ecd1e8a1c943538b911e16288a028c135072e2d3c019895f169e03cc019824900a217440394135925e00745a780f30012038c70e813513c20f0c77687250d4e26bc23a832720fe0184275824d1f3e07b209acecd098604d41318eed231e1c940a686a700c2042460781b306c204fc83984eb0e963fbc2c741359d9a04d41248ae30ba209345d44135864e0f147a2907f0e4a13ac353858f00c2189c5284133873a036a079c0f3169e04cc0198397171504ce0798b9701e600745a78e1d01f22e1c09a853d138103ce00e813301e630dc11380f3898603ca099cb23049e09344b541299e1610ac35781e4824f0ae463f40f386c2038c099401d939a007206dc03317e502ce0198bfa803b08f400e405180662afa00ec92f00a2052458a801d016601445a7800901b6) (ReplayFast.packedGroup 6 0x245b2814901b606240ad805f016e037c1e28eed20e6125c78687250e561c8c27586a70e0e1bbc62c80610212045c0ae810502be098c0418bad029a063414782031c06340c5b4415f87ea14c20aec18900022194870862502d9056e06f8c97029201b41e98001001209fc16d8151927e052609980b701be000c11580db20e6077427581170c51036e53a800107a6000c00e80df045600240a880da80d70f4c035800082430f4c00080091035037e09080de828700cc08dc3d302360002090cac3016e000c0d881208277070c00840df81be000209bc3d30002002457f413383ce000a095c13b0001039e00c83d301ce0002090d09b16c100065b1812104a20002090c001016e000c1e98875024200ac4e041218006075405b839d0ecd000600181b1000202dc1198b7300060f4c43a853d136d036e00c800307a6223a000c0010362000a000c001016e036c0908b6119e61c943838c7a81b70f4c02d8002807b00745414001925e325c001892f007a0e7406d813714ea04cc00082551ae500060018059025600044d241338266000a09bc003125e004c7e58b2304aa2b0a000c0010066280201ec92f01b600f45ae8d73000604ac12a80030096297c5018001104900f6497800300320f4c01e83a68243036c5ae403d807a004c090412784e608bc8bf412181c604dc804884c821f00644e840b780322cc204dc0b70135036e0a2892e813700644a9405b803a29d200cc03316820e5c001c8ad0006006402d8251125e325c087809b03a9016e0ea88ad16c6000c00c805b07a6002406d8fd51365043e001801b0031036e143827f043d016e5b1805b01b6000c00c828707a600240218ef915d6008c0ad409b872a036a02dc0db1916036c26b83d30012000c00c82871df2016c28e8ddd072a0494012804301361e4202dc0db00b60f4c0018019001225b406cc24915fd016e776872b0dde1c9435383d30006006477c84d70012010c087845302420e5406c805b0722403420a81bf18da3854316858e80b7097400480430c46036414783910682105418e805b0575048608481b2821f0a1c12682ad122d036e0018b3080370a1c311818a800722b4001810f0006006c1e98287107100be7c2814f005d023e21d812f01160084642902309de1e2404782be80c701f400287b2803722b400d814501b5006e09080df16ba036c00d8dc102120f0c83f84eb1dda326c3928fe31426049c53a401b80063bb406d8c9b078641fc275872500363f8c03181091646091c52c89fb024f12cc093413b80122a9a090ca6b01b7036c497411f993624ba08dc00917f5036e06f80db00063bb4392824d10ca18c4591410f878a3d147ea87230512047a06dc0db01bf0f4c09040db87a6000c1bb83c31dda41fc786872504921a9c03080db0a9a0ec206dc15d16b902b60a187f2814704e407282a31e362e0c0574097887604bc405409186a64122043c435077a15d43ba80430eb2101c0d3839080af0f0c1e08ba280072c5406d81450006036c00c83d3012e002405180570066021c3818091070e0f5c39286a70e0e0dec1be83f509d607340308f85022e43843348a2c81230f4c0048703006605244af408780ae028c1e98009012202b406f838b010e0f4c00483d70e4a2194353863100c23e1408b8fe11471037e087816b01be34045d98a610e49043e39986a70e0e01841be811709d643845dc40ad82920f0c1e98009010d0246051805707a60ddc048896f07a600244718189038e0f5c39287230e0e0df42758de10ad6063c05640578146015c53a810f0066083c1e9837701222d32087c3d301460ddc02b8a750756024449d813b0b3502ce1388efc80af028c059810f07a60ddc048805702362aa202bc3d30012015c0a483c307822aca0a4c6250fe2128c1a583d68167043c05183d300120ddc048893b00ae243a051c0a3016605241e98009064e00cc89f8d0f00662d2c1e181ed22ea0f5a0a4c03312be02ce05183d306ee0ec405990e1125e2c8c193811705f22d9a051c43507a600240a48a7519f2028c25e90af1d22334423582711d5e0a020a4c3d300120ddc7d083b1016643840a4890f1646094c52f4149816610d41de84d716163e9452784311c06105415484650f6d025e04b8b628007000c0a280da8007006449780030a9a043a06dc58301b504d60218775062a033c3448db8824f1cfc41340db87a6006406d892f0012222206dc0db003224bc5ae810f16ca0f0c76b8a7500662d0408dd0e521e1043e1bb83d307610416084888311f902de05b893481b72d941e18097003224bc0018eed213641cc27684f50e4a3c34353806101b604741fb844b0dee15c412d87010dc9036e0018eed0e4a1a9c03083c31e1a41cc275909b13b204241fa8fd5021e080c06a8de9158902de84d8916812f22dc00c405384222b3a00ccb15115a00640298d7a8033025c0198bc900323f7406d409783aa00640af801901b6014c49781050236025c05b83c116bd02de05b825707b2096439286a700c20424093810b13f60fcc50541278212096452c83f314d9025e0e483dd0e4a1a9c0308127030a0f0404b412794e60714543411b84ea1e2c0bc8b5d1dde1b5c163856b04ae046c509810b0ed20184353872507ba128c2088ac28237364c52c409787b21c94353809700c104161e98fdd1bee)))) (q (q (ReplayFast.packedGroup 6 0x1341b7816702b2027425c8435073205b46c6869f012a021646a8c2f11123cfc10b8b96809b0dbc0b38159013a06b406080eb009a22345508a9f00521fac4f98c7507322a8c70080db14bd01360b3836f035a0304075809d00da055401481650b1a3fe46db8061079e1a943548a45183a316436386a11e9209746a68c271c022be402680d50109059604e816702b231d41cc8197184e380406d8af882ab23440b288ce81d72a9446a8c29041a3082060c36f035a059c0ac806d01d606040d88573018205543528c59036602540b7846107790306036858d111a2a8401480c083672914823888083632a946148cc1149106b60b3816c834f059c5b1416d82da05620cbd047031f0854359416782ce2c540bfc02b06dd059e009817f031e059c456418f873202720bfc01302db0e6c04e40f39c02247204ecb31168205b4079825101e6027403b8b1482db05fc5b140f3823e027604e836f168229d471f8a12813b03cc71b8b6314ea2d041b7801301e601b40758441231600c41e58a79029a027471e40f3831e03cc552816d152503061e780c11c7a1acc7fa86a70e0e2a14318819682db05fc54640f3831e0dbc03680f30b1a05b421486b30d4e069c7fc8060834f01b42c684290d661a9c0aacf8500c229247fa8155145d03ce0c7836f002601b407581a701e605fc0d640f397ae2f4c0798bd0835b00c41e58c290f3a3082075c77f01d5063e53a806d031e16341b7816d08521acc3538f851425063e0c78a74834f2fd40b28bf2831f004c2bf806d01d60dbc5ae818f02ca2fd20c7c3cb00621e745af408580be046466783f5010a21e20c6c0310fd503ce25480f282ff15cc0bf40f3823200c41e5842501e639020c5ced514e90596593871d18b2121c2b58164830f0f2c0188e24830b31c436f8ef282ff38440b8c70503f505b65fa8cc1147d05ae1cc8b4082cf0c445b04165879e054c254842508ee3a8a0b0c39b002504ae2c3804f8ae6143c02741278ae6002426084cb07260e7c069c12718e102266a38008808b00242638161075a01141fc8c74808b15cc28d85091de60cac14e812b0b52313c044804501a505466388161075a06b400484cb098e05940a890a5193d0596010851b0d8a0a9c1008ef281bb03740d78c71001205841d684cb02a2059477940dd81ba0394137829882a3002426584c70ae63a7c0fe85a904e62ffc29f8167190e176444985c11de605444c74167908a176c05741618012132c1cd8cd702c1013e3ae804f0fa905862b9856f18e1057e3ea87dc82bb451c17783bc82b713040b384411e3e0b1c0b888cb0726032a039c3cb0d7a15ac70840498246022c03990fd10160eec22280b703d62d5430681f9204e36e402440738246022c0398f031ee233220a8c35d0b8e04aa0a4c1391e2105161f48db481d31c3c7088f79077603a20a1c43b077904de0048393073e01942b98d91080a141c60b846b0c4a049a09ac57309160ef2099c751077904ae14c829d04e603d2093c75d009e3bc2090c43b077a101c3e4411b89a20252087c14b11fa1e82075c10f087604bc6838e55190a061c2fb80eb015e32c4262830a821f12e40754105886a12e42028d9103ca0e7c29b8e4f0ba6179c082842d0932193c6b34105819e05fc20f81270ec9040e2bd857909fd02d62bd80b481d710ec2fb8b7a810b02140f740e98af234b4206823481cf30546ba40df9bf20ef206dc443088a1f9a00dc04b003500d6012803481830f3c0e740b787762ed204dc2b521ed02662218fa2812b0f7c004408f9e0618ca043c5b90b6a10247b54083a07a31f47b4406b888a040a032c5190812368202dc14d1a0e108202bc0c101d501563ee82fb177100060008c0a807b0004508403380022d4a00ec00116b500660008b58802f257449e83451289004e0008b4e80072e3c000c0030362006403580190026015400b83d3000200240018059003a11e45b7401780aa019400c80130006016401e80170006016400e83d3000200240198121026e13dc12480571ebd00ce0018059003a0f4c0008009064e20746088afe803b0f4c001801d0255004e00c800107a6002401e8055010600cc08d805b010e004a02dc05b07a600040048c231821004e1e9800300b2007400080091246004c04a8fe30269016e1e9800300b2016a041c0190105021e64b896c81070f4c0008009028a25b2032c019028501561e98019010603a4000403d81ce00661e180010032000c01e828700ca021c02a8ed71dda1c943538f8504361b9c04c8a1480ab0f0c01e80b700ca021c019805f0002093402a8eed1e1a18c439283f50d4e2eac7c28453011e282a032c7ed007a0f4c0018287003a0004004801901b6026c009809500ca0e9c0e0813481b702dc04189b92136267a043c3d300060a1c02d403d878600f4043810510ee036c64b815081b7021c08280db01060f4c00080090006012c06f8151012a1bc45678b910b4e2e4a082c0db010e000408281511dda1c945309000820b325c06d80870106000c02586f121362b3a06fc0870106270206dc019170e021e01e808300060164043813308f226d2043c00300023cac02c803d0106036c478805503ba18c408b89c8807b0f4c00180df0079005e001801700020f4c004808703fd037e0018059010626ca06dc00300b2043c041c3d30002) (q (ReplayFast.packedGroup 6 0x30841288b9080e7006400e807311aa039c5cb4073803215b408c83d11daa1a9462c86bd084601cc6db8d75029a04a453c8cb680e7007412888bc80db00c4029c889166100c60228393006101363528c590093284c0868a74808b00744564031873e00c47fc802900320f440308e3d0d4a1c3c0c7814f02dd00c60188b2304b20064617888502c900c600c81c500b5006600e800900da00645b28049009a00c46a3804511aa2a9401480dd18420e4c08c8ed517f21a941e58e3f18b238f43c78a49029a097422090ab14f20e7c163878105da08bc2d7404596ca013400c839316822d9400e80091c6e284c71f801d001200646a38a7480632d94026804900320074004804500622e5c71b8393010d00c65b2804900622d8a023ccbf0a2d00c6023801d008a002400c8b65009a0e7c04a8e37072612e4018821715462fdc71f8a4680632d9400e80091c6e05440188bf2808f0074022800916ca012444688d5012a04d471b87b9029e2202022c01d115a011400c8b65009a0e7c023839300a6307c5c88bf3042e0542029c01d00122d9411b804c808f2d940268049003a002411b8c20808b2d940248b6316ca006400e8009009a056c1cf8573072600c40228bf70396291a022cb65009a38cc029403196ca39340a88642803b00740748018803b004c4fc8013074a0114018804718ba097400e8b61052e37341158ac2808f1ad43898d5d16c101160b08b40803b004c58a801d06ee01145b2801d073609245a08ac301b61df408486b320021c1c4414033812637e471a402f8c92347200ec9f9002500264568b5f001200bc00e801300520f440198b31073e0e4c0238c2f17f243346e2852d0109011e20283d104b2095c59185531586447406a86b102ae284a019c02f16620074023803316c609640e28b22806746245b1401d801200bc2c8807316620e7c1ca8ecb0066078c2008501003a2cfc26681a1214101ce039802f166101ce004829300262d7c01483d10b220e4c0398afb0f8a2ba48668dc5010b061c38b81530d461ae469540738012004c01ec3930079016e561803d96c2155c5a0402f805e002401e8d750d661a9c383824900c204248008883158500f658a802f96be00bc01e804796ba33c4509403d807a00bc004808b02462d742c8806d008e2c8c08e87aa808f416483e8c8d1e4900f6017800916ba00a41e8879d14e900be5af8009007a09241288287005e284c5b1900100da2b0c4638013098e03c2017cd750d661c1c1288287005e29d45b1900100523a6c2b58631017613ac1bf83f51f1e311c25184c70186007201ec047029a055c02d8d071a9200f2023c00907a236dc0238b230b2205c43598a6111122c52023c2590222045c53a8d490002048401e4009915a2d940268089031a02140238a4500123074785842b0d4a0564026839300e62fd2023c18d0ae60ef40c6804d02b20e7c04285730052027422487eb008e35ac1c98d1d147e18141708d5f0422377405a409d811206340268159073e0214004804714863dd435a86a1013a0e4c5f9409d9c5e38cc57b4085809a0564044818d0ae602142c3812707bd02260248089013a03aa044c04d0112017c0958ff900da06042c6857302b20f7c3cd84d11fe2052a095c57302b201341c980951aca412c09540098012131c09b418f95264334551418d80922d8a00cc01902b301240ac4129809a2e5c5118b9102522e620b8cd1715960f44615416f948e433451f416d873e2d820b3c56d0b01059612c873717f105561c98b8a82a315cc1704053842e014a074c0e916c9041675f8fe881b738ec3be40ad8f4a455a03dc16300f611bc091835d015a06ba060c0431f423be43ba8d6b0926368a04ec09d01b601240ac804d0742030418388e7164503060248c2911aa2bf455280291c821ad435080c118ee30ba060c0490182056206dc049009a38cc5b140b595f21fac501408795062e2c71f8a22809301248c4809c8093027406d8087009a009404e857f00da02d4082801316ba0e7c1c98d471a322d041ef8b5f031a01245094105810e03ce6a4801281d30e840264087813a021c06dc251162902d602683a10025021e0268013013a0e8406d8a7516ba22b41068ed516be1a941c98087168202d407440db813a004c02683a10afe01b453a88ad0052036c5af80dd8726041206dc04d079e054c71e810b0b42284a04ec09d125d03061cf804c813b322c026408998e202162b98260809b2cc4022c04d008a02240d34045813a059c0ac839b034e02141cc80dd0182011402380db02e231640aa8b931eea288a06dc8d1110233c4467404791a6309c5238047183d0116060809d02ce056402681a707320f7c06d81390356067c0d4804518e1030604e816702b201340d383990246036c07981511c0203040aac2171e7e085434f40c181822b3a0a8c09d02ce056402681a70732048c06d80dd073622f4060886081e702740b3815907322d8206dc0db07bd037604e816702b201340d3839b193621bc4b380dd1202063c7ba40dd809a059c0ac8c9b013a069c1cc8969073621bc09180c101e5036e0a880dc818331d42218445011615cc0108af11f7a37e42c385d70ba902160b381591a9201361b7804d0182021471b8ff903ea1a52042c36f035a03040b38159013a2a946108ed50d521a841cc80848183) (ReplayFast.packedGroup 6 0x26004816b17ee0e4c5ea802b0b0625a2004c0651aca047404b801f001201ec5f9842517e901ee000811d00ca025c00f8009076615b46b2804307263be403d825d07222d7c29584250b3a413c5e8409780023f745a040098b22002200fcbfb0726160c0524009800204745af800900862d02004c00100fe09742b680651aca0f340048bf300f6084c1c84009800215b4048809b012e04c464b8b23003e185c0048b30812f000403f825d00fa05341e686f30e8e1af4295840d0d4a0e4476a895e8123019468c8a74803f000403e8ca3003e03ec07b80111cf60ef203dc0790052047420e838d0b7216fc03d80de80cb000408e806504ea02040b1809101ae0002048c0011fba0164074809680f700040218ae707210196032807b000201e4048805907be1ed4824407b813201942a6811d005201ec09481891ad213443f7407b80020264032807b073e024408e865900521c6c2c180a718522a9461a896b0c821e6409787b1022e06445db83570fbd029e052909312ce00ac5e940a592da00ac5ec409980ca0e7c0148bdb186e160c015896e80f70004048807901360afa03cc001007e05cc03e406580020164032877500fa002c00283df00f201ec31e83ad08ce0e0a03dc00107be0474268852f0002019403e83df00f20014048811d09a2442c1c18029001601ec2228f7101fa08941ae88b1014a0c8203dc10700e2232a03cc0010052019403e800b00f204741ef814300f6134203cc3bb09be41b40834065800201e40b18173023a00a404d8059012e050c2d08e55196201943008ec10839025e26883de80f300040b98059013604740b18cab00f20f7c26883811b2102264038c3280f30004032885b0a8a0222032c00102860eb45578bc080530004048809b00b203341ef8079023a03d40b9816300ca00a406d84d10286438483a8575155e1f8c1c08089875a442c1c84065888a382a014c00107be047407a81630052025c2684029800203d40488079019a026c02c8065075a442c01483bd09260e4442085888053000402c809100f201941d6910b1aca02d407a8173023a033404d83bb155e0e44675841d06a6344c01480012216026c04480a705ea2c8a014c00101ea047401483de80cb00046b280f502c6322c04c8065080203fc3e38e3481ff02641c0874b1015026607a811d072635446d08099037d03d6000811d012201e41ef80cd013601643ba807d0a92002c002800d01ea02d408383ad00ca041420580fe820b041c1dd84e9230d03fe73c838281eb000403e803f0122026c07f80f51f3a0afa07fc0010eea024403c8059075a041483a40f58002024403c807d007e036c1ef80f50b1615dc04384d081eb0004048807900fa00fc06d83df00b2002c04d80f5053a3c9c07f40f58612078206dc001019a016406d80f50a4103fe45884d0812300041388177010101e6000807900fa05cc78b811d07be026c090809080f3000401f800b07be026c15f8c4b212e01e405a812b1a32058c1b1810701fe0eec221844503521d542c38aad0c6e172c16e412b800200fc04d82bf18960f7c03c811d0123024426840798002425c05a800b023a0e640db83df0136050c21d8ed10186041c233807901320a6c0ca916482530004094807b154904a60948aa3073e2a340158583121d04a60b68001081e24bc03bc0771661049e6bf8000810b000422083bd02f2126c2508085097e0ce44ce411187c609ec49b40cb822200040938279088205e409480cb020e3f1c17685bd1d22107a094c001024e11040bc901f0941049e00081790101048e1868de6823b00040bc811d0882002c03988e5020e04b40c9411da18e0002088caf500010436825858682130e6c45640ed9cce3752031c0ed02c6048c0318a1e81e3225404b40ed8a5e3c5c0b18b6c805f35ac0178d5e801f003c0da40e981d20eb2075cd11013609d41ef80811f16124417140e987be0e4c04d8d6504ea363c040800505fe3e2c79b838281cf01c417840dd8e6a11946ee40db8136189c7f8835f0a4244242bb824105b236aa064c4c50fe1030e2b980c8817738dc27c40b5832605dc19a8080813b0f7c04d8092812b023453a409380861dd4247848b07222abc1de408d9a8e004a044c5bf011a04ea043c3bb1e2e058c0058081020e0cd446540858776169400e84a080eb0af401f825e80e705f4879405b8caa05f402d406d867a1f5202dc33d0101013612f803f0306027a024cf031ee1011613a8d8f01022f1401f817708f5000600089b28063002c00280aa8053026c78b8cb502e6134411489988003160c000401d887e317a004cc95001100662c98fa880030004497400989e2465a000c0130062284c000801d0012351c022802900320f44220808b14ea046476a8e3d0d5a1aac0a686ff0e821e1c53c90ab097e2c8c16f819316ce3dfc30a8075068e239c1fa830500420a7a018c001003a00246a380ed008a00640268f0a80032d7400e88ad0002007400484b900621acc21a8d8d00322cc41cf82930726016a018c01d0012000400c81211a8e0122000cfeb00da2e5c000888917ad0006036801d11aa00a40188009000212e400c8237072607941cf8aa517f229246178ccd021901b60098031003a002403684050a6e462a036cfeb00a62c52018c013006200746a38008806300c40368a7500e6))) (q (q (ReplayFast.packedGroup 6 0x2464e40418082000203cc009172d01de0048b8680eb002413e407380120daa036c00906e10196004837280ab00241b640038012000a027c009048500de01b800080930204000404380fa000201ac07f000100be0b18000805b010c00040258012085c58a401f99160e84456892f02da007c00c8251070a009453a800f011a34640278b62804b007c00c82511bea003c61a851d01b1007e1cf8b61001205542a6800f04a20e4c5fc851d0035003e1cf801900122d841ef802d005e0e4c03980251ed201941d0880700a6090c16884e500da01d401a808d1a82021425f800f121e355c4b7400f8012201c1688f691ff2007c0a582930092003a01ac077000200241d083df005a2d84017839300e600947b48065100e1ef4677805304860b442728d910812134402a86871e061e44150804d221e00d202ac65b0c060152032c2cf194e019203bcb61005a0f7c1d0802f072601cc2658083100e014c00480010f7a13946708c9d024a097c040800b033e3cea03acc97005900c600483710686043a016cb61000200241ef8077097e132c03a83a1047e00bc1c98073100e0b3c341867f1b42329415b82b5056600b4535819b170a060c040911b05f500b6000800907be01dc26584bf074208fc017839300e6201c16780231b42320c65282b300620ad433f809f005a04b42c7878c8063000401880ab217601f203bc009074208fc017839300e62d845d8880680eb0e8400d88ac80e7000439c8549008201fa031c0010012018a036c00119a23a448164065800200240ef8e45037a097a031c2391a6e097a02cc001001201d202ac3bd0b660512029c001008207c403f404580120ad415c8372807b0004180806d010100be1ef8c8b18e20004004803d1b2201142688d6107260e7c01783a100aa295402c812d06b6017c121805280b300240884055800200f46c8804509a2008c6b08da107260e7c02a8f090cf6329408182b300c6347202acda108123644017803d00aa3c0c31d812d00be1e4202ac00100120e84011839f1ac200f46c8804509a200bc6d080a901421a1c1e4864d0f22040c02f83bd00f203ec15f807d1e0241a2022c001073e00bc6d080a90812364401e813903563bfc68c81930faa2ec4022808f00a9014e2a38058805f36840178023020500be00083bd07d2014c48184c5007a0e841cf8d61072600bc03c84450812022c2e0806518e2018a032c009047e32746708f3a80c7000400482210369014e0298da080bf15e41d14053807a014c2dd857b077a02dc30281fd073e0e4c2a34053807a3644200840909a2014c2238d2e80b3201c5b040538012018c00040458012000401e8c750ae60fa422e858709a2018c099403d873e322c000800907be12fc0658da109720b1c04683a1080210246b0803d029602a46388f71008a139412182d1001f039c0074045801231c40ed81b4807b12fc81e803d064a2d8201ec00900023a446b084e5193a33846968031077a122c03e401f8f521eb42a787a680332c54004c019012a006453a800921ca37640004009800201ec04d8611000201ec04d8c53000200f4022809b00b20eb414e8f270596007c00485750aee1e4402f40098026352400483bd1ad6014c02fc00100260f7c01180af0162067c69940538026007c1de83df08161aec3c840458002004c04d801f0012352468c807b07be03340218393073243c47dc8ef90eea030415b8363008a068c1de83910aea15dc655841d0b72149c2f680a3015e18dc70b815f011100f600080130136007c1ef80cd001211f401e809702d243c201ec001003e004c23e80590079006600080130136007c1ef80cd06de017c00480590312006423e8053012e0eb439a80dd09a2189c47e814b0f55014e000801f0026006423e805907be026c0668093007b0a4c1d64019958600040c480130136007c1ef80cd0012016400c803d06ee014a01ec00100320164456801f00260334598803d16c900660008013003201cc7488d411a22000400983df0946026c1b7800914262d9c5ae8c4b057e10ac0ba909716450066009839906de00245098f850d4a1c3c38e80010026007c1ef84a3019a002402c88ad14262d945af8b4101320f3400c914480a70eb404e8096807f03940a4401f8026007c5b1803f00ee0dba00fc03f003e2d941c98b41073e2d8401f808d1a322d8c0008059115a0ee40048b5f085e059c525403f80022d8c0048059115a014c1cf839300ca27cc01f8aa315260ee4215842f153e02966a08aa0807f0194029803f154d019602980a516ca00fe1c9839f00ca00fa052c05307262d040048a1300020164456836f073e042c03086a50e1e43345b0405380a60dba04cc09906dd00fe00f803e8133042c07640978002010c3ba8ef9062a01140678c48808b2104557810d008902460cf83de80f702cc000401f80023bfc6fb808d07be346400f406580023f74075403f8002026c00482751b1e020401f82fc808b32b427183a2805b0adc6cc402b8cb6180c05f4029820e048c08040098012004a00fc00101363f7413a80811f16151c2dd857920d500260148b6300ca35945ae836f0002007c0488059115a00240168065023a3b5435286a90e1e1a848668c77005630ac0228af8805700043878059115a0f1c81b8fa90ad62d942958126803f2d841cf817f1661) (ReplayFast.packedGroup 6 0x3bcc02c85110cba000c057800b1a7e1dcc0038097059200ec02a80ef004d001e32e8013003a1162001c001002601e432e85090a22146c02082b5037a00d400885ef03b200cc00f80150cba004c03c801d001a3bcc64b800f054e001c01580a70006005c228401f8a36197428882b50bde004c00e800d008a1f72006c025003e325c006860f003229d41a48021005e12d408c818b1bae06640a686ab0846035402180490e82002c22d83f5000200a40f7402180022d7200fc001001a007c0498021006e010c0a68a7500320094017c119008e0182012c01f125d00860068a750002007c00980190cba01e400e8021015600c4316802f0032004c03c8f030cba0074006800f00ae1eec01f8585004a11646338081065900960228025007a030c2b4403f871e1eba017c5730a3e16a426e8c708043000403c865d001a046c000801f012612d400c8349001a1974010802d812e0114012807505d10086000865d09a21f5a00fc0011e06003432e806700d235cc002801f040e0bcc01a8de705e900360008013001e0054026800d00e62af2006c65d00260134028808d001a023c017806b005a002c020804900f2021c82c80751e66034a006c0010cba004c0268051011a01e430e800d008602b404880211bf60f7c22381a507e2391c18b402180f2003401a808918e20084027400d8cba004c026805100f200dc006800500163f24062803f0a22012a028c001002a003c31c87a31e062ab436f818503b63c04058404d800200540078c9700d204f403b8ada807b0b540134039802a2cc200ec01d007900ae000813f12aa23fc08a8944803b007402883de803f0c4c036400980e20c7a000c0790012000417980b2801300043188ef3001200ac00980190cba3524000863100b2007c01c802501460ba201cc65d1a8200f43ee832d1c0e02140a3831a8057004c32e8d41007a35240008631056a022c02281410fba173c83a401f8026350432e8d49000218c400f804500bd00260048023816a004a004c01301922d9a000c0130012000402e8eee80030134000809d031201b43ec401f801e020c04f843b0045000600484c500021a141168ef3005500060048001001e018c262854300720ef400f857700b5018e2c785cd02f5007e01c8ca508d50006000804d0312359400f809d0fb10136009804d1a92029202ec4071c9d0136009805d009a131429a80010012018c040850d0be1018e009805d0032013426280011a9201b4196405d80ba004c6a4804d098a01b423a800900bf003c01e80830fba00d424e80810be901760268013098a3524554405b85660b546ef400980260f7c02e845f18ea11a43158625002635241de8dfb00b6319c15a82b303261b4c004405d8972004a02dc0f3009a00043128c710b1218ac26a8469001e01ec02c80830da6027a026c3df002500060098d65073201341ef84b901520004315845f08ca37ec2b480530046002c03740018a6a12e46a4806d00021f745dc807b05ed01360268013073214d442f854b008200d2026c575002601341de4027812e0192012c09700b5005603c80a109d6062400a805d011e025401380250171017608f8b5d014213ac34a81131425005600a8037011a023c8c18d19007a042402f80630112026c03e805c80bf15cc02f8d1c816735cc49740a1816e006e03c8d1916ce062405080950a9a006a050c1091a32023401e803700c6005403e91830112010c02e8cd300a6028404d80b30bf102de64d807918e2016405b82a70272031478080891f6502de03f892e812b025468c803d016e2d845b285f90ab631c205bcd19007a1ffc5af864116cd012e029804a816b003c59840798b0624bc03c8251003101e607c807880e301c405640b38cba1ce42d18d1d03ee1f7482585bf09a200bc09940b180a602ba040c2b5056601d2031c0370069013e04d80628097012c027405d80ba22b203ec0e31159005600a88ac806f00dc4564031831200c200dc01b0031007600e81a080f702c40ae40038376000a03bc26b000501ce2f9800280bb00dc02e406b805e01aa02dc2d100c9015e1ef8399010201f4016848f017a01f45ab83bc803b007402d40518912124480f8048800701dc0078002809b0eec281810d07bd008e63a80ae803f025c16a8072801f322c4978019009a10140078d090a6e3abc028400f81660134007801f04a245ac20285070a32305c7028e0c803f0134202800f0a3a02d400f911d00a1007e011839f003e06241d08cd500f6015c16681d8816b003c02684050046007c0c483a1001a07447c880f1119a010a059c04d080a0e4c011800f016602d406880c703a23e4205ac04d1a223422059c00f072602d41de84df016610141cf80e11cd6393c20d40b5886a0f82059c4050726003c6fd8e4f015101361c9839f16c2007c1d088ad009a34e434f86a71daa2d72026c00f1fd614741248ae8800330f400040098012013400040b1816a000202dc05b000102be004825f000102b68618000810f021c00040ab801202ec00040a9836e0002053c0090159005e0048016814700248ab40a18012388a04fc31500010276004881881370024698409980121e9204bc67d0001024e004821c811f3c5c000408b84da0002044caeb00010216004911a8107442c00040819df2000203fc009200101f63ba800080f7)) (q (ReplayFast.packedGroup 2 0x19740098079001a3bcc001801b003200b400c80130006006c6ab8a748007000c006858f00f1000e009800d0cba01e4779851b0a2200740038003000a075c01a8043015e02040058045013206740478008801719742f78458800f19740098079003a0034779805319b202bc01b804b05a21f72001c00d00f2) (ReplayFast.packedGroup 1 0x36f00062d9c011800514ea000400384eb16ba046434a400780fe3e7c03c40058026000400780388007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25280 : (runProg 6 (evenMask 217) (s25280,get4 s25280 0) p25280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h8 h21 h36 h38 h44 h56 h72 h74 h85 h86 h102 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u69 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u22 := (R (R (R (R (R Z4809 u8 8) u56 56) u72 72) u86 86) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have good : Claims4 f s25280 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4902 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z7311,Z985,Z985⟩,⟨(R u74 Z2152 74),Z7790,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R (R Z6772 u44 44) u108 108),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R Z1198 u85 85),(R (R Z7422 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2404,Z3303⟩,⟨⟨(R Z666 u69 69),(R (R Z6925 u44 44) u108 108),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u22 Z1511 22),(R (R Z7551 u44 44) u108 108),(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2568,Z3613⟩,⟨⟨Z772,Z7033,Z772,Z772⟩,⟨(R u100 Z1752 100),(R (R Z7630 u21 21) u85 85),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u22 Z2760 22),Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z5183 u56 56) u120 120),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1019,Z7333,Z1019,Z1019⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7820 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z3195⟩,⟨⟨(R u74 Z498 74),Z6803,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1344,(R (R Z7469 u44 44) u108 108),Z1344,Z1344⟩,(R Z2434 u103 103),Z3353⟩,⟨⟨Z695,Z6954,Z695,Z695⟩,⟨(R Z1552 u86 86),(R (R Z7579 u21 21) u85 85),(R Z1552 u86 86),(R Z1552 u86 86)⟩,Z2588,Z3670⟩,⟨⟨Z809,Z7083,Z809,Z809⟩,⟨(R u100 Z1857 100),Z7676,(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2831 u56 56),(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1039,Z7373,Z1039,Z1039⟩,⟨(R u101 Z2317 101),Z7843,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3219⟩,⟨⟨(R u91 Z541 91),(R (R Z6832 u44 44) u108 108),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1401 27),(R (R Z7493 u21 21) u85 85),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2470,Z3434⟩,⟨⟨Z713,Z6976,Z713,Z713⟩,⟨Z1606,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z1606,Z1606⟩,Z2639,Z3746⟩,⟨⟨(R u65 Z872 65),(R (R Z7111 u44 44) u108 108),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1960 37),Z7721,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R Z5864 u56 56) u120 120),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨Z1157,Z7405,Z1157,Z1157⟩,Z2359,Z3267⟩,⟨⟨Z596,Z6877,Z596,Z596⟩,⟨(R (R Z1469 u21 21) u25 25),Z7528,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,(R u121 Z2523 121),Z3514⟩,⟨⟨Z751,Z7007,Z751,Z751⟩,⟨Z1648,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z1648,Z1648⟩,(R u100 Z2687 100),Z3792⟩,⟨⟨(R Z934 u86 86),(R (R Z7156 u44 44) u108 108),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u57 Z2067 57),Z7757,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z3073 u44 44) u59 59),(R (R Z4869 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5069 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R (R Z7320 u21 21) u85 85),Z999,Z999⟩,⟨(R u74 Z2163 74),(R (R Z7799 u44 44) u108 108),(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z6782,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u22 Z1202 22),Z7440,(R u22 Z1202 22),(R u22 Z1202 22)⟩,Z2411,(R Z3314 u120 120)⟩,⟨⟨Z671,Z6931,Z671,Z671⟩,⟨Z1530,Z7560,Z1530,Z1530⟩,Z2574,Z3635⟩,⟨⟨Z777,Z7056,Z777,Z777⟩,⟨(R (R Z1787 u33 33) u36 36),Z7646,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5281 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z7341,Z1026,Z1026⟩,⟨(R u37 Z2284 37),(R (R Z7824 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3200⟩,⟨⟨(R u74 Z504 74),(R (R Z6808 u21 21) u85 85),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1351,(R (R Z7473 u44 44) u108 108),Z1351,Z1351⟩,Z2439,Z3375⟩,⟨⟨Z701,(R (R Z6961 u21 21) u85 85),Z701,Z701⟩,⟨(R u27 Z1570 27),(R (R Z7584 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2593,Z3692⟩,⟨⟨Z816,Z7094,Z816,Z816⟩,⟨(R (R u100 Z1866 100) u108 108),Z7695,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,(R (R Z2853 u103 103) u120 120),(R (R Z4763 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z5747 u56 56) u120 120),Z139,Z139⟩,⟨(R u22 Z1107 22),(R (R Z7380 u44 44) u108 108),(R u22 Z1107 22),(R u22 Z1107 22)⟩,Z2329,Z3239⟩,⟨⟨(R u91 Z550 91),Z6837,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1421 91),(R (R Z7497 u21 21) u85 85),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2477,Z3443⟩,⟨⟨Z717,(R (R Z6985 u44 44) u108 108),Z717,Z717⟩,⟨Z1626,(R (R Z7602 u21 21) u85 85),Z1626,Z1626⟩,(R Z2645 u123 123),Z3754⟩,⟨⟨(R u22 Z890 22),(R (R Z7121 u44 44) u108 108),(R u22 Z890 22),(R u22 Z890 22)⟩,⟨(R u37 Z1970 37),(R (R Z7734 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2954 57),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102),Z6717,(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102),(R (R (R (R Z297 u69 69) u72 72) u86 86) u102 102)⟩,⟨(R Z1169 u21 21),Z7409,(R Z1169 u21 21),(R Z1169 u21 21)⟩,Z2371,Z3274⟩,⟨⟨Z608,Z6883,Z608,Z608⟩,⟨Z1489,(R (R Z7532 u44 44) u108 108),Z1489,Z1489⟩,(R Z2537 u97 97),Z3539⟩,⟨⟨Z755,(R (R Z7018 u44 44) u108 108),Z755,Z755⟩,⟨Z1652,(R (R Z7618 u21 21) u85 85),Z1652,Z1652⟩,(R Z2695 u120 120),Z3816⟩,⟨⟨(R u27 Z941 27),Z7167,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2096 121),Z7765,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3089,(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z5134 u56 56) u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1005,(R (R Z7324 u21 21) u85 85),Z1005,Z1005⟩,⟨(R (R Z2193 u44 44) u59 59),Z7803,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z3172⟩,⟨⟨(R u65 Z447 65),Z6789,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1232,Z7448,Z1232,Z1232⟩,Z2418,Z3319⟩,⟨⟨Z679,Z6940,Z679,Z679⟩,⟨Z1539,(R (R Z7569 u21 21) u85 85),Z1539,Z1539⟩,Z2580,Z3644⟩,⟨⟨Z789,Z7068,Z789,Z789⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7667 u44 44) u108 108),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2806,Z3886⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5399 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1030,Z7347,Z1030,Z1030⟩,⟨(R u37 Z2294 37),(R (R Z7828 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3204⟩,⟨⟨(R u74 Z509 74),(R (R Z6813 u21 21) u85 85),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7478,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2449,Z3382⟩,⟨⟨Z705,(R (R Z6965 u21 21) u85 85),Z705,Z705⟩,⟨(R u91 Z1585 91),(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2616 u59 59),Z3708⟩,⟨⟨(R Z825 u72 72),(R (R Z7099 u21 21) u85 85),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R u100 Z1870 100) u108 108),(R (R Z7712 u44 44) u108 108),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,(R Z2858 u103 103),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R (R Z5812 u56 56) u120 120),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u22 Z1111 22),Z7386,(R u22 Z1111 22),(R u22 Z1111 22)⟩,Z2345,Z3257⟩,⟨⟨(R u91 Z558 91),(R (R Z6864 u44 44) u108 108),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1425 91),Z7506,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2484 u108 108),Z3463⟩,⟨⟨Z728,Z6993,Z728,Z728⟩,⟨Z1640,(R (R Z7606 u21 21) u85 85),Z1640,Z1640⟩,Z2651,Z3775⟩,⟨⟨Z918,(R (R Z7130 u44 44) u108 108),Z918,Z918⟩,⟨(R u37 Z1974 37),(R (R Z7748 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2976 121),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z6727,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1182,(R (R Z7414 u21 21) u85 85),Z1182,Z1182⟩,(R Z2380 u102 102),(R Z3285 u56 56)⟩,⟨⟨Z621,(R (R Z6894 u44 44) u108 108),Z621,Z621⟩,⟨(R (R Z1499 u85 85) u89 89),Z7541,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2553,Z3572⟩,⟨⟨Z760,Z7022,Z760,Z760⟩,⟨Z1656,(R (R Z7622 u21 21) u85 85),Z1656,Z1656⟩,(R u37 Z2714 37),Z3830⟩,⟨⟨(R u91 Z967 91),Z7296,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u121 Z2109 121),Z7774,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3101 u108 108) u123 123),(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5165,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,(R (R Z7328 u21 21) u85 85),Z1009,Z1009⟩,⟨Z2214,Z7811,Z2214,Z2214⟩,Z3186⟩,⟨⟨(R u74 Z491 74),Z6795,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z7464,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,(R Z2429 u103 103),Z3337⟩,⟨⟨Z686,Z6948,Z686,Z686⟩,⟨(R Z1548 u86 86),(R (R Z7573 u21 21) u85 85),(R Z1548 u86 86),(R Z1548 u86 86)⟩,Z2584,Z3661⟩,⟨⟨(R Z803 u8 8),Z7076,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u100 Z1850 100),(R (R Z7671 u44 44) u108 108),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z2824,(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5413 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1034,Z7351,Z1034,Z1034⟩,⟨(R u101 Z2310 101),(R (R Z7832 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3208⟩,⟨⟨(R u27 Z522 27),(R (R Z6817 u21 21) u85 85),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R (R Z7489 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2463,Z3390⟩,⟨⟨(R u74 Z709 74),(R (R Z6969 u21 21) u85 85),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1592 91),(R (R Z7594 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2626,Z3721⟩,⟨⟨(R Z829 u72 72),(R (R Z7103 u21 21) u85 85),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R Z7717 u44 44) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,(R u121 Z2933 121),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5849 u56 56) u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u22 Z1115 22),(R (R Z7398 u21 21) u85 85),(R u22 Z1115 22),(R u22 Z1115 22)⟩,(R Z2353 u38 38),(R Z3262 u123 123)⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z6868 u44 44) u108 108),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1429 91),Z7520,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u57 Z2490 57),Z3475⟩,⟨⟨Z742,Z6997,Z742,Z742⟩,⟨Z1644,(R (R Z7610 u21 21) u85 85),Z1644,Z1644⟩,(R (R Z2672 u36 36) u56 56),Z3784⟩,⟨⟨(R Z930 u86 86),(R (R Z7152 u44 44) u108 108),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z7752 u44 44) u108 108),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2980 121),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z343,Z6744,Z343,Z343⟩,⟨Z1194,(R (R Z7418 u21 21) u85 85),Z1194,Z1194⟩,Z2389,Z3294⟩,⟨⟨Z647,Z6917,Z647,Z647⟩,⟨Z1506,(R (R Z7547 u44 44) u108 108),Z1506,Z1506⟩,Z2558,Z3579⟩,⟨⟨Z765,Z7027,Z765,Z765⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z7626 u21 21) u85 85),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,(R u101 Z2738 101),Z3839⟩,⟨⟨(R u91 Z977 91),Z7304,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2134,(R (R Z7779 u44 44) u108 108),Z2134,Z2134⟩,(R u57 Z3118 57),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z4903 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,⟨Z989,(R (R Z7313 u44 44) u108 108),Z989,Z989⟩,⟨Z2160,Z7794,Z2160,Z2160⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z6775,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1199,(R (R Z7427 u44 44) u108 108),Z1199,Z1199⟩,Z2406,Z3309⟩,⟨⟨(R Z668 u69 69),Z6926,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u22 Z1515 22),Z7552,(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2570,Z3620⟩,⟨⟨Z773,Z7036,Z773,Z773⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z7632 u21 21) u85 85),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,(R (R Z2774 u38 38) u56 56),Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5187 u56 56) u120 120),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1021,(R (R Z7336 u44 44) u108 108),Z1021,Z1021⟩,⟨Z2276,(R (R Z7821 u44 44) u108 108),Z2276,Z2276⟩,Z3196⟩,⟨⟨(R u74 Z499 74),Z6805,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u74 Z1345 74),(R (R Z7470 u44 44) u108 108),(R u74 Z1345 74),(R u74 Z1345 74)⟩,Z2435,Z3359⟩,⟨⟨(R u74 Z698 74),Z6957,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2589,Z3689⟩,⟨⟨Z810,Z7084,Z810,Z810⟩,⟨(R u100 Z1860 100),Z7680,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2845,(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5676 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1040,(R (R Z7377 u44 44) u108 108),Z1040,Z1040⟩,⟨(R u101 Z2320 101),Z7846,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3231⟩,⟨⟨(R u91 Z544 91),Z6833,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1402 27),(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2471,Z3437⟩,⟨⟨(R u74 Z714 74),Z6978,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1620,(R (R Z7599 u21 21) u85 85),Z1620,Z1620⟩,(R Z2641 u123 123),Z3749⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z7115,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1961 37),Z7723,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2947 57),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R (R Z5869 u56 56) u120 120),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨Z1158,Z7406,Z1158,Z1158⟩,Z2361,Z3268⟩,⟨⟨(R u74 Z602 74),Z6878,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1470 u25 25),Z7529,(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R u121 Z2525 121),Z3527⟩,⟨⟨Z752,Z7012,Z752,Z752⟩,⟨Z1649,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z1649,Z1649⟩,Z2688,Z3799⟩,⟨⟨(R Z935 u86 86),(R (R Z7157 u44 44) u108 108),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u57 Z2070 57),Z7758,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z3074 u59 59),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R (R Z7321 u21 21) u85 85),Z1001,Z1001⟩,⟨(R Z2164 u108 108),(R (R Z7800 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z6785,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1206,Z7441,Z1206,Z1206⟩,Z2412,(R Z3315 u120 120)⟩,⟨⟨Z673,(R (R Z6933 u21 21) u85 85),Z673,Z673⟩,⟨Z1533,Z7562,Z1533,Z1533⟩,Z2577,Z3639⟩,⟨⟨Z778,Z7057,Z778,Z778⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7653 u44 44) u108 108),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5294 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1027,Z7343,Z1027,Z1027⟩,⟨(R u37 Z2285 37),(R (R Z7825 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3201⟩,⟨⟨(R u74 Z506 74),(R (R Z6810 u21 21) u85 85),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u74 Z1352 74),Z7474,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2443,Z3376⟩,⟨⟨(R u74 Z702 74),(R (R Z6962 u21 21) u85 85),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1571 27),(R (R Z7585 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2594,Z3694⟩,⟨⟨Z819,(R (R Z7095 u21 21) u85 85),Z819,Z819⟩,⟨(R u100 Z1867 100),(R (R Z7698 u44 44) u108 108),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R (R Z2855 u103 103) u120 120),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5749 u56 56) u120 120),Z141,Z141⟩,⟨(R u22 Z1108 22),(R (R Z7382 u44 44) u108 108),(R u22 Z1108 22),(R u22 Z1108 22)⟩,Z2336,Z3245⟩,⟨⟨(R u91 Z554 91),Z6859,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1422 91),(R (R Z7498 u21 21) u85 85),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2481,Z3451⟩,⟨⟨Z721,Z6986,Z721,Z721⟩,⟨Z1634,(R (R Z7603 u21 21) u85 85),Z1634,Z1634⟩,(R Z2646 u123 123),Z3756⟩,⟨⟨(R u22 Z896 22),Z7122,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u37 Z1971 37),Z7740,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2973 121),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),(R (R Z6718 u21 21) u85 85),(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,⟨(R Z1170 u21 21),Z7410,(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2376 u102 102),Z3276⟩,⟨⟨(R Z616 u108 108),Z6887,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7535,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2541,Z3540⟩,⟨⟨Z757,(R (R Z7019 u44 44) u108 108),Z757,Z757⟩,⟨Z1653,(R (R Z7619 u21 21) u85 85),Z1653,Z1653⟩,Z2700,Z3820⟩,⟨⟨(R u27 Z945 27),Z7172,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2100 121),Z7768,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3096,(R (R Z4882 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5145,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),Z1006,Z1006⟩,⟨(R (R Z2194 u44 44) u59 59),Z7804,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,Z3173⟩,⟨⟨(R u65 Z450 65),Z6790,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z7454 u44 44) u108 108),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,Z2421,Z3321⟩,⟨⟨Z680,Z6941,Z680,Z680⟩,⟨Z1542,(R (R Z7570 u21 21) u85 85),Z1542,Z1542⟩,Z2581,Z3645⟩,⟨⟨Z790,(R (R Z7069 u21 21) u85 85),Z790,Z790⟩,⟨(R u100 Z1845 100),(R (R Z7668 u44 44) u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2817,Z3890⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5404 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,Z7348,Z1031,Z1031⟩,⟨(R u37 Z2296 37),(R (R Z7829 u44 44) u108 108),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3205⟩,⟨⟨(R u74 Z510 74),(R (R Z6814 u21 21) u85 85),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1379 91),Z7481,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2450,Z3384⟩,⟨⟨Z706,(R (R Z6966 u21 21) u85 85),Z706,Z706⟩,⟨(R u91 Z1586 91),(R (R Z7591 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2618 u59 59),Z3713⟩,⟨⟨Z826,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z826,Z826⟩,⟨(R u37 Z1879 37),(R (R Z7713 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z5813 u56 56) u120 120),Z175,Z175⟩,⟨(R u22 Z1112 22),Z7387,(R u22 Z1112 22),(R u22 Z1112 22)⟩,Z2348,(R Z3258 u123 123)⟩,⟨⟨Z560,(R (R Z6865 u44 44) u108 108),Z560,Z560⟩,⟨(R u91 Z1426 91),Z7512,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2485,Z3465⟩,⟨⟨Z733,(R (R Z6994 u44 44) u108 108),Z733,Z733⟩,⟨Z1641,(R (R Z7607 u21 21) u85 85),Z1641,Z1641⟩,Z2656,Z3776⟩,⟨⟨Z924,Z7133,Z924,Z924⟩,⟨Z2011,(R (R Z7749 u44 44) u108 108),Z2011,Z2011⟩,(R u121 Z2977 121),(R (R Z4847 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z6730,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1183,(R (R Z7415 u21 21) u85 85),Z1183,Z1183⟩,(R Z2381 u102 102),(R Z3288 u56 56)⟩,⟨⟨Z622,Z6896,Z622,Z622⟩,⟨Z1500,Z7543,Z1500,Z1500⟩,Z2554,Z3574⟩,⟨⟨Z761,Z7023,Z761,Z761⟩,⟨Z1657,(R (R Z7623 u21 21) u85 85),Z1657,Z1657⟩,(R u101 Z2729 101),Z3833⟩,⟨⟨(R u91 Z970 91),(R (R Z7300 u44 44) u108 108),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z2112 u97 97),(R (R Z7776 u44 44) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R (R Z3102 u108 108) u123 123),(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5171,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1011,(R (R Z7329 u21 21) u85 85),Z1011,Z1011⟩,⟨(R (R Z2217 u108 108) u123 123),Z7812,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z3192⟩,⟨⟨(R u74 Z495 74),Z6798,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z7465,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R Z2430 u103 103),Z3341⟩,⟨⟨Z687,Z6949,Z687,Z687⟩,⟨Z1549,(R (R Z7575 u21 21) u85 85),Z1549,Z1549⟩,Z2585,Z3663⟩,⟨⟨Z804,Z7078,Z804,Z804⟩,⟨(R u100 Z1851 100),(R (R Z7672 u44 44) u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2827 u56 56),(R (R Z4751 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5538 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,Z7356,Z1035,Z1035⟩,⟨(R u101 Z2311 101),Z7833,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3209⟩,⟨⟨(R u27 Z524 27),Z6819,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1388 91),(R (R Z7490 u21 21) u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2464,Z3401⟩,⟨⟨(R u74 Z710 74),(R (R Z6970 u21 21) u85 85),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u91 Z1596 91),(R (R Z7595 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2627,Z3722⟩,⟨⟨Z830,(R (R Z7104 u21 21) u85 85),Z830,Z830⟩,⟨(R u101 Z1901 101),Z7718,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2939 121),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z5853 u56 56) u120 120),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u22 (R Z1117 u21 21) 22),Z7400,(R u22 (R Z1117 u21 21) 22),(R u22 (R Z1117 u21 21) 22)⟩,(R Z2355 u38 38),(R Z3263 u123 123)⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z6869,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1430 91),(R (R Z7524 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u57 Z2499 57),Z3508⟩,⟨⟨Z744,Z6999,Z744,Z744⟩,⟨Z1645,(R (R Z7611 u21 21) u85 85),Z1645,Z1645⟩,(R u100 Z2676 100),Z3786⟩,⟨⟨(R Z931 u86 86),(R (R Z7153 u44 44) u108 108),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7753 u44 44) u108 108),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2981 121),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z6745,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z7419 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2392,Z3296⟩,⟨⟨Z648,(R (R Z6919 u21 21) u85 85),Z648,Z648⟩,⟨Z1507,(R (R Z7548 u44 44) u108 108),Z1507,Z1507⟩,Z2560,Z3589⟩,⟨⟨Z768,Z7029,Z768,Z768⟩,⟨(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R Z7627 u21 21) u85 85),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38)⟩,(R u101 Z2740 101),Z3840⟩,⟨⟨(R u91 Z979 91),(R (R Z7307 u21 21) u85 85),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z7780 u44 44) u108 108),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,(R u121 Z3132 121),(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5065,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z7314,Z992,Z992⟩,⟨(R u74 Z2161 74),(R (R Z7797 u44 44) u108 108),(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z3143 121)⟩,⟨⟨Z406,Z6779,Z406,Z406⟩,⟨(R Z1200 u85 85),(R (R Z7437 u44 44) u108 108),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2407,(R Z3311 u120 120)⟩,⟨⟨(R Z669 u69 69),Z6927,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1523,Z7554,Z1523,Z1523⟩,Z2571,Z3632⟩,⟨⟨Z774,Z7054,Z774,Z774⟩,⟨Z1765,(R (R Z7636 u44 44) u108 108),Z1765,Z1765⟩,Z2784,Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5188 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,Z7339,Z1022,Z1022⟩,⟨(R u37 Z2278 37),(R (R Z7822 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3198⟩,⟨⟨(R u74 Z501 74),(R (R Z6806 u21 21) u85 85),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u74 Z1347 74),(R (R Z7471 u44 44) u108 108),(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2437,Z3372⟩,⟨⟨Z699,(R (R Z6959 u21 21) u85 85),Z699,Z699⟩,⟨(R u27 Z1565 27),(R (R Z7582 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2590,Z3690⟩,⟨⟨Z813,(R (R Z7088 u44 44) u108 108),Z813,Z813⟩,⟨(R u100 Z1863 100),Z7691,(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2847,(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5703 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1041,(R (R Z7378 u44 44) u108 108),Z1041,Z1041⟩,⟨(R u101 Z2322 101),Z7848,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u91 Z546 91),Z6835,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1403 27),(R (R Z7495 u21 21) u85 85),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2475,Z3439⟩,⟨⟨(R u74 Z715 74),Z6982,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1621,(R (R Z7600 u21 21) u85 85),Z1621,Z1621⟩,(R Z2642 u123 123),Z3750⟩,⟨⟨Z883,Z7116,Z883,Z883⟩,⟨(R u37 Z1962 37),Z7724,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2948 57),(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5870 u56 56) u120 120),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1167,Z7407,Z1167,Z1167⟩,Z2367,Z3270⟩,⟨⟨(R u74 Z603 74),Z6880,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,Z7530,Z1476,Z1476⟩,(R u121 Z2529 121),Z3530⟩,⟨⟨Z753,(R (R Z7016 u44 44) u108 108),Z753,Z753⟩,⟨Z1650,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z1650,Z1650⟩,(R u100 Z2689 100),Z3811⟩,⟨⟨Z936,Z7158,Z936,Z936⟩,⟨(R u57 Z2074 57),Z7761,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R Z3075 u44 44) u59 59),(R (R Z4874 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5084 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R (R Z7322 u21 21) u85 85),Z1002,Z1002⟩,⟨Z2170,(R (R Z7801 u44 44) u108 108),Z2170,Z2170⟩,Z3155⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z6786 u44 44) u108 108),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u22 Z1212 22),(R (R Z7446 u44 44) u108 108),(R u22 Z1212 22),(R u22 Z1212 22)⟩,Z2414,(R Z3316 u120 120)⟩,⟨⟨Z674,Z6935,Z674,Z674⟩,⟨Z1536,(R (R Z7567 u21 21) u85 85),Z1536,Z1536⟩,Z2578,Z3641⟩,⟨⟨Z780,(R (R Z7061 u44 44) u108 108),Z780,Z780⟩,⟨(R u100 Z1799 100),Z7658,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2804 u86 86) u102 102),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5308 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1028,Z7344,Z1028,Z1028⟩,⟨(R u37 Z2290 37),(R (R Z7826 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3202⟩,⟨⟨(R u74 Z507 74),(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u74 Z1353 74),Z7475,(R u74 Z1353 74),(R u74 Z1353 74)⟩,Z2444,Z3378⟩,⟨⟨(R u74 Z703 74),(R (R Z6963 u21 21) u85 85),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1580 91),(R (R Z7586 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2600,Z3696⟩,⟨⟨Z822,(R (R Z7096 u21 21) u85 85),Z822,Z822⟩,⟨(R (R u100 Z1868 100) u108 108),Z7700,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,(R (R Z2856 u103 103) u120 120),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R Z5807 u56 56) u120 120),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u22 Z1109 22),Z7383,(R u22 Z1109 22),(R u22 Z1109 22)⟩,Z2341,Z3246⟩,⟨⟨(R u91 Z555 91),Z6860,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1423 91),(R (R Z7499 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2482 u108 108),Z3452⟩,⟨⟨Z724,Z6987,Z724,Z724⟩,⟨Z1635,(R (R Z7604 u21 21) u85 85),Z1635,Z1635⟩,Z2647,Z3757⟩,⟨⟨Z911,Z7124,Z911,Z911⟩,⟨(R u37 Z1972 37),Z7742,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2974 121),(R (R Z4842 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,Z6721,Z300,Z300⟩,⟨Z1180,(R (R Z7412 u21 21) u85 85),Z1180,Z1180⟩,(R Z2377 u102 102),Z3277⟩,⟨⟨Z618,(R (R Z6888 u21 21) u85 85),Z618,Z618⟩,⟨(R (R Z1495 u85 85) u89 89),Z7537,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2544,Z3542⟩,⟨⟨Z758,(R (R Z7020 u44 44) u108 108),Z758,Z758⟩,⟨Z1654,(R (R Z7620 u21 21) u85 85),Z1654,Z1654⟩,(R u37 Z2703 37),Z3823⟩,⟨⟨(R u27 Z954 27),Z7293,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2102 121),(R (R Z7769 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3099 u108 108) u123 123),(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5146,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1007,(R (R Z7326 u21 21) u85 85),Z1007,Z1007⟩,⟨Z2207,Z7807,Z2207,Z2207⟩,Z3174⟩,⟨⟨(R u74 Z486 74),Z6792,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1249 u86 86) u120 120),Z7462,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,Z2424,Z3322⟩,⟨⟨Z681,Z6942,Z681,Z681⟩,⟨Z1545,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z1545,Z1545⟩,Z2582,Z3649⟩,⟨⟨(R Z799 u8 8),Z7071,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u100 Z1847 100),(R (R Z7669 u44 44) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2819,Z3891⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5408 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1032,Z7349,Z1032,Z1032⟩,⟨(R u101 Z2304 101),(R (R Z7830 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3206⟩,⟨⟨(R u74 Z511 74),(R (R Z6815 u21 21) u85 85),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1380 91),Z7482,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2451,Z3385⟩,⟨⟨Z707,(R (R Z6967 u21 21) u85 85),Z707,Z707⟩,⟨(R u91 Z1590 91),(R (R Z7592 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2621,Z3716⟩,⟨⟨(R Z827 u72 72),(R (R Z7101 u21 21) u85 85),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1880 37),(R (R Z7714 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2931 121),(R (R Z4776 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z5847 u56 56) u120 120),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u22 Z1113 22),Z7388,(R u22 Z1113 22),(R u22 Z1113 22)⟩,(R Z2350 u38 38),(R Z3259 u123 123)⟩,⟨⟨Z565,(R (R Z6866 u44 44) u108 108),Z565,Z565⟩,⟨(R u91 Z1427 91),(R (R Z7515 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2486 u108 108),Z3470⟩,⟨⟨Z737,Z6995,Z737,Z737⟩,⟨Z1642,(R (R Z7608 u21 21) u85 85),Z1642,Z1642⟩,Z2662,Z3780⟩,⟨⟨Z925,Z7136,Z925,Z925⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R Z7750 u44 44) u108 108),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2978 121),(R (R Z4848 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6735 u21 21) u85 85),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1184,(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),Z1184,Z1184⟩,Z2382,Z3291⟩,⟨⟨(R Z640 u5 5),Z6897,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u22 Z1502 22),Z7544,(R u22 Z1502 22),(R u22 Z1502 22)⟩,Z2555,Z3575⟩,⟨⟨Z763,Z7024,Z763,Z763⟩,⟨Z1658,(R (R Z7624 u21 21) u85 85),Z1658,Z1658⟩,(R u101 Z2732 101),Z3835⟩,⟨⟨(R u91 Z971 91),Z7301,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2117,(R (R Z7777 u44 44) u108 108),Z2117,Z2117⟩,(R (R Z3103 u108 108) u123 123),(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5174 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,(R (R Z7330 u21 21) u85 85),Z1016,Z1016⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7818 u44 44) u108 108),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z3193⟩,⟨⟨(R u74 Z496 74),(R (R Z6799 u44 44) u108 108),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),Z7467,(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,(R Z2432 u103 103),Z3351⟩,⟨⟨Z691,(R (R Z6952 u44 44) u108 108),Z691,Z691⟩,⟨(R Z1550 u86 86),(R (R Z7576 u21 21) u85 85),(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2586,Z3665⟩,⟨⟨Z806,Z7079,Z806,Z806⟩,⟨(R u100 Z1854 100),Z7674,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2829 u56 56),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5583 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,Z7361,Z1037,Z1037⟩,⟨(R u101 Z2313 101),Z7836,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3210⟩,⟨⟨(R u27 Z528 27),(R (R Z6822 u44 44) u108 108),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1390 91),(R (R Z7491 u21 21) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2465,Z3403⟩,⟨⟨Z711,Z6972,Z711,Z711⟩,⟨(R u91 Z1597 91),(R (R Z7596 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2630,Z3724⟩,⟨⟨(R u65 Z859 65),(R (R Z7105 u21 21) u85 85),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z7719,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,(R u121 Z2940 121),(R (R Z4783 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5857 u56 56) u120 120),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1148,Z7403,Z1148,Z1148⟩,Z2356,Z3264⟩,⟨⟨(R u74 Z592 74),Z6870,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1446,Z7525,Z1446,Z1446⟩,(R u121 Z2516 121),Z3509⟩,⟨⟨Z745,Z7000,Z745,Z745⟩,⟨Z1646,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z1646,Z1646⟩,Z2677,Z3789⟩,⟨⟨(R Z932 u86 86),(R (R Z7154 u44 44) u108 108),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7754,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2982 121),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z6765,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R Z1196 u85 85),(R (R Z7420 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2401,Z3300⟩,⟨⟨Z654,Z6921,Z654,Z654⟩,⟨(R u22 Z1508 22),(R (R Z7549 u44 44) u108 108),(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2561,Z3596⟩,⟨⟨Z770,Z7030,Z770,Z770⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R Z7628 u21 21) u85 85),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38)⟩,(R Z2748 u85 85),Z3854⟩,⟨⟨(R u91 Z980 91),Z7309,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2148,(R (R Z7781 u44 44) u108 108),Z2148,Z2148⟩,(R u121 Z3136 121),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5066,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z995,Z7315,Z995,Z995⟩,⟨(R u74 Z2162 74),(R (R Z7798 u44 44) u108 108),(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R (R Z6780 u21 21) u85 85),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨Z1201,Z7438,Z1201,Z1201⟩,Z2409,(R Z3312 u120 120)⟩,⟨⟨(R Z670 u69 69),Z6928,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1527,Z7555,Z1527,Z1527⟩,Z2573,Z3633⟩,⟨⟨Z775,(R (R Z7055 u21 21) u85 85),Z775,Z775⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7645 u44 44) u108 108),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R (R Z2800 u102 102) u120 120),Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z5189 u56 56) u120 120),Z88,Z88⟩,⟨Z1025,Z7340,Z1025,Z1025⟩,⟨(R u37 Z2281 37),(R (R Z7823 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3199⟩,⟨⟨(R u74 Z502 74),(R (R Z6807 u21 21) u85 85),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u74 Z1350 74),(R (R Z7472 u44 44) u108 108),(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2438,Z3373⟩,⟨⟨Z700,(R (R Z6960 u21 21) u85 85),Z700,Z700⟩,⟨(R u27 Z1566 27),(R (R Z7583 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2591,Z3691⟩,⟨⟨Z815,Z7092,Z815,Z815⟩,⟨(R (R u100 Z1865 100) u108 108),Z7693,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,Z2850,(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5734 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1106 22),(R (R Z7379 u44 44) u108 108),(R u22 Z1106 22),(R u22 Z1106 22)⟩,Z2325,(R Z3234 u59 59)⟩,⟨⟨(R u91 Z548 91),Z6836,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1404 27),(R (R Z7496 u21 21) u85 85),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2476,Z3441⟩,⟨⟨(R u74 Z716 74),Z6983,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1622,(R (R Z7601 u21 21) u85 85),Z1622,Z1622⟩,(R Z2644 u123 123),Z3752⟩,⟨⟨Z887,Z7118,Z887,Z887⟩,⟨(R u37 Z1969 37),Z7727,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2949 57),(R (R Z4827 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102),(R (R Z5871 u56 56) u120 120),(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102),(R (R (R (R Z296 u69 69) u72 72) u86 86) u102 102)⟩,⟨Z1168,Z7408,Z1168,Z1168⟩,Z2368,Z3271⟩,⟨⟨(R u74 Z605 74),Z6882,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1483,Z7531,Z1483,Z1483⟩,(R u121 Z2532 121),Z3538⟩,⟨⟨Z754,(R (R Z7017 u44 44) u108 108),Z754,Z754⟩,⟨Z1651,(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),Z1651,Z1651⟩,(R u100 Z2693 100),Z3813⟩,⟨⟨(R u27 Z938 27),Z7160,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u121 Z2093 121),Z7762,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z3076 u44 44) u59 59),(R (R Z4876 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5111 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,(R (R Z7323 u21 21) u85 85),Z1003,Z1003⟩,⟨Z2188,(R (R Z7802 u44 44) u108 108),Z2188,Z2188⟩,Z3158⟩,⟨⟨(R u65 Z443 65),Z6787,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z7447,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2415,Z3317⟩,⟨⟨Z675,(R (R Z6939 u44 44) u108 108),Z675,Z675⟩,⟨Z1538,(R (R Z7568 u21 21) u85 85),Z1538,Z1538⟩,Z2579,Z3642⟩,⟨⟨Z781,Z7065,Z781,Z781⟩,⟨(R u100 Z1801 100),(R (R Z7660 u44 44) u108 108),(R u100 Z1801 100),(R u100 Z1801 100)⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5386 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R (R Z7346 u44 44) u108 108),Z1029,Z1029⟩,⟨(R u37 Z2291 37),(R (R Z7827 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3203⟩,⟨⟨(R u74 Z508 74),(R (R Z6812 u21 21) u85 85),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R Z1355 u89 89),Z7476,(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2445,Z3380⟩,⟨⟨(R u74 Z704 74),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1584 91),(R (R Z7588 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2606,Z3707⟩,⟨⟨(R Z824 u72 72),(R (R Z7097 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R u100 Z1869 100) u108 108),(R (R Z7705 u44 44) u108 108),(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,(R (R Z2857 u103 103) u120 120),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R Z5811 u56 56) u120 120),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u22 Z1110 22),Z7384,(R u22 Z1110 22),(R u22 Z1110 22)⟩,Z2342,Z3251⟩,⟨⟨(R u91 Z557 91),(R (R Z6863 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1424 91),(R (R Z7505 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2483 u108 108),Z3462⟩,⟨⟨Z726,Z6988,Z726,Z726⟩,⟨Z1636,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z1636,Z1636⟩,Z2649,Z3763⟩,⟨⟨Z913,Z7125,Z913,Z913⟩,⟨(R u37 Z1973 37),Z7743,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2975 121),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),(R (R Z6724 u44 44) u108 108),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1181,(R (R Z7413 u21 21) u85 85),Z1181,Z1181⟩,(R Z2379 u102 102),Z3283⟩,⟨⟨Z619,Z6891,Z619,Z619⟩,⟨(R (R Z1498 u85 85) u89 89),Z7540,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2547,Z3550⟩,⟨⟨Z759,(R (R Z7021 u44 44) u108 108),Z759,Z759⟩,⟨Z1655,(R (R Z7621 u21 21) u85 85),Z1655,Z1655⟩,(R u37 Z2712 37),Z3824⟩,⟨⟨(R u91 Z964 91),(R (R Z7294 u21 21) u85 85),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2106 121),Z7771,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3100 u123 123),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5147,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R (R Z7327 u21 21) u85 85),Z1008,Z1008⟩,⟨Z2211,Z7810,Z2211,Z2211⟩,Z3178⟩,⟨⟨(R u74 Z488 74),(R (R Z6793 u21 21) u85 85),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),Z7463,(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,Z2427,Z3326⟩,⟨⟨Z685,(R (R Z6946 u21 21) u85 85),Z685,Z685⟩,⟨(R Z1547 u86 86),(R (R Z7572 u21 21) u85 85),(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2583,Z3651⟩,⟨⟨(R Z801 u8 8),(R (R Z7075 u44 44) u108 108),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u100 Z1848 100),(R (R Z7670 u44 44) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2821,(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5412 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1033,Z7350,Z1033,Z1033⟩,⟨(R u101 Z2307 101),(R (R Z7831 u44 44) u108 108),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3207⟩,⟨⟨(R u27 Z518 27),(R (R Z6816 u21 21) u85 85),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1381 91),Z7483,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2455,Z3386⟩,⟨⟨(R u74 Z708 74),(R (R Z6968 u21 21) u85 85),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1591 91),(R (R Z7593 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2623,Z3718⟩,⟨⟨(R Z828 u72 72),(R (R Z7102 u21 21) u85 85),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1885 37),(R (R Z7715 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2932 121),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5848 u56 56) u120 120),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u22 Z1114 22),Z7392,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R Z2351 u38 38),(R Z3260 u123 123)⟩,⟨⟨Z570,(R (R Z6867 u44 44) u108 108),Z570,Z570⟩,⟨(R u91 Z1428 91),Z7519,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2487 u108 108),Z3472⟩,⟨⟨Z739,Z6996,Z739,Z739⟩,⟨Z1643,(R (R Z7609 u21 21) u85 85),Z1643,Z1643⟩,(R (R Z2670 u36 36) u56 56),Z3783⟩,⟨⟨Z929,(R (R Z7138 u44 44) u108 108),Z929,Z929⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z7751 u44 44) u108 108),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2979 121),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R Z6741 u44 44) u108 108),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1193,(R (R Z7417 u21 21) u85 85),Z1193,Z1193⟩,Z2388,Z3293⟩,⟨⟨Z645,Z6900,Z645,Z645⟩,⟨Z1504,(R (R Z7546 u44 44) u108 108),Z1504,Z1504⟩,Z2557,Z3577⟩,⟨⟨Z764,Z7026,Z764,Z764⟩,⟨Z1712,(R (R Z7625 u21 21) u85 85),Z1712,Z1712⟩,(R u101 Z2734 101),Z3837⟩,⟨⟨(R u91 Z973 91),Z7303,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2122,(R (R Z7778 u44 44) u108 108),Z2122,Z2122⟩,(R u57 Z3112 57),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5177,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,(R (R Z7331 u21 21) u85 85),Z1018,Z1018⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7819 u44 44) u108 108),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z3194⟩,⟨⟨(R u74 Z497 74),Z6800,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1307,(R (R Z7468 u44 44) u108 108),Z1307,Z1307⟩,(R Z2433 u103 103),Z3352⟩,⟨⟨(R Z694 u10 10),Z6953,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1551 u86 86),(R (R Z7578 u21 21) u85 85),(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2587,Z3668⟩,⟨⟨Z807,(R (R Z7082 u21 21) u85 85),Z807,Z807⟩,⟨(R u100 Z1856 100),Z7675,(R u100 Z1856 100),(R u100 Z1856 100)⟩,(R Z2830 u56 56),(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5594 u56 56) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1038,(R (R Z7363 u44 44) u108 108),Z1038,Z1038⟩,⟨(R u101 Z2316 101),Z7842,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3211⟩,⟨⟨(R u27 Z531 27),Z6829,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7492 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2469,Z3432⟩,⟨⟨Z712,(R (R Z6975 u44 44) u108 108),Z712,Z712⟩,⟨(R u91 Z1598 91),(R (R Z7597 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2632,Z3743⟩,⟨⟨(R u65 Z866 65),(R (R Z7106 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1959 37),Z7720,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2942 121),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R Z5863 u56 56) u120 120),Z247,Z247⟩,⟨Z1154,(R (R Z7404 u44 44) u108 108),Z1154,Z1154⟩,Z2358,Z3265⟩,⟨⟨(R u74 Z593 74),Z6873,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,Z7526,Z1447,Z1447⟩,(R u121 Z2519 121),Z3512⟩,⟨⟨Z747,(R (R Z7002 u44 44) u108 108),Z747,Z747⟩,⟨Z1647,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z1647,Z1647⟩,(R u100 Z2683 100),Z3791⟩,⟨⟨Z933,(R (R Z7155 u44 44) u108 108),Z933,Z933⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7755,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,Z3052,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R (R Z6766 u21 21) u85 85),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R Z1197 u85 85),(R (R Z7421 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2403,Z3302⟩,⟨⟨(R Z665 u69 69),Z6922,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1510,(R (R Z7550 u44 44) u108 108),Z1510,Z1510⟩,Z2563,Z3603⟩,⟨⟨Z771,Z7031,Z771,Z771⟩,⟨(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R Z7629 u21 21) u85 85),(R (R (R Z1737 u2 2) u33 33) u38 38),(R (R (R Z1737 u2 2) u33 33) u38 38)⟩,Z2753,Z3858⟩,⟨⟨(R u91 Z982 91),Z7310,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u74 Z2150 74),Z7789,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z3137 121),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25280 ok25280)
