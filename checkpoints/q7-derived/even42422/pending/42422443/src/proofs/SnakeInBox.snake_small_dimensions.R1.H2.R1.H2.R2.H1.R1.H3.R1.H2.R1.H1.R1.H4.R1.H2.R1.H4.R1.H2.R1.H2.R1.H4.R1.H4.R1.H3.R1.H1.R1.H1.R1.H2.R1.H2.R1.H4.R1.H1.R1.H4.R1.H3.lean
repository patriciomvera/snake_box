import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s15729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023600) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 1810525) (lf 3408215)) (node (node (lf 1216014782356905990) (lf 114358336749576) (lf 1216014782356905990) (lf 1216014782356905990)) (lf 106115557187741) (lf 126459139653800) (lf 954870333855924252)) (node (node (lf 14429659287) (lf 990888684574965774) (lf 14429659287) (lf 14429659287)) (lf 98530627489893313900199942) (lf 1040503) (lf 1026930679290298440)) (node (node (lf 106113677910169) (lf 15973351534) (lf 106113677910169) (lf 106113677910169)) (lf 1513262256791076936) (lf 3326217) (lf 9298239979323086733370))) (node (node (node (lf 1335443) (lf 1112503470458011718) (lf 1335443) (lf 1335443)) (lf 1466515) (lf 9298167940976811278492) (lf 3195245)) (node (node (lf 14026907785) (lf 882786900220870676) (lf 14026907785) (lf 14026907785)) (lf 4228243487) (lf 13503521126143398363182) (lf 1144021518340046878)) (node (node (lf 10805780617) (lf 7231844334202947633172) (lf 10805780617) (lf 10805780617)) (lf 14027399367) (lf 16980599003) (lf 1026943873429831776)) (node (node (lf 125355601182852) (lf 130855172161606) (lf 125355601182852) (lf 125355601182852)) (lf 1744981) (lf 3162395) (lf 76974941724680))) (node (node (node (lf 1613957) (lf 990868892963012616) (lf 1613957) (lf 1613957)) (lf 1515671) (lf 15504023779) (lf 3219847)) (node (node (lf 82814444134824463330082835) (lf 10738565152) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1441187619047669792) (lf 132507191877809) (lf 1035935128356700206)) (node (node (lf 51129505521685) (lf 11812421658) (lf 51129505521685) (lf 51129505521685)) (lf 1794253) (lf 1720444884832141422) (lf 1135039060579942512)) (node (lf 1384489) (lf 9003002017000365523092) (lf 3506487) (lf 12617613431))) (node (node (node (lf 9740061028098481635332) (lf 7231817306008113594376) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 8120705081) (lf 16040911047) (lf 954870333587488792)) (node (node (lf 99516339658901) (lf 13959790672) (lf 99516339658901) (lf 99516339658901)) (lf 1728707) (lf 2007157) (lf 1008913531397734458)) (node (node (lf 18144022421519) (lf 108862389141536) (lf 18144022421519) (lf 18144022421519)) (lf 14832738501) (lf 16980385985) (lf 9372026939125384740892)) (node (lf 163831125229602) (lf 1008923978503880856) (lf 3227975) (lf 990890334245060628)))) (node (node (node (node (lf 548871) (lf 120958896275507) (lf 548871) (lf 548871)) (lf 12953460911) (lf 68725987057749) (lf 3539287)) (node (node (lf 11745353871) (lf 693632417336082446) (lf 11745353871) (lf 11745353871)) (lf 106115557138589) (lf 16846282987) (lf 1080971123422527516)) (node (node (lf 13745439023113) (lf 12617629710) (lf 13745439023113) (lf 13745439023113)) (lf 7896134315035445444742) (lf 2023655) (lf 1135017070347386952)) (node (node (lf 12953329817) (lf 13289095238) (lf 12953329817) (lf 12953329817)) (lf 16174948553) (lf 3260687) (lf 1080980466855444564))) (node (node (node (lf 1409359877) (lf 13288529990) (lf 1409359877) (lf 1409359877)) (lf 12685090997) (lf 193520556802128) (lf 3482023)) (node (node (lf 11879587977) (lf 9933258772) (lf 11879587977) (lf 11879587977)) (lf 12953575599) (lf 9372026984762366017742) (lf 900827139132686376)) (node (node (lf 10404368998033204142098) (lf 11812372500) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 14027399365) (lf 17114816699) (lf 1144037463741677664)) (node (lf 1368103) (lf 51132995510293) (lf 3440927) (lf 1112496869227397128))) (node (node (node (lf 4764852231) (lf 5682236760618164142088) (lf 4764852231) (lf 4764852231)) (lf 1564839) (lf 7852564549) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 130853696012398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575585) (lf 1007733) (lf 1144021519413788718)) (node (node (lf 103914386186381) (lf 114359544709146) (lf 103914386186381) (lf 103914386186381)) (lf 1794255) (lf 17114816751) (lf 1144052853146370172)) (node (lf 162731479343112) (lf 14430134471) (lf 3375425) (lf 120958292688988))) (node (node (node (lf 9740205152083657170948) (lf 882802293115224072) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 12953526453) (lf 16175128805) (lf 1080971123154092056)) (node (node (lf 6641530511650192507012) (lf 792714907807285262) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11953940565910847266882) (lf 8121131061) (lf 900827140743299136)) (node (node (lf 105014032031887) (lf 1540272) (lf 105014032031887) (lf 105014032031887)) (lf 7449747535) (lf 139654889996480) (lf 9297996775047603634216)) (node (lf 7449468943) (lf 123159531028632) (lf 3244363) (lf 12013748250)))) (node (node (node (node (lf 1106053) (lf 891820490371940420) (lf 1106053) (lf 1106053)) (lf 1080969475564880040) (lf 12839366271999406669852) (lf 3342685)) (node (node (lf 11879440525) (lf 891790800940744718) (lf 11879440525) (lf 11879440525)) (lf 1135012671898730676) (lf 1024101) (lf 878297595452440606)) (node (node (lf 31338296188937) (lf 8781532962685419290638) (lf 31338296188937) (lf 31338296188937)) (lf 44535120453701) (lf 206716307161144) (lf 1035944475614822484)) (node (node (lf 1335331) (lf 108864805060676) (lf 1335331) (lf 1335331)) (lf 6107603027) (lf 3195157) (lf 9372081013107238862932))) (node (node (node (lf 10000343173) (lf 14765416540) (lf 10000343173) (lf 10000343173)) (lf 9002857885867424759956) (lf 1843421) (lf 3375481)) (node (node (lf 792721504878035080) (lf 882790198755754010) (lf 792721504878035080) (lf 792721504878035080)) (lf 17114325179) (lf 9372026984762097385646) (lf 1135014319756378152)) (node (node (lf 8043492070650799079562) (lf 7674728321559367811092) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13490495625) (lf 16980599005) (lf 1135032463510175844)) (node (lf 11745435815) (lf 14832804051) (lf 3375401) (lf 1112503466297262088))) (node (node (node (lf 11208302727) (lf 8117206978352254140424) (lf 11208302727) (lf 11208302727)) (lf 2023591) (lf 1876165) (lf 3473791)) (node (node (lf 46731190542357) (lf 891820487754694724) (lf 46731190542357) (lf 46731190542357)) (lf 12953526449) (lf 2056437) (lf 1008913530995081268)) (node (node (lf 121506840682637) (lf 11812470816) (lf 121506840682637) (lf 121506840682637)) (lf 1925315) (lf 17114833137) (lf 1080947481506611224)) (node (lf 11879653513) (lf 14430150809) (lf 3547567) (lf 2023564))) (node (node (node (lf 13490135177) (lf 1071953477465128968) (lf 13490135177) (lf 13490135177)) (lf 12953526425) (lf 15503794345) (lf 878288799225069596)) (node (node (lf 7822230220957683957892) (lf 846761401870663694) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11953940565910645915652) (lf 7852564533) (lf 1026927930309902400)) (node (node (lf 1318945) (lf 13154779204) (lf 1318945) (lf 1318945)) (lf 7449731087) (lf 3195139) (lf 9372080988917983051816)) (node (lf 131404458762415) (lf 6241869851) (lf 3211601) (lf 10737836064)))) (node (node (node (node (lf 1204359) (lf 990899682174271556) (lf 1204359) (lf 1204359)) (lf 417811) (lf 139103053717661) (lf 3514795)) (node (node (lf 11879587983) (lf 693635715870965780) (lf 11879587983) (lf 11879587983)) (lf 4362592303) (lf 62129856897071) (lf 1008913529518686238)) (node (node (lf 10268893333) (lf 8781641049076476379150) (lf 10268893333) (lf 10268893333)) (lf 13490512069) (lf 8523833435) (lf 1144030866671910996)) (node (node (lf 15369412777) (lf 8781641078763290329156) (lf 15369412777) (lf 15369412777)) (lf 14295916691) (lf 3408153) (lf 9372081028500401651824))) (node (node (node (lf 1155205) (lf 96766419599368) (lf 1155205) (lf 1155205)) (lf 93696104730989123072213014) (lf 1843409) (lf 3473785)) (node (node (lf 936845490254889096) (lf 103364831576096) (lf 936845490254889096) (lf 936845490254889096)) (lf 1581121) (lf 1974511) (lf 900827139535339566)) (node (node (lf 1286173) (lf 846764701210902554) (lf 1286173) (lf 1286173)) (lf 745551) (lf 16980549821) (lf 1135033563021803622)) (node (lf 11745419399) (lf 16443482325) (lf 3522857) (lf 135799619289108))) (node (node (node (lf 13355901063) (lf 846758102933078024) (lf 13355901063) (lf 13355901063)) (lf 3825639449) (lf 13208400238163494748198) (lf 878300893584719896)) (node (node (lf 83418980732527781374738436) (lf 990900779068653638) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 565315) (lf 2056403) (lf 1135014320561684532)) (node (node (lf 121508719730829) (lf 7674728328156437577760) (lf 121508719730829) (lf 121508719730829)) (lf 8634058124478226382986) (lf 17114734785) (lf 9298113862040845713436)) (node (lf 12416589993) (lf 15101239449) (lf 3260741) (lf 12013649934))) (node (node (node (lf 1269899) (lf 8117450172732132589576) (lf 1269899) (lf 1269899)) (lf 1126004373065261234) (lf 16174882985) (lf 878304192388087836)) (node (node (lf 5838675991) (lf 7231844330904412749838) (lf 5838675991) (lf 5838675991)) (lf 8412670170696942895236) (lf 16443547861) (lf 1144021520621748288)) (node (node (lf 53330676293661) (lf 13288996934) (lf 53330676293661) (lf 53330676293661)) (lf 13893165199) (lf 3383707) (lf 9298059835337991585850)) (node (lf 855780697969049742) (lf 16846135515) (lf 3391829) (lf 120958091190364))))) (node (node (node (node (node (lf 155653) (lf 130853695766579) (lf 155653) (lf 155653)) (lf 1071961176664227982) (lf 53332555817045) (lf 3424599)) (node (node (lf 1216014783430647814) (lf 120955406614536) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 139101174472891) (lf 131956832010408) (lf 1008892087766876188)) (node (node (lf 14429642899) (lf 11812323342) (lf 14429642899) (lf 14429642899)) (lf 98531217785703672605851654) (lf 974951) (lf 1035937878545055816)) (node (node (lf 12953329823) (lf 891820490975920196) (lf 12953329823) (lf 12953329823)) (lf 1513271052884099144) (lf 3162383) (lf 1135009369001230394))) (node (node (node (lf 1597587) (lf 990900781685899334) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 9298167940976408625308) (lf 3285391)) (node (node (lf 11879587981) (lf 891794099475628052) (lf 11879587981) (lf 11879587981)) (lf 8523341871) (lf 132507192058031) (lf 878297596123529256)) (node (node (lf 12416393353) (lf 8781370836397368541204) (lf 12416393353) (lf 12416393353)) (lf 1646791) (lf 16980598971) (lf 1035951072684589152)) (node (node (lf 1026919682362589316) (lf 120960238452816) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 51132995625029) (lf 3195163) (lf 806225706286743560))) (node (node (node (lf 1006706695) (lf 9396355080) (lf 1006706695) (lf 1006706695)) (lf 2023609) (lf 8634112179769926238370) (lf 3391869)) (node (node (lf 10403094675) (lf 107763951829060) (lf 10403094675) (lf 10403094675)) (lf 175926222979104) (lf 1974481) (lf 1080971124630487086)) (node (node (lf 86322065875085) (lf 882808891392950298) (lf 86322065875085) (lf 86322065875085)) (lf 1925325) (lf 14093884496544902529086) (lf 1144046259834699888)) (node (lf 162731479343142) (lf 1761367) (lf 3522871) (lf 135802840514628))) (node (node (node (lf 9740205143286557491204) (lf 84671522357256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 3825541145) (lf 16040911015) (lf 1008913529116033048)) (node (node (lf 117108525703317) (lf 14765097052) (lf 117108525703317) (lf 117108525703317)) (lf 1859779) (lf 8389599349) (lf 107214866939962)) (node (node (lf 34636831121423) (lf 114359947362336) (lf 34636831121423) (lf 34636831121423)) (lf 13758931085) (lf 16175079617) (lf 1134992876326813724)) (node (lf 1433647) (lf 123159665344664) (lf 3342663) (lf 1112519959777230868)))) (node (node (node (node (lf 286739) (lf 120958896496732) (lf 286739) (lf 286739)) (lf 12953460905) (lf 53332555767837) (lf 3178845)) (node (node (lf 7600842271574514024582) (lf 96766553849870) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 139101174472885) (lf 8389533797) (lf 107212853674012)) (node (node (lf 18143619768329) (lf 7305793436785970806798) (lf 18143619768329) (lf 18143619768329)) (lf 8486430125394151096454) (lf 2023639) (lf 1144024269602144328)) (node (node (lf 15100813465) (lf 13960183888) (lf 15100813465) (lf 15100813465)) (lf 16175079633) (lf 3326223) (lf 9298239993616737894484))) (node (node (node (lf 4630585349) (lf 1112510068198965328) (lf 4630585349) (lf 4630585349)) (lf 12416622741) (lf 193520556802080) (lf 3391859)) (node (node (lf 14027071625) (lf 1071938084570775572) (lf 14027071625) (lf 14027071625)) (lf 12953575583) (lf 9372026984762366017710) (lf 1008913530189774888)) (node (node (lf 10404369013426366930962) (lf 882808890990297108) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 14027399365) (lf 9372081034554964132026) (lf 1035953271707844708)) (node (lf 3154452519) (lf 64327135043605) (lf 3490079) (lf 891811141637423112))) (node (node (node (lf 4764917767) (lf 846754804398145544) (lf 4764917767) (lf 4764917767)) (lf 1564823) (lf 1876195) (lf 3383707)) (node (node (lf 1220629) (lf 108864268763206) (lf 1220629) (lf 1220629)) (lf 12953559225) (lf 811091) (lf 878307492533633076)) (node (node (lf 121506572230797) (lf 120956614574106) (lf 121506572230797) (lf 121506572230797)) (lf 1925327) (lf 17114816703) (lf 1144052856904466556)) (node (lf 1384615) (lf 14430036119) (lf 3440961) (lf 135804451127388))) (node (node (node (lf 10268778631) (lf 936845488643768328) (lf 10268778631) (lf 10268778631)) (lf 12416622761) (lf 15504023753) (lf 107212585238552)) (node (node (lf 7822122132367603810436) (lf 7231790287708884205582) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11953868501719538221060) (lf 8389566549) (lf 954870336271843392)) (node (node (lf 7010483411371519295630) (lf 891820490170613828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 5436465167) (lf 139654084690112) (lf 8855337967672552390696)) (node (lf 61026049777679) (lf 1794139) (lf 3260747) (lf 103364830847008)))) (node (node (node (node (lf 1204357) (lf 1112497972765573188) (lf 1204357) (lf 1204357)) (lf 434227) (lf 12839492374438441861148) (lf 3318163)) (node (node (lf 14026924173) (lf 990869992743075854) (lf 14026924173) (lf 14026924173)) (lf 1135011022429913244) (lf 200119438671972) (lf 878304192522305566)) (node (node (lf 10330428900450345598996) (lf 108861181181966) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 40136939708425) (lf 2056315) (lf 1080980471888609364)) (node (node (lf 1368227) (lf 8117504248913009967172) (lf 1368227) (lf 1368227)) (lf 6107619411) (lf 3277077) (lf 1135033558257041510))) (node (node (node (lf 1122437) (lf 639588122027474952) (lf 1122437) (lf 1122437)) (lf 516153) (lf 15101304993) (lf 3408249)) (node (node (lf 936836692953890952) (lf 891797398010511386) (lf 936836692953890952) (lf 936836692953890952)) (lf 12819226783) (lf 1974385) (lf 1144021519011135528)) (node (node (lf 8043618172539944263818) (lf 114359142055956) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1712329) (lf 16980598973) (lf 1144039662764933220)) (node (lf 15503532199) (lf 14295916693) (lf 3424553) (lf 990890333439754248))) (node (node (node (lf 13355786375) (lf 78074452492296) (lf 13355786375) (lf 13355786375)) (lf 2023575) (lf 1892455) (lf 3506559)) (node (node (lf 46732801155093) (lf 936856484028481604) (lf 46732801155093) (lf 46732801155093)) (lf 12953526433) (lf 2007267) (lf 1026927929504596020)) (node (node (lf 103914386137229) (lf 882808891795603488) (lf 103914386137229) (lf 103914386137229)) (lf 1925339) (lf 17114833121) (lf 9297942725255005323292)) (node (lf 1450153) (lf 15101255881) (lf 3178821) (lf 130853897338990))) (node (node (node (lf 7379454317793297612932) (lf 882808890184990728) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12416524441) (lf 16175112393) (lf 878294296783290396)) (node (node (lf 7822230220957885309060) (lf 7231817309306648477710) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8412670172896167502018) (lf 16980549861) (lf 1035935129564659776)) (node (node (lf 53328528793625) (lf 1071964475265761348) (lf 53328528793625) (lf 53328528793625)) (lf 14027448519) (lf 3326211) (lf 9297996778346138517550)) (node (lf 131403519221903) (lf 6107586587) (lf 3244369) (lf 12013797408)))) (node (node (node (node (lf 1335431) (lf 16577495108) (lf 1335431) (lf 1335431)) (lf 1482931) (lf 9298167940976811344076) (lf 3359079)) (node (node (lf 14027202703) (lf 720657313635237908) (lf 14027202703) (lf 14027202703)) (lf 4362592287) (lf 69826572574767) (lf 1026927928028200990)) (node (node (lf 10268893321) (lf 130851414065166) (lf 10268893321) (lf 10268893321)) (lf 13490512069) (lf 8523833403) (lf 1008923977362178134)) (node (node (lf 15369412741) (lf 130855037943876) (lf 15369412741) (lf 15369412741)) (lf 14698602707) (lf 3473689) (lf 1144052852273938552))) (node (node (node (lf 13221601413) (lf 882782501905924104) (lf 13221601413) (lf 13221601413)) (lf 1515699) (lf 15101206689) (lf 3506553)) (node (node (lf 936845490254872712) (lf 882793497290637344) (lf 936845490254872712) (lf 936845490254872712)) (lf 175926223028280) (lf 16175194321) (lf 954870335063883822)) (node (node (lf 18143888236565) (lf 7231844337501482516506) (lf 18143888236565) (lf 18143888236565)) (lf 181425459019842) (lf 16980353213) (lf 1144040762276560998)) (node (lf 15503581351) (lf 14832803989) (lf 3195179) (lf 135800424595488))) (node (node (node (lf 13356032135) (lf 81372987424776) (lf 13356032135) (lf 13356032135)) (lf 8120639541) (lf 13208400242012120989734) (lf 878304192119652376)) (node (node (lf 83418980840616371656237074) (lf 13288702022) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 581699) (lf 2056371) (lf 878307492936286266)) (node (node (lf 8117414157133615890572) (lf 8117450185926272122912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 14027432133) (lf 17114603713) (lf 9298194926834138529820)) (node (lf 11879653513) (lf 14295834777) (lf 3342661) (lf 806229005626982420))) (node (node (node (lf 918820095354028164) (lf 107761266884616) (lf 918820095354028164) (lf 918820095354028164)) (lf 9224227824150620029082) (lf 131956832239816) (lf 878307490923020316)) (node (node (lf 5838659603) (lf 87970459942926) (lf 5838659603) (lf 5838659603)) (lf 1630279) (lf 16443547829) (lf 954873085252239432)) (node (node (lf 53330676293657) (lf 1071965574777389126) (lf 53330676293657) (lf 53330676293657)) (lf 16040714383) (lf 3178761) (lf 8855392020763685584954)) (node (lf 1071961176731410598) (lf 14832853147) (lf 3473749) (lf 1441843))))) (node (node (node (node (node (lf 155655) (lf 135805659381870) (lf 155655) (lf 155655)) (lf 106114751783081) (lf 51133398294557) (lf 3473751)) (node (node (lf 1216014783430770703) (lf 130851011411976) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 103916399665309) (lf 131956697792680) (lf 1008913529384468508)) (node (node (lf 14429708439) (lf 1071953477867782158) (lf 14429708439) (lf 14429708439)) (lf 127008023060679) (lf 974935) (lf 1080973874818842696)) (node (node (lf 10805813401) (lf 13154877508) (lf 10805813401) (lf 10805813401)) (lf 1513271053890756686) (lf 3211535) (lf 9372080998813587701818))) (node (node (node (lf 1597603) (lf 1112510067527876678) (lf 1597603) (lf 1597603)) (lf 1387172460663054386) (lf 1843297) (lf 3309935)) (node (node (lf 14027071629) (lf 936830095749414932) (lf 14027071629) (lf 14027071629)) (lf 8523341855) (lf 140203907735727) (lf 878304193193394216)) (node (node (lf 6789122479188201341064) (lf 882802293920530452) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 13490512009) (lf 17114816747) (lf 123158389522528)) (node (node (lf 125356406489220) (lf 130855843250256) (lf 125356406489220) (lf 125356406489220)) (lf 46734814781461) (lf 3277083) (lf 806229004821676040))) (node (node (node (lf 4764803079) (lf 1071933686255829000) (lf 4764803079) (lf 4764803079)) (lf 1564851) (lf 1876069) (lf 3416479)) (node (node (lf 14161191059) (lf 108863463456838) (lf 14161191059) (lf 14161191059)) (lf 12953575613) (lf 1974449) (lf 107214061633582)) (node (node (lf 103914386186389) (lf 990895282450038810) (lf 103914386186389) (lf 103914386186389)) (lf 1679499) (lf 1720444884832141374) (lf 138551552344184)) (node (lf 162730472685576) (lf 1540295949585891350) (lf 3391803) (lf 108861046964275))) (node (node (node (lf 9740205152082650513412) (lf 7674566185375712411656) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 8120639529) (lf 15503777959) (lf 1026927927625547800)) (node (node (lf 99516071190661) (lf 1071977666989375580) (lf 99516071190661) (lf 99516071190661)) (lf 1613893) (lf 8121131109) (lf 1135014320964337722)) (node (node (lf 10551816850933027127318) (lf 120957017227296) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 14832738445) (lf 139654890127584) (lf 9372080982320913285148)) (node (lf 3154436111) (lf 117661972889752) (lf 3162443) (lf 882803943590625306)))) (node (node (node (node (lf 548883) (lf 1540275) (lf 548883) (lf 548883)) (lf 16174686377) (lf 68725987057693) (lf 3195229)) (node (node (lf 9597722761) (lf 103363623616526) (lf 9597722761) (lf 9597722761)) (lf 139101174472861) (lf 925797) (lf 1135014318951071772)) (node (node (lf 18143619751945) (lf 8117450176030667472910) (lf 18143619751945) (lf 18143619751945)) (lf 8486466157489704943750) (lf 206716307161204) (lf 1008922877850550356)) (node (node (lf 123708011454617) (lf 14765490268) (lf 123708011454617) (lf 123708011454617)) (lf 8855446076609906966728) (lf 3391763) (lf 9372026969911710318676))) (node (node (node (lf 4630683653) (lf 13960110160) (lf 4630683653) (lf 4630683653)) (lf 12685058197) (lf 1585320401323032608) (lf 3506547)) (node (node (lf 14027202697) (lf 720660612170121242) (lf 14027202697) (lf 14027202697)) (lf 17114341567) (lf 8855513644349823500462) (lf 1080971124227833896)) (node (node (lf 102815008792731) (lf 990895282047385620) (lf 102815008792731) (lf 102815008792731)) (lf 1646789) (lf 2072701) (lf 1080989267981631588)) (node (lf 6912548903) (lf 12544308438262509879364) (lf 3178785) (lf 1112497968739041288))) (node (node (node (lf 9597689991) (lf 7231763262812585050120) (lf 9597689991) (lf 9597689991)) (lf 2023615) (lf 16443547845) (lf 3408255)) (node (node (lf 46730922074131) (lf 120958896668764) (lf 46730922074131) (lf 46730922074131)) (lf 12953559217) (lf 111830139851395718072385586) (lf 900827139937992756)) (node (node (lf 121508719730843) (lf 130852219371546) (lf 121508719730843) (lf 121508719730843)) (lf 1695883) (lf 17114718399) (lf 8855193843688383250456)) (node (lf 11879653543) (lf 1108003719927611542) (lf 3506497) (lf 1146931))) (node (node (node (lf 10268778629) (lf 990888684172312584) (lf 10268778629) (lf 10268778629)) (lf 12416622745) (lf 15504023721) (lf 1135014318682636312)) (node (node (lf 7822230220957885309074) (lf 81373390077966) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11953940559313576148996) (lf 8389566517) (lf 963877535526600768)) (node (node (lf 855771900802187414) (lf 936856486444400708) (lf 855771900802187414) (lf 855771900802187414)) (lf 7449731143) (lf 138554573062336) (lf 9298113868637915480104)) (node (lf 61027123585039) (lf 6241869907) (lf 3342667) (lf 103364831404064)))) (node (node (node (node (lf 1335429) (lf 936856486645727300) (lf 1335429) (lf 1335429)) (lf 483379) (lf 12839492374438441811996) (lf 3440993)) (node (node (lf 11879440521) (lf 9530605582) (lf 11879440521) (lf 11879440521)) (lf 1135012671898681500) (lf 1957999) (lf 900827138461597726)) (node (node (lf 10330428896601853558792) (lf 114358739402766) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 44535120453641) (lf 8523849851) (lf 116561319755860)) (node (node (lf 1859747) (lf 114362363281476) (lf 1859747) (lf 1859747)) (lf 14430150867) (lf 3326229) (lf 9372081023002843512934))) (node (node (node (lf 13221568645) (lf 666609719791747080) (lf 13221568645) (lf 13221568645)) (lf 466983) (lf 15101305041) (lf 3424633)) (node (node (lf 936845489046913160) (lf 990876589812842522) (lf 936845489046913160) (lf 936845489046913160)) (lf 17114325167) (lf 7584211025) (lf 878304193596047406)) (node (node (lf 8043618171440365453450) (lf 120956211920916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 14027399305) (lf 139105067049149) (lf 1080990367493259366)) (node (lf 11745419427) (lf 121510330785941) (lf 3457321) (lf 81373256114196))) (node (node (node (lf 11208351879) (lf 8781289765007005958152) (lf 11208351879) (lf 11208351879)) (lf 9076653869361316282518) (lf 61029808136231) (lf 878287699444989976)) (node (node (lf 46732801187861) (lf 990899679557025860) (lf 46732801187861) (lf 46732801187861)) (lf 12953460897) (lf 2056439) (lf 1080971125033140276)) (node (node (lf 121506572181645) (lf 990895282852692000) (lf 121506572181645) (lf 121506572181645)) (lf 1794187) (lf 17114833089) (lf 8855274910680699322396)) (node (lf 1515689) (lf 15101255833) (lf 3195205) (lf 666610813599121422))) (node (node (node (lf 1155211) (lf 12617580552) (lf 1155211) (lf 1155211)) (lf 1531963) (lf 16175112361) (lf 878297595318222876)) (node (node (lf 1237015) (lf 84671925010446) (lf 1237015) (lf 1237015)) (lf 7822338331541218279556) (lf 16980549845) (lf 107215269593152)) (node (node (lf 53330676293663) (lf 936857585956028486) (lf 53330676293663) (lf 53330676293663)) (lf 16040730831) (lf 3514795) (lf 1135002771931463726)) (node (lf 131403384938639) (lf 8255135771) (lf 3293521) (lf 10738393120)))) (node (node (node (node (lf 1597575) (lf 1112519962998456388) (lf 1597575) (lf 1597575)) (lf 1532083) (lf 8265136760400524181660) (lf 3424615)) (node (node (lf 10805682313) (lf 96766956503060) (lf 10805682313) (lf 10805682313)) (lf 8523358271) (lf 69826438291503) (lf 1035935127282958366)) (node (node (lf 10805780629) (lf 7231817312605183361044) (lf 10805780629) (lf 10805780629)) (lf 110514274869385) (lf 17114833147) (lf 1080981571400237142)) (node (node (lf 98967322116228) (lf 114362497499206) (lf 98967322116228) (lf 98967322116228)) (lf 14430134419) (lf 3490073) (lf 76974941167624))) (node (node (node (lf 1220741) (lf 891789701160681480) (lf 1220741) (lf 1220741)) (lf 1564857) (lf 1843361) (lf 3539321)) (node (node (lf 1204243) (lf 936836692819181600) (lf 1204243) (lf 1204243)) (lf 1441187619047669792) (lf 16175194289) (lf 1008913530592428078)) (node (node (lf 51129505521691) (lf 87971265249306) (lf 51129505521691) (lf 51129505521691)) (lf 1695949) (lf 139104664395965) (lf 131950724448368)) (node (lf 15503515783) (lf 14295802005) (lf 3391797) (lf 12013928588))) (node (node (node (lf 1122313) (lf 792718205939564552) (lf 1122313) (lf 1122313)) (lf 4362543145) (lf 16040911075) (lf 878307490654584856)) (node (node (lf 83418980840616371656237060) (lf 1071965572361470022) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1614019) (lf 1728691) (lf 900827140340645946)) (node (node (lf 1302559) (lf 107762877497376) (lf 1302559) (lf 1302559)) (lf 14832771277) (lf 16980517089) (lf 1080949680529866780)) (node (lf 12416524425) (lf 15101141145) (lf 3162439) (lf 1112497969544347668))) (node (node (node (lf 1171471) (lf 108860778528776) (lf 1171471) (lf 1171471)) (lf 1126004372998078618) (lf 131956832239784) (lf 900805696709787676)) (node (node (lf 5838725143) (lf 882802293517877262) (lf 5838725143) (lf 5838725143)) (lf 56630687899719) (lf 16443416757) (lf 963880284506996808)) (node (node (lf 10625756950164884652056) (lf 13960085584) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1712209) (lf 3211529) (lf 9298113878533520130106)) (node (lf 1071953480082833550) (lf 14698569883) (lf 3490133) (lf 1466544))))) (node (node (node (node (node (lf 286727) (lf 135802840907844) (lf 286727) (lf 286727)) (lf 11879702697) (lf 68725718605853) (lf 3490135)) (node (node (lf 10671480967) (lf 666610819571810318) (lf 10671480967) (lf 10671480967)) (lf 139100906021021) (lf 16040943843) (lf 1026927927893983260)) (node (node (lf 1253401) (lf 882808890587643918) (lf 1253401) (lf 1253401)) (lf 8486466157489772093634) (lf 2089207) (lf 109964249989192)) (node (node (lf 12953329821) (lf 1071964476071067716) (lf 12953329821) (lf 12953329821)) (lf 15101206729) (lf 3244303) (lf 1080973869785677896))) (node (node (node (lf 7158066364012550996100) (lf 13288128563) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11363716797751741530132) (lf 53332555735073) (lf 3457393)) (node (node (lf 14027202701) (lf 990873291277959188) (lf 14027202701) (lf 14027202701)) (lf 12953575611) (lf 140203773452463) (lf 878307491728326696)) (node (node (lf 1269787) (lf 990888684977618964) (lf 1269787) (lf 1269787)) (lf 13490512009) (lf 17114816731) (lf 1135030264486920288)) (node (node (lf 125356406538372) (lf 130856648556636) (lf 125356406538372) (lf 125356406538372)) (lf 64327672045637) (lf 3326235) (lf 882803942382665736))) (node (node (node (lf 1543626759) (lf 5460875831733246869512) (lf 1543626759) (lf 1543626759)) (lf 1466519) (lf 6778806341) (lf 3441021)) (node (node (lf 14161240211) (lf 1441932) (lf 14161240211) (lf 14161240211)) (lf 12953575601) (lf 16174948529) (lf 1135014320159031342)) (node (node (lf 121506572230805) (lf 107762474844186) (lf 121506572230805) (lf 121506572230805)) (lf 1695939) (lf 1720444884563640382) (lf 139651063988344)) (node (lf 1333096278779019272) (lf 12618104419007622332438) (lf 3350935) (lf 108861047365702))) (node (node (node (lf 9740205152083657170950) (lf 87970057289736) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 8120639513) (lf 9076870067985174806694) (lf 1080947480969371672)) (node (node (lf 117110136348821) (lf 15973056622) (lf 117110136348821) (lf 117110136348821)) (lf 55531042054213) (lf 8121131093) (lf 1144021520219095098)) (node (node (lf 87421577519247) (lf 130852622024736) (lf 87421577519247) (lf 87421577519247)) (lf 5436465223) (lf 139654890127552) (lf 9297942731852075089960)) (node (lf 4228243471) (lf 123159665246360) (lf 3195211) (lf 990890334647713818)))) (node (node (node (node (lf 9518817198302440767492) (lf 2023612) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16174817457) (lf 68725718556701) (lf 3277149)) (node (node (lf 10805698701) (lf 882783601685987342) (lf 10805698701) (lf 10805698701)) (lf 139100905971869) (lf 1024113) (lf 1144021518205829148)) (node (node (lf 31337759285257) (lf 107761669537806) (lf 31337759285257) (lf 31337759285257)) (lf 1646665) (lf 1693419988264583224) (lf 1026937276360065108)) (node (node (lf 15101075617) (lf 15973449838) (lf 15101075617) (lf 15101075617)) (lf 5839167571) (lf 3178773) (lf 1135023662652391508))) (node (node (node (lf 9463472261) (lf 16577593424) (lf 9463472261) (lf 9463472261)) (lf 134702859460757) (lf 15101305041) (lf 3252619)) (node (node (lf 14027202721) (lf 103364428922906) (lf 14027202721) (lf 14027202721)) (lf 12819325087) (lf 9372026984762365821102) (lf 107213658980392)) (node (node (lf 6862900449933387776138) (lf 12617678868) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 13490495625) (lf 1711436586065756252) (lf 125357412778084)) (node (lf 6912598055) (lf 12544308438262509879316) (lf 3326241) (lf 936847137911209992))) (node (node (node (lf 10134560903) (lf 7305550239107557474312) (lf 10134560903) (lf 10134560903)) (lf 1368215) (lf 2007269) (lf 3441023)) (node (node (lf 29139004497941) (lf 1540236) (lf 29139004497941) (lf 29139004497941)) (lf 12953559201) (lf 2023669) (lf 954870335466537012)) (node (node (lf 88521223348365) (lf 103365905481760) (lf 88521223348365) (lf 88521223348365)) (lf 1794243) (lf 1148555360443678910) (lf 8855392002071987912728)) (node (lf 11342766217) (lf 15101255893) (lf 3522881) (lf 1466508))) (node (node (node (lf 11342651529) (lf 11812274184) (lf 11342651529) (lf 11342651529)) (lf 12953526441) (lf 16175128745) (lf 1144021517937393688)) (node (node (lf 7822230218758660702340) (lf 792718206342217742) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97926681115941660810297348) (lf 7852564565) (lf 1008913531800387648)) (node (node (lf 855771900802154638) (lf 990899681972944964) (lf 855771900802154638) (lf 855771900802154638)) (lf 5302181903) (lf 3162371) (lf 9298194933431208296488)) (node (lf 131403519221927) (lf 8255152219) (lf 3178833) (lf 882793492458659872)))) (node (node (node (node (lf 1597573) (lf 1112503470323793988) (lf 1597573) (lf 1597573)) (lf 417827) (lf 123709890928797) (lf 3490145)) (node (node (lf 14026924169) (lf 1071934786035892238) (lf 14026924169) (lf 14026924169)) (lf 4362592315) (lf 69826572574823) (lf 954870333990141982)) (node (node (lf 10330428900450345598984) (lf 120955809267726) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 44535120437257) (lf 8389615675) (lf 1135023667417153620)) (node (node (lf 15369412771) (lf 120959433146436) (lf 15369412771) (lf 15369412771)) (lf 14698586323) (lf 3375385) (lf 1135039055815180400))) (node (node (node (lf 10000375941) (lf 693631317556019208) (lf 10000375941) (lf 10000375941)) (lf 516135) (lf 15101304993) (lf 3449251)) (node (node (lf 936845490254889100) (lf 10335911962) (lf 936845490254889100) (lf 936845490254889100)) (lf 17114325151) (lf 202317723713616) (lf 878307492130979886)) (node (node (lf 8043618172539877081226) (lf 130851816718356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1646729) (lf 16980549853) (lf 126456924405862)) (node (lf 15503515811) (lf 14832804037) (lf 3506473) (lf 81373256671252))) (node (node (node (lf 13355835527) (lf 792714907404632072) (lf 13355835527) (lf 13355835527)) (lf 4362543157) (lf 13208400242012121219110) (lf 878288798956634136)) (node (node (lf 83417800140907063963435012) (lf 13154484292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7121298999747529801888) (lf 2056419) (lf 107214464286772)) (node (node (lf 121508719730837) (lf 12617777184) (lf 121508719730837) (lf 121508719730837)) (lf 1925259) (lf 17114734817) (lf 9297996768450533867548)) (node (lf 1384585) (lf 15101239497) (lf 3227973) (lf 806229005224329230))) (node (node (node (lf 1171595) (lf 7674728314962298044424) (lf 1171595) (lf 1171595)) (lf 11585104751532957909018) (lf 15369576617) (lf 878300893853155356)) (node (node (lf 2080579607) (lf 846764700405596174) (lf 2080579607) (lf 2080579607)) (lf 8412634141899923931268) (lf 16980549813) (lf 1135014321366990912)) (node (node (lf 35736342732825) (lf 990900781484572742) (lf 35736342732825) (lf 35736342732825)) (lf 16040714439) (lf 3547567) (lf 9372080992216517935150)) (node (lf 131404458745999) (lf 14832853203) (lf 3342673) (lf 135802840809540)))) (node (node (node (node (lf 1597579) (lf 936857586157355078) (lf 1597579) (lf 1597579)) (lf 1466531) (lf 9298167940976811344028) (lf 3506535)) (node (node (lf 11879424137) (lf 103364026269716) (lf 11879424137) (lf 11879424137)) (lf 8523341883) (lf 13503584177088541540430) (lf 107212987891742)) (node (node (lf 10268876937) (lf 846764700808249364) (lf 10268876937) (lf 10268876937)) (lf 14027399367) (lf 16980599019) (lf 117660831383638)) (node (node (lf 125356406538402) (lf 120959567364166) (lf 125356406538402) (lf 125356406538402)) (lf 8043744303020015894674) (lf 3522841) (lf 98415687041032))) (node (node (node (lf 13221666949) (lf 936825697434468360) (lf 13221666949) (lf 13221666949)) (lf 1515687) (lf 6913040483) (lf 3187075)) (node (node (lf 1812111379) (lf 990879888347725856) (lf 1812111379) (lf 1812111379)) (lf 175926223028256) (lf 16175194289) (lf 1026927929101942830)) (node (node (lf 51129237069845) (lf 882802294323183642) (lf 51129237069845) (lf 51129237069845)) (lf 1679555) (lf 1139548161054572732) (lf 131954482544752)) (node (lf 8486285992611741450374) (lf 16443416725) (lf 3359031) (lf 12617613363))) (node (node (node (lf 40134926082057) (lf 846761401468010504) (lf 40134926082057) (lf 40134926082057)) (lf 4362543129) (lf 15504007367) (lf 900827138058944536)) (node (node (lf 99516071190675) (lf 990906276626792528) (lf 99516071190675) (lf 99516071190675)) (lf 1630403) (lf 9224480056518695862450) (lf 954870335869190202)) (node (node (lf 18144022454287) (lf 7674737335355692335136) (lf 18144022454287) (lf 18144022454287)) (lf 14027432077) (lf 16980517057) (lf 9298239962830412316700)) (node (lf 483375) (lf 123159665344712) (lf 3211591) (lf 1112503467102568468))) (node (node (node (lf 1215997190170861574) (lf 8781541966586139164680) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 106115557187765) (lf 1080990369708572840) (lf 900827138327379996)) (node (node (lf 10671562903) (lf 891809492772634638) (lf 10671562903) (lf 10671562903)) (lf 98531217821735768226848834) (lf 991351) (lf 1008916280780783688)) (node (node (lf 10625756967207516209176) (lf 14765391964) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 62128917192777) (lf 3227913) (lf 9298194943326812946490)) (node (lf 1071961176731410574) (lf 16846119067) (lf 3359063) (lf 1441911))))))
set_option maxRecDepth 524288 in
private def p15729 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17f2518c38f078a0ebc2fc8600945f0ef417a458987e2057c2c481288b8704442e18608939700c44e54a2d80b609524f5c15f13d60202515c2af0ba128a60218062944f0434031462f86ee18ba512c30303c6114c2564a23888a0bb2221c19508be110a506c0c5073d03ce18189e5136503b6079801301d9178e50685e294430ea41754a1f8ada15ac28e854e8b4b0ac4294854e8677169419d4a1d8bba174a17bc03b06c60c6c22882f6943700dc0784a19887a0fa250bc0bf027e04a250ac583010116262d285890101284e23083069423174c507c3f10ae1282e029802693ff0f4418449fb87f20bb222ec19508b927de21e83e693c30de402b81e3011527560c9802685e30ea417849bd8b420fc44de8128825716841f8812b137b00342b849b7818604c24d7c37708c212b24d5c04301011176225845d088526a61bc8057011526861f5858c8c8b075c03946438a520ac413c4641800a020231fc323061518be230830a8c5b142c4d7461986ce282a303c43913c1122624489f68bfb140c4ea45058a0626a222cc50308b1116e281845a88af140c22b42eb85b20baa177c2d905dd0bc616c82f085d30b6417442ed85b20bb21e2c5050789143e28289b689ff13fc28743c78a0a0f1a2a2c5010a89151e28085468a8314042a045438a02150a17fc2db05fd0c0e16d830286030b6c18045eb852e26aa2e8c21d13f5171e4ff8367134116e62e885b88b3f17442cf45738b8e15ca2d3c5c70b4d16562e385948b17171c2c5458d8c821632007c641001d17a630c86068bcf18642fe40c18c8a03022f2c6450c85171632285c48bc318bc2f045718c7e15c22b7c63f0add133631684cc867717ac19d45c18bd20cea2c6c5e7067515c62f2833a8473170411c40c18b1a0302007c571001d15ce2b9800e8adf15bc00749b386de26f24d8c03505ed192603a8648826701e4099412f80f204ba09ac079026904de03c8136861b0b7c186430785be0c1a1bdc07706f5022e03b808a84fb087413e454f8a0e153a098c07902610e7e170839e80f701d403d42f585ba0bd2064c221019108c610d8230935b14244d844678a12119a278c4f113590c2616f830888870b8c22142f385ba0bca17cc2dd05f10bde16e82f6879b142c1e6462585ba26ca1fcc5d50af90fde1fc83f68c27184c3124051809e014412a49dd84c627724e4c9c90385283603185818b8e1602505c3150705069e16e8361076e010417a419f86660f9a00ac1a7002a067a29fc4f30a7d059e0b3825487ef0fdc26f49ff93fe0db44d241dd83ba095245cc6310a19170e11c85d10b85168e32085a28c9f193c31a850c88831214241844108cd18de45c88af027a233221ac4350719188e16e804105ed183e30786230bb109ee10e827a8c3b18dc30e45ab872a137a2c8c0370286030c078401b80360682034c6190b55019e3208590800301a400080669413092c16b49e18986278230ac6350c29281e30a86038c6e180a0fdc1b103f509e610e8278940b12e42b245af8b8e16ba501c489090e137a500c26905ad27fe4ce89a186d226824fec10701d5134e26984d70a7d19c633881830cf527ee291827893f30b8c26f427184e20b5a4f5c33913d527de25c8549095d1836320860c93eb0b741b1803b08a20bda168c07901860b424f9c343067a118425e84ac93e303ac14480ee8b4b188c2d24539806a01ca299c5330a72137a4f6c221043e009a308c5f70c220e0419c841093ab06b44d4464986c601ea070c21b01c209b41184621887a15b22f6c5ed067515fe2ea85f084ef25a41678276869b18bc2bf427784ee25421a2c9d50c910cd6320862084ef27c40b889ed09860d1403a834d00ee0e3419a80b0842b085413b49f1887227b24f7c5c90c97192c32449ed82e201d403b80b693d702fc09449e98b0a175632085d493cf12ec1c649e58bc218bc2c349e381a6089a288c4ff0a21081615481b1040a07e24f0c3330719089610984e904490ec61d884de844b13fc12d8224894b0ad425281b10405277e15a84ac93bb070c4e0c239138216c2113c213044d17e632285f8927704fc49d411593ae04522cec21b051609a427b82308aeb13fc2ce85750c76143a4eac64b0c6118a613284ff13a916d631485b493b7172c31ac6370c69276608b89d7939e18ea4eac1c70a1e22b62da86290c71173e10d82690461089628782250b7a18ca2dfc13f115915de2bb85ce8b3316642dec6450b7915e62bc85bf047116ce31b85b28c37192c30d4597822608e44e085968c5718ac4db46278c52189a4e9c33713a3048403947ab86221eaa4e7c5750b39273610e85070a52137a0ffc503087e07fa4e5c11f00e5272630d864b0b6117fe32585fe907b20fc41d8311107907fe17e845883fb07f412481fe938f064c0df45938c46164a168c3fb02610b1e16882c704a9175e31785d6936700ec4d9430b85be0c2a4e2c6230c1d16ee32085ba93870f14315c4cd0c02191431545dd8c7e17724e0c64b0b7d26fe086817c937b012404145838c7e160a2d0c63f0b4126ee2d186410b0926e620484eb0a5d185e30c8616936f0e3c1e249b58a1206cc12a437b86f6022a4d9c36305ed129e28384a7136306ec23349af879a04041f449ad84ae07661098224839b07640e682549357095c15d49a9887e115a286c4ff0a19) (q (ReplayFast.packedGroup 6 0x84c168c10d01ad051e0a382d093630c744d84ad3808a29d24aac95514b52b461b383151521046e08d8072959f037c0134acd80ae2912521c14707dd27e617089f88c23050c06183ee8b2b109c18b802b075204340a086110b0216545214acb865a27d2311c369096a0e0a195c32b08a2188a564c3cf060d0c661b0831894cf0d9453349399442044a258c313127112ae1b58a5a869712c41a584aa93ab0b7c02d89d4958f145c2974ac584ce29f2561c2650a212ab62e586350a21298e14f8aac89d313a45314ac180be071a55fc4e309fd089e2768226957b13a40ec4abb81fe05aa55cc1d103412ade28a8544956b172432585429567192c2a24ab18bca18ca15ec4e305792abe29d8420955b146c2a2462f864218ba512c36f14492aae0ac8aa8872b0e541e6453d8a7a137a114c22903aa0672554c03900f52a9e2138384937f05044df4a9d808a0c5454e8618949b29342f74aa586a2009a023c04702c2020200dc01100352a8e1b68a909543014c1854a9f86d6010c1c18a9d94b2019254dc22d033900d601a82f8953306b421f4459854a151a21fc43f08b12a5e0b189aa952b0da425a83848c470d6c3114a9386d20e0a512c0490b0617745128082852709d4296829282530fc409e8128886b00ac18b82ea85e70cb41db82f286bb0d7421a4a91808a0c0a547c43907d10e7e063839e89970964265450f81fa143a2a0c5150a8128b602c8a2c85eb0d8c17a4a678296299a139c06f04e60492546c04306d608e611c80628c5b18b41ef4a8b808a0c4c0314a89838622b427f43af871e0eba543c05706f20c22509c37714252a16105848495070c5c1c04a8186de24e2179c36105e529fe0ab80ec94fb139c27f4a7b86ca056403d4a15808628540324a7993f6018a53bc02b13f629d618b802b00c529ce1b5808294bf12e42424a1b8436088450d4a538a76107a03fc04300fd292e1b58084947b00b41754a3389d2292a50bc5090a0e12a2503c04300c927b602c830a93d700f40744305879a0c141f449e786ea279a4f1c3690ae1271647b831112ab17c42ea8a2088470124181441f883e0d04211494f827628f24a2c9c5082924e60248300923f0fc450b460f85d6183c20848f78622296a405c045060120262bf82ea8b1f043409d80bf01b2163c2c185a113d51486272850c836b009c4f681b504a9045e07b8173022d147e28f852106b11fb615185428fd70c441c0441d86ca054420e42158a36085212fc4eb04be278a2bac4e70aea044a2e0c28f01c1166e2738a628997034c08942bd84c213fc4ed82bc88670dac1c1858b0105042652b8618801f262c52f8875119e294c007898880d317f430f85e90a1d003e007830f00d2132c084410f8bba0d341d3410980560bb42238a3302120d342f98a5b13190426022802b00ca070451382eb05da13bc2228039034201ec0c881090bde296c496880910160fcc0a189448213011401580630216289c17582ed09de0b642ee856f06060c0410c8a310a060e9a034c969001e011401582d9061e028c04887eb0fda255447b84330ba6176c2ea85830b02166c4d9808100c6043c08481e500d110ce4aa8a33144200e41f8891f00f6050c49c406983ce01a2007c30f001e10cc265c0450056174c2ed85d70bba1604181830100c6019408581110b81115e30e860308ae132c1e245c1835a0b642e08393078a29ac302443380560bb40228a73091a1862007c401008a00ac16c830f001e253c0a88433140e00ac17583a1083a0fac519c02b05da0b642c68a330be212d430c400f80560b641878a7502aa003a53ac401008a0c3c503c5d30bb6175c2ee85810be60c04031838101f215c41c9842b140e0f12007c0450056003c539c5ef0be617741a683030602018c03281ad04c603e41758a71838616c42ff850e801f0e04212861900560bac1d082ed088a011416c84b5146616341f5841d02a2052c48f89390072074c05f800f034128ce022857d0bbe018c032830304c628ca537c34d07dd0e9e02283a6948329044db4a6d88060baa2cdc02b008a15f42ef806300ca0c0c18080f904c6044c0d6859b14d716d40e14a69888a114c0e0847c94cf0fec20e4a6586a61072531c4ff14c3276c15d4155806e055403d4a278052289a507c143136d08e652c838080d308e40348a0f02c9285650a857a801f06440074a5f865a26122c5c58b0bed29760af808094b7109c1c04a598b0217da52bc5e10be529561f8858c94a70d9c4c449e980560dbc18989ab13d20bb2528c52304f5293e1b6858c943b28741764a2f806e0d8c51749fd80920dbc04049c387960c221f7c02b05d6270c03143a787de0fb401583130602018c07c83a693870e844fe43a785d60bb41808303074e10fc4e14a2f865a28ba515c135145604c251ac053146929362c18a489497096c27f4a4983d226ca523c5d90bb6164c2c08a43948603621fcc02d008a0c4c1fc4a45864618ba521c00500c50fe651383f9144129061578134944300b45104a3f82ba05f24f5c04313d528f60148043144e15f42bd85a30b0627aa51dc15f13550c661db831905e928e601d8363076e0cb417a4a378382067251ac3270c5d07760e781dc8237048c08d82548bcf09b411844cd85ce1bc21fac197004d059e0b4816687e70fcc1fa83af0bce1332519c1ad1392) (ReplayFast.packedGroup 6 0x17742b8856f15ca0fb41f880fb0181018e015831314a6176c2c0802b062601140318107045511f6048847d11c20c4c1b688cd0f7e1f041d3c3a70c4511f6025847d11c1175e0e98afe88fb032c02283130bae00ac18982db0c4617c43df87c1115e1754527843508fa0bb22ebc03d0c4617c42f985d5069a27aa23ec449088e0fca088ca91088a04421d3c5f10bde17cc2ea834d074d0ebe022861914b2289a1d2c31110f5012e048804b012a20fc4528029008a22f408683a5162a234c18983af088a29e21d7c3a500962c544698095107e0c4c45e81d3012a20fc452810d0052011423e84530bc62a8a1d2c04b114a025441f88bd11be2c5c1fc88d2821f074c57e404b952602540878835005a02543d0879d03a60c4431185f10bea17bc2ea861305d60bb41d583a5088a111c025811188a611f2025c5dd096a0db416d804a821f2a4c18880450056175c0878401096a188c54e85f10bde17cc2ea85dd069a10d41768ad115ca289c56984ef08aa04441d7410f808a0c441b682db0c021ed43db88a7021e188a2ebca930bae0c4431185f10bde17cc2ea85dd069a10d45728ad307422c1a2ebc5d715272a4c04a8b1710752a4e4608315162e2a4c4504b19865a2bf258bc1d3098a2c4a58ac45105e52c4e228832d090929a602283110be217bc2f985d50bba0d341768ad114d201922ebc89b06220db445f8a210bae17cc29e8380952701144698601896a289c52c8a928183030430083c4960f0f0c0838b06962309940e14b0f80662bfa586c337090514f621388c08a6b14d429e444195ae1102320c15f0c8204a23f5c3670fd528762298445143a108a585c3730c0d2a3e1d08333151d2c261b4891a8c3f057c0944309864e0c2226ac22d1536008408f80e883e3108c54089fd136606bc28284d50c3d07be0f781f094ff088453f4b03828a26da57fc21b043e067256bc509090507c60f8825494a70bb41758445074200f4116815715fd290e263832115ad0d76199835c93d7030c52140d7843627aa000c10d0002294c06b4295859a0a5257ac4c515ed11f6262847c80ab015457a4b0186462bf6262848495ef0b341084a2395ba1754511431f863e0c2a544c2651511176612484668b2717642c980dc8bcf13ec2f34a11942228824f6caf70c450d2e262837708c22bf44f6834b03992bf6262854c856b15ac2b6851d056a153a404c809070515362308482869707c42a6834a95e3118423e4aef80ae0c2224fc5010a06127a535c22d15e1294e0e08223002917ee0ab8a5287e70fc41f941118bf604445354aed823e19122e8c43d0ad50a0e15382830ba103360668062959b0f341f24a7f843603ba533c511068a150a250c3690941291e188831710f9286e2298ad093d709a412a49c983ae1212304c3a10869059e0b3808f118d167e304859f127101a6022802b00d2019231fc3790c7d01a6405830315a603e4034416782ce25f21d3c2d90bba0e9c2b8482182a608b454d802113d513562f4850e87df00ac0868a21075205045234279845a054c01c80ed01e2041c010800103822a6a115c3bb1041059e5768aef15fa27240b383691301059e4a889c9007221bc01582d900ee29fc2f885ef0be6299c2ea834d086a0bb41d0844513022b3458189291602030c0a1859107de286c115804513c60fac507813502d209e426a816713aa25e2581c97f15f62502566c59512fd29fe53f838294cf21bc01585f10be6019c2ea834d05da111453381551251299e1b28b02939321bc5668951092a2c2453389c914b625fa4e4ca6712f200ac2f885d505da17cc1a685ef0bba01145488ad300ca17f62fe81ad02222722584c2f512d1043e2f885ef0be61754087858c928b28841d48141128a1762583c43107c52c1625c847c9607043400081c1007201ec00a81390446035a580c03902a608b457fc0f100420692066c0cd0add2bf657680ba8c8b00cc19b864495f70fc44f14a7f896a2602533c36712f118ae213897e8a3309d40f042ff866e272a025c30305fe127c02589e30a3218aa08dc33702350ba61d082e893c305744f049c780420672410c22d14fd1ec615a82a90ad11eb63d687b1062620823d6c31706221eb2186c37906190ee64ce831311010ec61dc84310a6214dc1d88a6688c7059c23189c68853185c21441cf839e118c241414d829a10c452949c782ce02244e34af987e22a9c57bc9e30bdd26f655389bd0bdd2bd623189c695df2bbc4be4af38186050c0754af1818605144f543b986ca052c21883b895df2bb418b886e95db023446343b98842107c1dc83f687eb066c1fa4aeb8436087c0d2430d8a12142c02b830c95d30fc44314ae78a120c32572c36d1015035e0868a27000a035a571c221043a04d2570c43907192b7e00b802503392b7611680148b3709842cd4589827a162247bc36711ed29de18b8a768aeb099c2ba42138052084a258c36f09612af627284fe8b1f00a42c740c184320302178c02d05e12aae12d8abc8b830a7455b442386de108a10ac29f042905561b2815485eb0d94555403b80760bd2243c4f70b811176243845c8aff0e0c2bf82ec95b70cdc2424ad981fe05ba56bc37306b92b56154820093bf277c2544ab980662ae254dc03d153515ce1b582d90432085c021831700560e0c2b985f68c9300ec32442138432))) (q (ReplayFast.packedGroup 6 0xf7a3f2c399078118561528ab68857143430a842a8fc319e4340868f0d16139c3da467d8cfa19fc01347db89361fb23ecc4e709d61d8a3ebc64b14c51f4e1b28aa88f93099453e47c186fa02e23dfc1ab16211ede4c58873062a260a3dac50d068a298a155c06f090106060b380b882db0604155816c83730aa40dc80d68327064c0d047b3866e04923d0c1ab0f411eae23384808f4f2b0c4568b108f4b0aa428481bb01ad1cf639e873f07e91d460db87508f47103c206870c8ea306f43a8479f9622138c3cf47a189ce2a223cfc8ad0a191e764b984b512d91d460728ace856706c404482b28b3f16bc0be43a386be181a11cc36700560c4c02287eb047217c42f785f30baa17741a682eb101601941d180f904c6167c1e240f380920dbc07943fb86d6057c2c48081001a0fec2c2454789fe0d142a3474f86862992328c49b0a8612dc31386508e9b0dac09484aa8ccf27f42c587ea89b31754537422193c608821bdc045047107de0fb837a858706ac0e142bf89ae13641e6824f08cd08ce1618233057d072e0c782d680ab072c02a464785b6293a320c0c3148118fe1328abe8c1f10e44f345ad808607a453941f18b0617740f840f3895e12a40f1845301e5128625a84a08b431684467431d863a014c0eb84510a7226c401a833d13fd1686034896889bb0cc44fa41298be216842f74069813e16b44c588cf0c1e2614094890906d601a2094c09102cd01a64b4860f130a16b44c5887500560c5c094898f097a074c26e85f10bde17cc2ea85dd069a0bac176844500d22bc44c444dd919e028c4ab860f130a16b44c5887503a60c5c094898f101e203452d898d0c0205544c4892f021a1372307cacb119d04a646785ad02522424048816715962612094c60f02522612307c875008616b44c5860b896a0c5c305412990ea010c2d6898b096a233c094860b83d210ca304c38314b228a2196c32d09051806191834a84730d9c18a82388bf7277c0fc45f9862628922edc4610bb626ba2f1c3750c0d176e10384828baf0c844f345ad919e029c4b443298652069a2d1c9e515010ace15982008b370a742cd40cd8052033205ac167016916862d185830c8116560a48aa88b1f057c4fe439d919a227c09f88ae82070e7408180c88b0310c4557454f817e2052084c10915a11536191854c89bb01145698a770af611142ee8a1b160911f60908a18888f04844fb441182420cdc50c43f3812a059a1d7c24707990e462a785648677191c31a8a32867300ac534430d884e00b44aa83a90672183a182c36713890bce36682250e0d087e18a83ae843b0c545134129861e27d205fc7fd05e61fcc3ec8305017e1f3c094821d043e0524406421f817e1fa210ec12f0fce1e9432487e50b2a0c5c18641298f9e02fc03b87e8817f0dac0af8391017e1f2409e83f1076e1e7c10e842709ba091c2d685ef0c1605f42558a950822041c18787d3074228d456640bf82be0dac1f980bf043e0fc42c4812900120cea10fc07502be0dac2238583147627f43d98823005e087a223c57b088e027c3d94447808604344a7858f14ea0c3c1d0803b10310fce04f83f287f70dac52a43f387e61f841db87a287e7057c1b5803707e61ecc213813d07e208742d6860b02fa104408383a114fd0fce41883b786d6057c4d5858500860fc42c4800d0b190e461c887ce875b00e42eb439185ea2032110c5ef152908762c185a10c8104be1228247043a08840b7812e861b109c01587d70fb612ac54680370be2041c2ea860914fd0c160e88b0e85f30be43d3831510210be618b87aa85e71f3c04887fc843f087c11082df141501de0a5807682d313b4563407787f62b8a000c00100ed053609e89bc8003000411580951086000447081690299073600489e282d3235c25a85f50c26015c31f84530942078c4d487cf0be2175406582d9062e00ac21a82ed088a111c22482f3116e05a41bc832315de0f2c18681cd15f90bce1b484b50bea184c24f85ef13c61f341f9414d8c460c5c46b4001800201de02588da80030be4454800111c2043402b8379061a12d404a807706362bbc185845305e62a541c885f5028204ec30984a103c626a41bc831b15de041402b830b061a025403b814d0f9222d40b481cd06090bce0a682f2872312d454a85f50bee16bc309817d13c21282179c42711c505361e584b505ca10040a682f3076e10941ea846908da1d3c54a87510cce1d342f784e713c6099427f83910c6617e41d6414d88be0f240a6431980820c621b0c4fb09bd0c16262831b0609053616e836105e60edc226814c860b1144242414d860a049411d83f709be147c20d400185f22384025847d11a212d41b4831700560e0c45185f10b2a175446c843505da0e8422280010276232c0a688b2800312d41b483830be60d342f88067000111f623e88d68ae3050446a447d896a0da418b802b077b0e0c2f885d505da11140e98b0080970244025436d95f617ba025c04b05f10ba622282e885f30254421406382ae0082025c0910096018c115c451007f00fc1de832d05f1018e03188d6804300f40e9822d01e2008454d40c183a6114456e4063812211f402580c100c503ee21885fa818300ac189862303a6288c2f8406388fa012c031802b06260114065836d05b6237c0e98a9b15ba064422282ed0ba6) (q (ReplayFast.packedGroup 6 0x13d42e7441985ba0b8420c83c081ab03543424499893a12643a1449d8936127439a45c189fe18c432585c08e330c4c188886a86c30b8c170821b06c106ce17182df03651b0624e87ec836306c456a46bf84c20b042e5863509fe138c272873086ab0b8416f83548947128c247848d0e61126624c873a8d2f125c36046598c7a15dc12e8651852e0aea231c2a30ca104961568124889700ac54542c384ba0b0a221c44b08850c7e1b9831e856700dc57941f5840e0aca02ac1f500a9021e04384628bb712f42ed43b1896a2be2186c14106190b4601482d0800305c4000407780ee0ec220bc6e303be1b121fac6590e190a9e16e82e101ce105c1fa424d84fe035a092c351069e093415381248d071c5c17387308cef1c2c39982e70e3119ce35f82e70d7519c634d82e70d2d1986381846f0d51196617387208cab1cb417387128ca70b7417083f589fa0f0206ac6d101aa1c32067c3f50d9e033c330464d85fa1cd229cc2630a7118a60e98ade8c4f0cfc00b807a846b0cfc00b823489471cb42488740846b061c03d41c985c60b7c25189ac838b072411a81c48bdb005c00e89d28bd325cc0f488fc8b9f141c28e89f88b8b10243424599845e03ba0d9c1b308cd133626686ea8253109c0944579944a17ba29cc1ab0a5f01ac28dc5b1038513663d08432822b03e4133811509fd0c260298308899707a452544c98f961eec4a287b8896f13242a2409789c6145404b4201847a08fc044820108b712542a0442193b60cba207c2a904120cee0c48270855f0a242e7427d825a09f20b4c33b02d1066e09682af03350cbe14c82ba84b306b40e341b5865e14e2069c6550ce219dc346868104b206d40698599044d0fd606a80d10cb10ed628181af00d50eb64ec84fe82530dac094838482db03fc0b6435b8a160f9a07dc3bb01f50d5e16786208317062c0394355820a0f32183c50b0a120c1a16ac44f13f10af627b8230854b0d9c18a8a5a851706bc24e8504850f0b542b542778186050c01b84d884db097415d40c5818a00f40ab822d076a03c2128c02b13f6281a10ac9e708c22b220e7c35b0bc506fe067811313ae28ca0bbc177057906e6152850f156e17a432941b581ee05cc265419b850e29420cbc36b06d2225a09fc313152104ee1b885ec82071ff41d687ce81bf0f5c2b640c9898a1ef401c80c908ea2bfa064c03915d5031e18b8a9e812f1034297406d862e00ac021836b091a0e0c2198609153e17bc0d582630b060b0c04085b100d70a8407b857880a30c5c304402f8b4200bc13687e70fd100be09080df00da1684144827f05160b34017806b012e09dc0284097833208b427d8023067e0d3c2c0818d026a04ec09f86810d161a3433c86730fb21f24204881080a301ac13685a1045a01b40cd8197005e0b1416680df051209fc0138197033213ec10d845108960cdc081805115ae0324063809707e6230a063c0c709be0ffc0da405188d2130c028880d0f85040e3d2848309862034461402f8b420a24017807b067e01ac53d864900ea01b427d822d07ea1f942d0822d051200bc03d827f00d601b403a833f07ea0d04038808d058a037c1ef8103036b05bc099418d85c20b7419f8421078104fe342868307e9035e0cd819709f6086c1fa835706aa0492028c21b01ae01440df41258a5627e206fc0df091e103a06fc5a107b201b414580df024a06643b641258b420a2c1ec80df04fe1df42ad878e81bf103c2ad85a104fe0a2c06f87830f0a203c22d876881bf156c2d082c5031a0a2c09f879b09ce037c06b85090f2a08b42d0828b0f3601b41368199024a1dc402e80e5835a18a206fc5a105161e6c036826d0352037c0cc81250ee2017431440df84a2168414587490e9609b407280df036a1dda09fc40f0b420b14036829f0a361f5c31887530a8619342e28215027e06642b181b8827f189c25b813f027a156c2b185a1058a0b340c6826d0a12035c0de8751024a248c1ee81ce8ea71684145849b092e1d4c3e487750f4a1e4a3a9c06d0b420a2c136875303321dba3a9c21b0f4a26d43b3440f8c4e12dc2ad856307b2168413f828b0eaa1d4c318864b0eae103c3cc8a630f011d5e3c68a630ef51d563cb840f0f111d4e2d083d90516158c28684e709c61e2a313c5a10512158c145827f0ab6189c3a9875d0ec21d7c3eb86310ea91d4e2d0828b04fe0a241ec85630ab6189c24787630eb21d943ec88b90a360a7c32581df0a861d4c24b87a50eb51d56271850c8c4f1d542478756896f1684166843112fd116e13287c90c6218e430d85b50c4e1efc3b987a50efe06b424b845b038e12dc18a83dd0ef11dde0ef87768f2306b4588478f8f221e3c3eb86311585203e0cc806c8fe7139c28641b987ba120a0dac2a9037206d22c9c02d05e20ea42c94571917615c4450413b8b7e22d4453813b117d1ece3d9893b12411ece09e8141123901b63f9806c8b7f1ecc2df889a8f67050409e889880db09b40c4812500d601b413987b3101e1682408cab1158d203e240850904360b140c9811a901b02ec1f980b68fe708b42d047e9845a04923d9c7e70b4209b411687b28fcf0b3c2d0460986d618223a8c5a1045e037c072827f0516086c28480d7036e0d541ab852b13f209dc3a8435786ae2a921aac355069e009a1ccc02f14f5032608180c90732) (ReplayFast.packedGroup 6 0x19dc3aa809706a20d1c2518185099a098414e817b092a285c0cd82e7157a18c4319864b0b7a150c289817909e21b3a0cdc29d04c21c3c3f986310c96150c289817909d21b4a0c2c4a300ee15841a3833f071a0d440bd84af0412140420783e882f712140d9847a822f099c08b40e38e5e1994390869b04ce05cc1d6407781c601dc251855301c601dc2838097067e0b8c1708347071a05ec24e85330caa0fd41bf898a82f70d1c03b833f071a038c04b82dd05c20b7c1238485079a05ec05f844705f105ee04b82df103e0c4c3d7806f07cd05e617182e10ea505d600e8aec81c7038c08181c682d72734148412d825a0894073c48f0e7d038e07180e7025b08943a240e781c613b403b848f0e7e28cc31985bd04b60762044c34f0111038e03b80e301fe01dc073855b0a0e0d842a482df0332039422082bf049e00bc1f34101847e09ac22040e781c6039c03b80ff891e1b52073c07701ca141c1b0854903660b7c17184a70a52039c35b86c50d6a1a8c32c863e81cf0b7c171850706c2152423381a9036614a407386f50f3e1a9a073c0e703be1b8a073c4e304c2108427f40e380ee141c17182df0e8a1b641b080e30dee152413080e5094e06cc36386b1065e276c56140e58332120a071c0770e82025c19f8017068e156c393838d06fe262c16682cf0512116203bc5590aae01da044c4f9031901de0648097069e0cfc17182e105be01dc37786f501c611a437981c70dee138c28686330b7a179404489cd09f21bac20d840908ea1314353897706260392044c6f709c61b6c044851713722b1c3758401081a194c073867a81c701dc04b86f105ce1bac064849d09221bda044caab0d9501de04b82e305c204040b8855100ee1c94393826109c6022439084ff05ce18f438685770ca21b844e684fd044a1b42044c7250aa21c9c27182610192141c0cd84ff0e1a18cc31e85bd0aee1944370852905620d84368822704be0aec19780d50cc60a6c35e8699011204b455d4077812e04040b8850705c60b7c0ba817b03ea1a7c33582b706aa03fc38f80e308d21cdc17e84c50986059c406897502d601dc213897681c707d408081750d3e05ec33580ff02f21a2c0b8818501c609cc15b82e305be1314261848102ce129c0b5812d082d07d6080817b02ea05c413085110c7a15dc0df81f503fe0adc26284c302ce05bc07f83e683ff09843288693097216920fac35507a2195a0dfc2e105be18b20c2c097020205d40df86708203032404b81010e4a09840c2819b0e1a139c27f863d0aee08ca0e3c4f30b9d066e392826105c60b8424e84f90e4e273427186e109fe276c32841858e4a0984064872105ce1394386849d0d7e13fc11b829b053218c434c86bd0c360d540e4871b03fe1c8a080c5510202097413082570d5e1d1436b819909221cba080c233012e172c30e86350b66144408080970e5e0b8c16f81850e6e11bc25386af05861b120c2c19b06262a640c2419b84b20616357820d0986059c25286c5035e10fc0eb8718820315442e586350a221d142e686170b660b7c23487370202061412c84750d5d061618b83130986257a080c4750d5e06b456081c70cd60c5c0c2842d081a1a2a04bc1010dfe025c374870704c2066c0fa8aad046507d6374870704c2009400b801d004605e40ba867d0d2a0adc288863d0aee194436e852904f9066e37486ff0e0e09840128017003a008c2b481f502f205d40bd867d0d2a197c243819b0d9a1a1436e89db0bd507d6385829d0e0e098416085c90c96172c31a8707096e13fa0dfc35507bd025e04b8555012e157c0fa809702020cfc0128017003a0d1c011838d0e0e1404100821b04760914366833b05ae096c32f81710306061c34a867d01ee06fa280c33f002e0a34167845980f62032100c0970e1604043828347067e0e340fa82e3002e0b8400e82010a82140456b853302ce103c22c807305a602e22a0c2e305be125424b89ad0e051406137835105c60b841a384590a66285c402445985521c1c20782d70cbe060c13385110d2a18c432584588403025c38581010e0a0d1c19f838d0a0207d41a882e305c21ae4257849b100a200c2998167120a08040e081b308f6111412881d710e1080638382df0d5211040d58265047e092416b833b0f7e060c32f85b100d61a520fac09704121ae414181df0db9025e38480970ab206e62478704812f04040dc86a90e121c2c28a80970e061c1c2b282650392144435c863105462aca04bc7090e16145437f8025002e007401187070aca138c107850d0c6218cc32585e50d82185435c86950f62060c10082d714c6025c36e82810cf906e6384870b038206e438286610e0e138c32785150d8218542a086b90d2a12540fa41b9820212cc2b241018b821c1c3ae870b0eae0984133825b0dd2197c366856107b200bc38486fb020203fc37e81b90d291d5e38287570dd215843ad47578eae1c1a3aec5c10e0a154c3adc48f0e111d6624587008eaf1c2c14e8a610a21170638385630aba155c37487090e16098427185c08eab1c5438382e70e5d1d4e10d84f709bd1d4627b85cf0ad51a163428a3309fe139c36746e7853a0a5c373441981ce10623a4c2e305c214cc39684de8e67005c011868101d60e72398c63d0a211cb61a780230a4614c409a86368d0b038c27a8418893b)))) (q (q (ReplayFast.packedGroup 6 0x1de03b8333003d01de05980d700ee15ac064c01f08e611e4092407780ee061c00f811500ee0a3400f833f05be032404f800e8193082403b8187003e00741a380c906aa03fa064c077016603241f184870c51032603b84f5083218a203bc0b301ae0d3c01180e1019215ac081812d0c4e08241668a2b050601dc39686370a6e1f444fc412d81c2007c08ac3370301032607080c901e9038e1c185f10baa00b451e857f09de0344335842b0cc5038631380e1003e02d619b84c50169038605980d7050e0382059c01f01ae038c09680b300460f7400b83d701d60cfc03d84f7069e0454118824302f2148c29881350e660e74347859b0d1504560718023025a007c1ee801707ae03ac19f807b04361094187852d05c60b8429d8533087a1322059c0e3025a007c00b833f00f6008c1ee801707ae03ac2ce84f70436157437a80b307a61bb2059c65d01f219ec1a88017068e008c07586eb09ce0344562838f0aea0454318817100ba17fc3a480bb01660f1c50b804b0fc504b6071828f0203007c19f82df0201049601280170341038e00f8017004a038c56f41018192003a070c0e1003d03fe04583370165035e283851d02f2007c012801701ae038e23b81a481c30cdc05a40d78a0e14740bc8ade81930cdc00f4097948e0ee203bc67503be19e202fc68d091e1a2200fc33f002e0074071805f098a007c23a84c300ee03240398097090e1162064c0e300be131400f807709e6130c2ae833f002e02d403d848708320fa204bc05f01c611d42f6401f867e0d1c303801f00ef03fc56f401f81fe038c2228077012e0cfc00b801f003a008c16f82230192035c3d680730bda272c083880d0bce01ec1cc81390366164c3ef83110fb9032607184fb01fe017c0648077003a03842b4812504fe09a419d82d70c8a08d405a40e1867e005c00e843d030a060403d8073050a038207fc05f08ea038a02fc077002e007407f805f0316120c08085670aca063c0968073033504061a8818b01c613cc56f848300be03fc03b833f003a0d1c16f8607037612bc080823105fe06a42e8818083770cfc1a3860702ce00740dd81f9047a0aa4118856b05fe10f40c041b390560c44412418b80be03fc0718077089e075c0ea818b035215ac21e819a83530cfc1a38561071a059c05a82350171062e2b385650396053e122812480bf040c071807705c60b8416f81d30316053c27d8ad70906137c289805f0ace084429189ad092a06a413287310aee16e458881b3046e09b437c41b384ca2c4411b8a6683531d1c37a86e70a8627bc136405f81c6062c0a784fb02060b8c170807703a62b5c26f85130906025c1a88017003a0d1c01182df041212bc233824f035200bc03987a70e7a1d1c362866b0936118c02f831110fd062e03b80e303a6040c04b82e305c22b7c35786b30d5a13ec56b848309be062c0ccc48f0d61062e28986ad0a461a940c5856104121aac351837f08c5062e14f82e305be084435389ad04c2125455a82ba829f009400b8a36825b0d44171834705be103c13884af0bb103fe071814f0316066409680fe81cf039c3a240ff81fe1b620c5cad7031506c633c86810d1a0ea4563418b80ee053c2b3818b01c5066e21c81808317007c00e8023049a2b7a0a7c2e3004a005c16f819b029e074c57a810309062b5c11481ef1359053e03b818b0ad60cfc1a38607029d066e17182e1048e094c299414f887a059c19f880d01722aa40eb814e83170cfc1a38561059a0e342804185802e0074406818b0169053e1478ade81c7038c261834701c60cfc57040e3830a01dc04b833f05c60b7400b82e105be038c27a819b036206cc2b580c9098a060405a87ad09be14c41e0814f00f506ce0cd80e300ee0d441a3843d0aba12140bd84af040e06020d8c0e300ee0d441a3855f090a05ec10581f48337038c0cd850908f6157408b419b8336061407184f505c60b74170801d09be14c457683c0833703244e441178a120aac1ad40f5898a0602071c07705c6009400b82df033615942b4820f09721f9c0c080e300de1204233824f005e068a071c077033615a43f381b300ee066c2b487e701c60b142d040e380ee066c2b48565041e12e40b381b104de061419f80170302203416b807b00ba1594237856901920b74170815902a60a041e084cf09c20f9c0ee810501ea038c20b850d0c6218ec30d864b139e045c0e486c70c2a1a4208bc7290cde045c35041c985161ce430a869c833701dc1a883470392158c0cd848502f607d60b38205095d0766140807a839306141ec8077087a06cc2b384c5087a075c0c041b3802e00740398afd0301066e2b18a84830b025c0d9868309221d5404b81b30d06138c0c2870f03360df41c583f508121434214863a833701dc0d98755012e1a0c27181850cee066c262850d02ce18c432581c90a2a11bc39586c103fa19ca0e4c07703661d5404b868309c61434318864b0cee14540c28481039219cc1518544836706142ae81be833707643aa809703661c3c2738495030a01dc33b855f033613320ecc75503661c3c273864f00ee025c33b845b0d0506ce24a818500ee19dc3aa809705ce06cc34185150a4218c430d864b0a861fb411b86bb0a0a072438841b3812e061403b86770eaa06cc2af84cc8367139424a819b84c20a742a3418580ee) (q (ReplayFast.packedGroup 6 0x1ab40e384a90d6601de24b881d0a66261a038c4730039017e0ac8580805f0c5441e401d803a008e00782dd098a25c200ec0710192003c044802307aa0074067802f05ba191443d402f801e0b7416f83151321008e03880c90112003c01780230ab6154c17182dd05c20b7c02f84a708f603943db844f02d5017e2ad805f00df074c108405f801e0b7416f886912da0c544b5402f804601dc1f282e305be01bc24184a70b422bd4069402380ee0f94017806f15ae01dc1f2802f023e048c03780230192034417182e10a660af456f402f80460324068807105c60b840178533001e0b7c16e87b6805f003c16e82df0166204a011c07707ca03240688089087a0d441a7833f004a005c2b3805f01aa082c05d80b9004609cc129812d15520a04144852b05aa0692011c017003a0d1c0118119005e03c42c880d702da103c04540d585be032402f807707ca159c0688089087a2b5c24280d50882093c0178ade81af0b340a980ba81ab0d441a78347095e082420780bb01fe14ac16a405f80ee0f9408f8089086210f4069800f0ace0b7404f82cd02b615c402f40d3801e0b744b840d180e201dc00782dd01ae11f42a740b589321b0c24c86970d91022603b81be80e301dc37d870709ce1c1404480710a1a040c31889f90c96144c05a85cf0a461c2c36e87db053e1ae42a08542816b06e438440898e0a0224279848d0e010226384870505e613ec3ac407780ee1c1404484f509f21d64384408980ee040c04482dd05c227e405a84010782032c06883d90e0e197c133875704ce0b8c170851d0ab6273438486e90dba138c14b84ff02ee18cc33f85bd054e089c36640d18192003c16e899500ee022408189f901a2127437f80b5084e003c16e895d050e25c2068c0770dfe022408189f9016a003c16e8709081a19fc068842712ba061c31040d18192033e16e800f1329032619f834715c102d600782dd016a10c44cb40b589b6032403b8705001e0d4419f82dd068e0e340678993016a127425a899912de03cc24481f3121902d600782dd016a12d44cc40cf877614c403b8709069e063417182e10e0e15b42b282af139a1b340b486dc81930b7400782df132101de00782df05ba264419f834700ee0f641c6800f05ba0324067854f0bda035a067c48509f20f6416f8089004a005c4fc80cf0882093c1248a1f005e0672064c33f068e01dc1ec838d00de035c1e88089019205ec06789f909ea128a067c2e305c20d1c2a480cf0169032600782dd09f211b44fc81d3019203443ce40cf891214cc207856a80ef009400b807709f213f40d24077867e0d1c03b838d019e035c00782df05ba0f9c04482e305c2034c29987b681a7022419f8347071a035c4fc82df0ada034c0a782bf01aa120a06bc00f05ba0b7c17c881481ab082c00782dd003a0d1c16f835503f61edc04582cf0171034e17082df016a0ebc4fc40d186a20d1c2a4846d095102d62a48a0480ef0b74170843d086210e405a83c109ea13e403b80cf803a191203bc00f05ba01dc18a887a80ef003c16e893112b221dc0868076816b003c16e8439132a003c16e831502ea21ea044c00f05ba0b8400e82df099e204c0388089078202d41ad8439102e0c543d489cb03b61fda064c64d0e3902d616e82e1099e02241e0807105be003c409833f068e0f6408f838d01671ea418a881681130b7400785070862159429d880680ef03d433640718e0a003c1a882dd068e14242838a170e061c2c24b881c801f003c03b80c9094501461b387eb14ae0c0a00fc02b00a1003e0078473003d003e0388077001e037c00f407180ee007c235847701ce01c43f986390b6a022424786b10f221ce2044c6ad0f221cd2038c717091e1c4a007c33f002e035c03d800f003e0e2405a400f803e003c0c380cf01dd003e03880b3003e0f6c03b833f002e0d1c01182df01a20224074822d0c0e003a068c0770945033e105820915ee1682059c07107ae007a038c0710ab601c403b80d701c2033c05987170e2a138c28686330bca2b1c36f827f0c8502ce03880e301d601dc1a7833f0836040415680b301ae0384067892705c60b841d580d10d1a1a2c34487f30c66122c2f2868709f627340d840d181a219ac33487f30cda18cc2f282e305c213ac2458665158e13ec4e6865a819f035c03882ad01d604040598077069e0cfc20d82b9022a0b3c49680cf01a6035208ac0eb01de007a06bc0eb003e061c07740b3802e008c05980d68203007c075818901dd03d6334848b0cc903be19f83470c0e0452075c33f068e0b343038100801f0cdc00740e38ab201c2070c0e10e2e1a34205872681c31e8c2e2868080e301c400f8387031e038408a40d7802e008c07780d7140103860388077003e0f742b1820b0412128c073846b01c2038c24786c281c7123c3a187130cd21cd428a86c1068a2b12070c6b10e2e1e843634071803e01dc07080e300e2062407a856481c703841878077069e0cfc20d801700460b7c09c8171059e061c1698183059203ac0988a050b8e05e411884e109a209ec0c280e30f461b943a287b50e95038e0718934830b061c3f040e3931601dc2b284b301c505e603b80170aca11cc23c8025034504e603b80e10aca083c08a412d8482282207fc33f002e0762070c0770712159206bc017004627c2059c18701d5) (ReplayFast.packedGroup 6 0x3440a48133026209fc4e340d190e608744954077884e1254182807701b603aa060c04907f6030415288f710c103060e9804907f6109c24a85ef0b0626cc0f18af50be60d342f785dd0be2175442f80db128501de1a1833d062215e447b404b802a0204013804b09ba01dc47b897080ef13744b885ef0b0627f40ae82db06ce17c42c683eb00920fec18280519282283c494404b959601241fd8427092a0d9c16d804b0be217bc2f985d50b1a160c2ee834d07d627f40ae805110d2217450780e880a3036c10e893f141e2492025c2a511ee21a2013c0150102009c04f8acb0122012c15288f71099012e24a842706ce0b6c2f885ef0be6175452a85dd069a012c06d890e8097213418280ff108d009e5658027062200c404688fc80630c541d24027802a020401381d712e20b6c1b38a5b0be229541be83f3060a23bc01888e880830df40c0402786fa006e0c08970802b020400a8acb00360c4418a80f110f1006e00d809f12fd006e4bf801b1106265c24a80e51269006e441849506ce006c4a5815f0b1e16142c385830baa0d342f78381132e00ac4f484350892039a00dc4bd0286030c554833d06820d0c09a8a2501e6190c2e98021132d005656580150122245a00ac96f06fa059c48040038102012c01380510006005421380e1010201040778451108a0cc40eb88c91572064c0684015800601441be88e508a2032418a884103ae2c6405b400380a201041be8893112e109c54a84510be2019c03b88330662075c01a83a1111a02dc0608887003600540a080730446041c001407788a212d410f803f110d0146028807711ce109c07040bb896a02ec10f88a0819b22c405d883680ef239406688d480a30d9c16d8893112e223c21383b1152a0c4418288890be2221c2ea888b111a0514010402781022b2c03b80dd084e038403b80dd004e027c4c040279336109c024831111ee014433385f10bde140c0b081630baa160c2ee89b3150206bc013888481bb01dc4d380dd019a03c604f896e81bb033406e887880ef03c407a807703ae027c47e830511d20d9c16d83b111de00c62d08143006101de25a8367084e2a542fb85af0be60d342f882db07621f0403b884d11e6011410e88eb02862aa41a08a0f02ba241c0e9833515ba2084222810709261634203817c80ef12d41b38427152a17d4309849f0be60d342f885d505b60ec418280ff108e1f5403b40ff862203fc4248143109600860e9802081ff0c44022843514ea0e840838279056623c207ac91101ea215404f890481eb23dc2f9834d0bde17742f885d5084e036a078c90d123203c404f890081e30c4431185f3069a17bc2ee85f10baa0d9c4288045005610d4405821d14ea0bb407c84491461012e1be80f111ce012c46340f1810203c4565837d01ea03fc1be899b07e6221207ac37d01ea03fe02580e312e103d615285f3069a17bc2ee85f10baa109c06d899a81e32b2c1be89a701c6265a077c451008a0a942f9834d043a00fc45540eb8b2a2162074c86d060a215a073c31101ca28a40b9810b13fa28c42d140bb86ce12d418886230bea184c24f802b0ae602ea072c0490622289c086857d0af629dc2ea81f11479017e1b2805e81c7012c0b340e1949a2a5206fc25d13820b0a06ec3150191036e188804500560dec56880650bfa0bb205dc0490c4612d42f784330b0602ec4fe402785b600ac1bd8435004e170c28740d7897a1212044c4b500920d9c16d8623019e10cc2f885ef03da191c2c185dd07da27f4044830081ab0df405b400f801e147a069c00f06b103460ca87aa806300c426a408181022302067c36d0c45008656e82e90041033618880c88103254404f8080819329242c586228103219c0408b1712a102ee08481af062a2a7430482630a5d020604088c0816b0d9c18a82db0c3217c4045823881030204059c2f50b4102064ae896112a2020425983670122259447d8339150600ac0228367062a0b6c3f887f5011615f42c2844b00ca29cc29c89fc81171754536858c811303f404581648103074c040808912b5022e2d48603078902263f786190bde160c2f881090a060d9c18a82db012223e42c6807113fa254c1f583f10052057449e8b031241020618a83670c3217bc2ee880b0be60d340848039008a0b6c015857f1012112c54e844504c603e40d681a1038606442db89cf019a044a03bc367062a0e9a038c04306d617bc2f98583069a020c0408a071452079c0f280f713b9009e10b82190add009627c85aa804725c400ec1671205000e06e800301b5005e00781b7037a009a007c02300e20074007847708e21cd4246872a801f01c400e800f06a20cfc16e8025002e0d1c092846b01161cd42478739038e12a40ce8077016a02cc1048088816704940458071003a11ac39a848f0e72009400b819d038e1cec39b86f301660f5c2cd8710816b0d441a384a9001e0b7405a89868167086c3a8856c8113181c3ce4071803a009400b80710166022425140b380e2009400b8aeb034a01dc2d0408988f20682038c089035a1e9c0384077801e0cfc17182dd002e0b84299828f00f61f0a038c0890382022c0388453001e0d4417182dd05c20d1c39f80e7038e12a403b87468117005c57f408980e2007423b86ad0332114c00e800f06a20b8c16e801705c20d1c239847715fe))) (q (q (ReplayFast.packedGroup 6 0x17bc2c185f10c1a0da401c81530b5a23cc1f8813d025608b4149841280730da425a8427152a17d4309849f0bee16bc2f9834d0bde160c2f880670f66012c01c83b7152e011c0f580611239012e1b484b511e6018c0a640138122004c025890680c3010c014810d0426018406f817e8073010c01c40138026012e02181e9007312d41b48a730b0617bc553895c8027052400184b506d2125403a88f9121600e42ca8427154e0d042f885f700ce16bc0e9801311d6030c32089d504062bd2009c141137e057409880bd0096004a062c37706460306183834a8173291400880b900f501de08180771336206c30040b9868602d205bc1d3097a1532027c04f1605027625c800e811f0cf4550407780062642039c36b11290116117804480bf0dac584405780660e4202ac02b018d013e3208ad914d5012e11182d0806715b41568564801f25f4007800312f2231c047890306d600cc4b8809d064621bc18b802b008600944c084b50f0e202426c8a9e804b0c8c012403380060bdc4bc402588c2153423d81c1088a02da00dc04f0066075c039400f92fa231c00780251472006a012c00f017e000c4bc80250b41003e00780b9000625e4026897f00a628d44c08a950be2175426e897103ae2bb456d804b1251003e05f807d0046003c01dc00312f10096218805f06920152007c07506c60de418d803b0c4a015c185845f150e00941e8844d001e0f3c2b2852500ee034a05dca3513010156191830706122a841e4846508be14cc2b682c505960152025c44505e100d61918035009500962858024816f0c5c12840b58646176a045c369076102261d98a0c80ef141c29384df07360e5c1f2407380a60c944e84063921e25740af894680ab014c01a8325009501363158950809728b44e182548027004c4e34045877e03b201ac50b15cd007602d801c8063109c433402f888a0bba016c313144a013200ec5fb0959005600b84668007000c58a802d006201f4001801d002a00d401786230bde160c4fe858f02ba03340a380bb011100d6016801500ba012c0e8833701a2007401884b506ce0b6c31189ed0bde160c2ee804715020e4c1e286050b6a0714262876a805b00b405b403180622c540014031806a005446b802d003a05c400a837d01c6239a016c003162a00540688003003a05c405f8015008a1f4446b845d009600b445480310b4100b600e80150096074c25e849501ca00b4421833714be28745864045802a235c02a804500060eec03185a0808b01cc0e9801d002a0d9c42180451152289c086857b14ee17740884073802a0df41f9889480ab005446b801506fa059c44a403182ae031411685350529000e17d801d02e2000a00ec2fb010200c40258055097e00742d0403180e600c402283150096015424a801506ce0b6c25f88e30f9a01dc1c081d31626235c015808b0afa16142ef8ad300ca26cc4fe842304c60ed40d6851a80ef0d9c16d85f10bde295403b407380960bec0408099006900c602582fb00620202027c03303ae048419b8073009e0cdc09080b50821015602a80b7802a239a02ac2fb010200541be804b0132015405b830f062a069c054883c816f12d431185f3069a17bc2f885d5162a02a404480c90bba0d9c405810908aa0054447802b086a2b4c54e826301f229c202ac2fb0102012c04c805481130054064883280ab0bec040801501522c5c0178015112a0224471402f86fa0bec017404b802a231a01ac015112900c600a80a91085007629d8356802b02cc17d801512fe0bec001809d003a0bec051804a803b0bec025801d159600c200ecacb006a023c02a837d003a23f202ac08f024e05c41b3804900aa030405b85e914420ea401685d3101212d403b40b7824e05c424a80770ba602da060c0830b0a175405bca2112e102d61ca89f680ef160c2ee8076810f05443e9403585f6000c0518035159625c201ac2fb0006028c4bf836705b600d450880a3128100d601a80a3125101de4fe89b308462a0415081af01fa059422b85a880ab24a401ac155006901362e98a20807f054c324403585f6000c04e82fb0006028c5178031006a25fc517886f12e20d9c015804905f6000c0b880cb05b602d425983390fd6022c3ff87fb0afa16142ef8a7500ca27f44d9842304c606b407b81e70b2d00d6517802786fa008a00ac0a3000702040018015004e012c03b81d708a20cc406b837d016e0d9c026805508a20cc401a81d70066109c05f803f010e06d42df810707b22c4c08b84b302362a9c0fb85f702ba167a043c451066200d40eb8033017e015402681b507b2048c08b811b010e07da03bc04b0102009c001801500ee23dc46b407781a2030425e80770bde1774211845303ae2c32068c31111ad030603b807d01a901de03b8095112901de445837d02ce230a025c081004e000c00a836700960a9447b8a5b10760c3c228810f1071012e0408003002a009c02585ef0bba01dc060845315a2210a060c1d3097a0cb203bc08100060054013804b108617cc1a68003002a0204022821d04562272025c5f3069a17bc2ee85f110861754213849501b6235a013c00311c60056025809f009600540408027159601dc15288f710f501de06081d3097a012401c836705b617c42f785f30baa16342c185dd069a0fac4d989fd03c605741088a0f00ee) (ReplayFast.packedGroup 6 0x6c03d8341013e00fc00e837100fa001c02181e9010616140278020800b00140048371001a00161f8837100c604ec00285a70c3d00360068588804b01b4324400b805204340054021804e24f416c8a54801716ec03380d9017a002c0f0827500da04d2008c3b300210076007801e80230f24030400f801e073c0078b170139003e0078011014a235c0128021001e00441ba80a5015610ec25d8333071a0d0c421802b023a01f400e88db062617e42e98a8f05d5008600780af0023027400780a3008d003e008808d001e235a008c031001f0044040800f00d200b2007c025005a054c01b805d014e12f403d833d068602d40078097004100b6046809c802300442d0401986260dbc01589ab13d228542c384450382178401d847e802323040238025010203ec02e807d005a017c45b88e3016213043e787d1066601142c2807f0b1e078c46d89af13e6284c2eb8073148a0f541e480190022166450140458f9e1f4416c860111b60dbc52a402d8102011c012805d00fa0514097802d01620dd401284c10fa2051430088db062600862fc85d3004100b60a2812f06a62c0c320816f15b2094c08280450112280a012c02500620dd41d188d6804b00b4012808d115100ee229813e805b0094025808100aa00ec02984bb06ea01f4199843b014a279c1a18077005a236a029c08100960094029803b80aa02bc08180a711820fe401d405586ea0e8c471405380ba0ccc03a807d016100960118025008e028c04e40258096020402e8055008201341f7830f012e009404e404b8116012c081801b001e014c300404b8116008c04080470626012c043804080970d944a7804b002502060428081011b0d7c2f140818102210a045c37509760d72042c0390103020405080ad118d020604e809f008d01c6038804080ef10ec00e407586be183a00ec4bb0bae0d0c1ba8461003a18ba039c37506420852038c15f002501b60a4800080d726ec042406394aa161452e404f828a013a030c3fd073d017e0af88b6800300044c54055800220b2029c001105d013600089a2808f000447040418002258a01cc001110100c60008994804f00044ac4023800224ca00fc0011349006e000897c802700044a4400f80022672003c00110c9000e48a80018026001c00980470002003c00f80030046009c1b58001003601341c285f50c26000c4bf897902520c9c4a081e90b4212842ca8453011d009e05d8978804702cc007401f8026000400d8950800f001c01340138002027c007c37d0002004c00d880d001d004e00981710002076c1be800f07e601cc00188db00a628d447384b505fe22a42d0801f11c614f455383a9028217c430685d5082a1244178401f8002000c46d8a350071004e00080a91181003e46b80078006003c0038001011a000404a88c4801f004c003800f0101004e00984dd0001004e0b88b1701a9003e00d8000800f0c74000c0130002000c43e800f000e16840118061003d008e0008883001e00040188311000e21f401180bf018900c6020836b0002008c01883810be2175451085a1003e0b6403e858d07d62ba442d8149009d0106000800f0206007c0038091000603144274007800222142d0800f000e125401c40078002220c020801f0b4201540a484b5004600041b482d910ce109c55382210be217bc1f585bb0b0607a42658a7302ba001c28c813280830104000885280ab0004441800105b20154045886280ab000401188668083007c048800e806300c444140398a760b3426284310066287a012c3770181008e00f80a3001d007e0008842801f21bc000c37d0002004c0c0800106fa004c00f802b062e0b940818437004a0544011800f096620241d0841d0e9e107c29b880107ee02742218038804b00041be8013013a009201cc37d02ce000c47f806312f500961be81671192018c445401f803e0004020801280470df41b58022803f0004009817106fa003c259837d02ce0c5c481836b0086007c21980550ae60e0c0d582630be217bc0e185d50b0616c42db89ab139e01ac07b89390ff1000601280910001009601c80b3112a004c031800311b60094473403980020244036805f020600e2036c01300da017c0388000804b12f40124071814600ac0018317097a074c2a68081095620a4413807080db017c00180b7133d017e0368001002601dc48d805f0132028c476802b062e0b6406784b5101223d418b86230bee16bc2f9834d0be217541d085ef028601d41598aa9039a041c1a08403080a26dc51f88fa813300ac18b83a9096a202203bc06d0002004c051807712ce010c18b830d0e9a12ac4a685f10be609dc49b407780c6004a03ac0370c2101b648b8013134e018e021860a8003000400181030077031446d4001802600ec031837d0006237400080990101018e0cb802b062e000c46e87c50f8e224425a806d0afd00ee01d88e706fa000404c88c08077239c009819700560c5c25a83bc802700ec4b880631472004a031c03b00c6000c46240638632004e01d801312fd01860ac80b8807700ec0098acb0166265a025c14b155100ee58b88d68027004c01d804b002625c2025c01305ee231a023c37d0966003a009cb17002500e600180c51225004e43d88d70146235c048895d11ae01dc0098427152a00e42f785830b5a241a01cc427152a)) (q (ReplayFast.packedGroup 4 0x2400080a712fd0026000804c800f000447140059492161c2f0804906de0c4c18184b108a60f0c01585850b0e17541a68a2900ca041c1f081c1074200bc23f4001800200140538001000a0d7c0038b0b12f1001e0038001000a0d7c00489710666130c30380a1069221bc00c83f902ba057c0284007800a001c0528000800f000400280a712a100164638007118e000405788c1118e0004263833310860024081800f08021f4446b801d0042001445483f911b60dcc006801303a60b1c57e856d143e15ac2a5853e800b000446387d1000a040c007840100fa008c26980c300f2131c19981d3007a2bf42418015002e13cc1b980110026137c163851d0ad5008e0618333098e01e4057856d0066015c2b2820b09ae0ffc2d28483026e00f456c816f002a0f2c0cf40218872000200ec8c70002003c2638439059a0ad40374005801e239c4638001015e230400288b68027090412580590069003602d8465063d002e00788e680130cac0004007815a0006023801b01460004011800700e2002448f8012801300740f4837100d5001e02080090016001c0128030801700040114009813e006a003c01d03d20b641b88141075200e402180830b0a26840054001800e000400e800500250006000803702a601ec1a0807d009d001e01b800102a6) (ReplayFast.packedGroup 2 0xc00080048007000c00d40058006231a000c0930001000e001804701220002001c09b0003000400180a70009000600088948007000400140059206000600080b3118e011c00080051486236a002c001000a0ca446b4005800210bc0038333098e02b40028842800f002c0078981001e029c00f4001800e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15729 : (runProg 6 (evenMask 217) (s15729,get4 s15729 0) p15729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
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
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h47 h52 h54 h72 h82 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u54 (R u22 (R u21 Z1099 21) 22) 54)
  have u30 := (R u54 (R u22 (R u21 Z1104 21) 22) 54)
  have u6 := (R u54 (R u22 (R u21 Z1105 21) 22) 54)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s15729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6476 u24 24) u47 47) u111 111),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1199,Z2329,Z3718⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R (R Z6858 u47 47) u111 111),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,Z1529,(R (R u116 Z2697 116) u124 124),Z4156⟩,⟨⟨(R u91 Z548 91),(R Z7112 u24 24),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1787,(R u57 (R u27 Z3012 27) 57),Z4568⟩,⟨⟨Z809,(R (R (R Z7680 u24 24) u47 47) u111 111),Z809,Z809⟩,(R (R Z2033 u8 8) u38 38),Z3359,Z5703⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6572,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u91 Z1296 91) 121),Z2379,Z3811⟩,⟨⟨(R u72 Z392 72),(R Z6907 u6 6),(R u72 Z392 72),(R u72 Z392 72)⟩,(R u27 Z1570 27),(R Z2829 u53 53),Z4252⟩,⟨⟨(R u108 Z609 108),Z7192,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u116 Z1850 116),(R u121 Z3137 121),Z4652⟩,⟨⟨(R (R u82 Z932 82) u86 86),(R (R Z7789 u47 47) u111 111),(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,Z2117,Z3441,(R Z5955 u6 6)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z6725 u6 6),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u91 Z1381 91),(R u121 Z2516 121),Z3868⟩,⟨⟨Z429,(R (R (R Z6941 u6 6) u47 47) u111 111),Z429,Z429⟩,(R (R Z1631 u24 24) u64 64),Z2895,Z4404⟩,⟨⟨Z684,(R (R (R Z7338 u24 24) u47 47) u111 111),Z684,Z684⟩,(R u101 Z1891 101),(R (R Z3232 u47 47) u64 64),Z4716⟩,⟨Z989,Z2168,Z3578,(R (R Z6059 u6 6) u30 30)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6769,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u27 Z1401 27),(R u116 Z2626 116),Z4088⟩,⟨⟨Z497,(R (R (R Z7011 u6 6) u47 47) u111 111),Z497,Z497⟩,(R u101 (R u65 Z1703 65) 101),Z2946,Z4488⟩,⟨⟨Z729,(R (R Z7456 u47 47) u111 111),Z729,Z729⟩,(R u101 Z1936 101),(R u128 Z3306 128),Z5189⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R u108 Z2271 108),Z3645,Z6210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z6509 u30 30),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u72 Z1235 72),Z2341,Z3724⟩,⟨⟨(R u72 Z334 72),(R Z6885 u6 6),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1538,(R u101 Z2740 101),Z4176⟩,⟨⟨Z567,(R (R (R Z7123 u30 30) u47 47) u111 111),Z567,Z567⟩,Z1813,(R u121 (R u91 Z3040 91) 121),Z4584⟩,⟨⟨(R u72 Z820 72),(R (R (R Z7700 u30 30) u47 47) u111 111),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u72 Z2056 72),Z3386,(R Z5811 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6583 u47 47) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u82 Z1344 82),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3830⟩,⟨⟨(R u72 Z396 72),(R (R (R Z6912 u6 6) u47 47) u111 111),(R u72 Z396 72),(R u72 Z396 72)⟩,(R u91 Z1584 91),Z2853,Z4276⟩,⟨⟨(R Z640 u5 5),(R (R (R Z7233 u24 24) u47 47) u111 111),(R Z640 u5 5),(R Z640 u5 5)⟩,(R u108 Z1855 108),(R u121 Z3144 121),Z4672⟩,⟨Z936,Z2135,Z3463,Z5992⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6732,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1387 91),(R u54 Z2558 54),Z3880⟩,⟨⟨Z455,(R (R Z6980 u6 6) u24 24),Z455,Z455⟩,(R u128 Z1642 128),(R u57 Z2915 57),Z4420⟩,⟨⟨Z705,(R (R Z7372 u47 47) u111 111),Z705,Z705⟩,(R u101 Z1895 101),(R u128 Z3239 128),Z4730⟩,⟨(R (R (R Z1015 u18 18) u24 24) u52 52),(R u108 Z2198 108),Z3614,(R Z6078 u6 6)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z6819 u24 24),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u91 Z1421 91),(R u116 Z2674 116),Z4108⟩,⟨⟨Z506,(R Z7041 u24 24),Z506,Z506⟩,(R Z1733 u38 38),(R u57 Z2950 57),Z4516⟩,⟨⟨Z764,(R (R (R (R Z7638 u24 24) u30 30) u47 47) u111 111),Z764,Z764⟩,(R u37 Z1961 37),(R u128 (R Z3313 u124 124) 128),Z5361⟩,⟨(R u21 Z1164 21),(R (R u108 Z2275 108) u124 124),Z3665,(R (R Z6274 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6534,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1249 u86 86),(R Z2351 u38 38),Z3749⟩,⟨⟨(R u72 Z382 72),(R Z6892 u6 6),(R u72 Z382 72),(R u72 Z382 72)⟩,(R Z1548 u86 86),(R u54 (R u22 Z2771 22) 54),Z4200⟩,⟨⟨Z582,Z7135,Z582,Z582⟩,Z1819,(R (R (R Z3077 u44 44) u52 52) u64 64),Z4604⟩,⟨⟨Z830,(R (R Z7736 u47 47) u111 111),Z830,Z830⟩,(R u57 Z2070 57),Z3413,Z5816⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6654 u47 47) u111 111),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1356,(R u128 (R u108 Z2473 108) 128),Z3858⟩,⟨⟨(R u72 Z400 72),(R Z6922 u6 6),(R u72 Z400 72),(R u72 Z400 72)⟩,(R u91 Z1592 91),Z2857,Z4308⟩,⟨⟨Z666,Z7249,Z666,Z666⟩,(R u116 Z1860 116),(R u128 Z3187 128),Z4688⟩,⟨(R u91 Z967 91),(R u108 Z2144 108),Z3508,Z6000⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6742,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1391 91),(R u116 (R u82 Z2583 82) 116),Z3884⟩,⟨⟨Z472,(R Z6992 u6 6),Z472,Z472⟩,(R u128 Z1650 128),(R u121 Z2931 121),Z4444⟩,⟨⟨Z712,(R (R (R Z7429 u24 24) u47 47) u111 111),Z712,Z712⟩,(R u101 Z1899 101),(R u128 Z3292 128),(R Z5051 u124 124)⟩,⟨(R u82 Z1027 82),(R u108 Z2253 108),Z3620,(R (R (R Z6084 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z6827 u24 24),(R u72 Z185 72),(R u72 Z185 72)⟩,(R u91 Z1426 91),(R u116 Z2683 116),Z4124⟩,⟨⟨Z510,(R Z7057 u30 30),Z510,Z510⟩,(R Z1737 u38 38),(R u57 Z2955 57),Z4532⟩,⟨⟨Z777,(R (R (R Z7647 u24 24) u47 47) u111 111),Z777,Z777⟩,(R u37 Z1974 37),Z3319,Z5417⟩,⟨Z1183,(R u37 Z2285 37),Z3690,(R (R Z6329 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6546,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1270 27) 57),Z2374,Z3763⟩,⟨⟨(R u72 Z387 72),(R Z6901 u6 6),(R u72 Z387 72),(R u72 Z387 72)⟩,(R u27 Z1558 27),Z2813,Z4228⟩,⟨⟨(R u108 Z595 108),Z7161,(R u108 Z595 108),(R u108 Z595 108)⟩,(R u108 Z1846 108),(R u57 Z3117 57),Z4620⟩,⟨⟨(R u82 Z924 82),Z7757,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u121 Z2100 121),Z3433,Z5871⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z6719 u6 6) u24 24),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u27 Z1377 27),(R u128 (R u108 Z2478 108) 128),Z3862⟩,⟨⟨(R u72 Z404 72),(R (R Z6935 u6 6) u30 30),(R u72 Z404 72),(R u72 Z404 72)⟩,Z1606,(R u128 (R u116 Z2890 116) 128),Z4384⟩,⟨⟨Z671,(R Z7296 u30 30),Z671,Z671⟩,(R u37 Z1879 37),(R u128 Z3197 128),Z4704⟩,⟨(R u91 Z979 91),(R u108 Z2155 108),Z3515,(R Z6036 u6 6)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6753 u30 30),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u27 Z1397 27),(R Z2618 u52 52),Z4072⟩,⟨⟨Z481,(R Z7003 u6 6),Z481,Z481⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),Z4464⟩,⟨⟨Z717,Z7445,Z717,Z717⟩,(R u101 Z1904 101),(R u128 Z3299 128),Z5163⟩,⟨(R u116 Z1033 116),(R u108 Z2262 108),Z3637,(R (R Z6150 u47 47) u111 111)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z6842,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,(R Z1495 u85 85),(R u116 Z2692 116),Z4144⟩,⟨⟨(R u27 Z522 27),Z7072,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1762,(R u121 Z2980 121),Z4552⟩,⟨⟨Z793,(R (R (R Z7655 u24 24) u47 47) u111 111),Z793,Z793⟩,(R u101 Z1997 101),Z3341,Z5670⟩,⟨(R Z1195 u85 85),(R u101 Z2310 101),Z3708,(R Z6471 u24 24)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6485 u24 24),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1200 u85 85),Z2330,Z3719⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z6869 u47 47) u111 111),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,Z1530,(R (R u116 Z2698 116) u124 124),Z4162⟩,⟨⟨(R u91 Z554 91),(R (R (R Z7113 u24 24) u47 47) u111 111),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1788,(R u57 (R u27 Z3014 27) 57),Z4572⟩,⟨⟨(R u72 Z811 72),(R Z7688 u30 30),(R u72 Z811 72),(R u72 Z811 72)⟩,(R (R Z2034 u8 8) u38 38),Z3382,(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6578,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1307,Z2381,Z3823⟩,⟨⟨(R u72 Z393 72),(R Z6908 u6 6),(R u72 Z393 72),(R u72 Z393 72)⟩,(R u27 Z1571 27),Z2839,Z4260⟩,⟨⟨(R u108 Z611 108),Z7200,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z3138 121),Z4656⟩,⟨⟨(R u82 Z933 82),(R (R Z7803 u47 47) u111 111),(R u82 Z933 82),(R u82 Z933 82)⟩,Z2122,Z3443,Z5962⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z6726 u6 6) u47 47) u111 111),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1382 91),Z2537,Z3874⟩,⟨⟨(R u65 Z437 65),(R (R Z6972 u6 6) u24 24),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1632 u24 24) u30 30) u64 64),(R u128 (R u116 Z2902 116) 128),Z4408⟩,⟨⟨Z702,(R Z7343 u30 30),Z702,Z702⟩,(R u101 Z1892 101),(R Z3233 u64 64),Z4720⟩,⟨(R (R (R Z1011 u18 18) u24 24) u52 52),Z2170,Z3579,(R Z6064 u6 6)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z6774 u47 47) u111 111),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u27 Z1402 27),(R u116 Z2627 116),Z4096⟩,⟨⟨Z498,(R (R (R Z7022 u6 6) u47 47) u111 111),Z498,Z498⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2947 57),(R Z4504 u124 124)⟩,⟨⟨Z732,(R (R Z7463 u47 47) u111 111),Z732,Z732⟩,(R u101 Z1938 101),(R u128 Z3310 128),(R Z5190 u124 124)⟩,⟨Z1148,(R (R u108 Z2272 108) u124 124),Z3651,Z6228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6511 u30 30),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u72 Z1244 72),Z2342,Z3742⟩,⟨⟨Z352,(R (R Z6889 u6 6) u24 24),Z352,Z352⟩,Z1539,(R u54 Z2764 54),(R Z4180 u124 124)⟩,⟨⟨Z570,Z7128,Z570,Z570⟩,Z1814,(R u121 (R u91 Z3041 91) 121),Z4588⟩,⟨⟨(R u72 Z821 72),(R (R (R Z7707 u30 30) u47 47) u111 111),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u72 Z2057 72),Z3390,Z5812⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6608,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u82 Z1347 82),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3835⟩,⟨⟨(R u72 Z397 72),(R Z6915 u6 6),(R u72 Z397 72),(R u72 Z397 72)⟩,(R u91 Z1585 91),Z2854,Z4288⟩,⟨⟨(R Z643 u5 5),(R Z7238 u30 30),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u116 Z1856 116),Z3155,Z4676⟩,⟨(R u27 Z941 27),Z2137,Z3465,Z5994⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z6737 u30 30),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u91 Z1388 91),(R u116 (R u82 Z2571 82) 116),Z3881⟩,⟨⟨Z459,(R (R Z6983 u6 6) u30 30),Z459,Z459⟩,(R u128 Z1645 128),(R u57 Z2926 57),Z4428⟩,⟨⟨Z706,(R (R Z7383 u47 47) u111 111),Z706,Z706⟩,(R u101 Z1896 101),(R u128 Z3241 128),Z4732⟩,⟨(R u116 (R u82 Z1019 82) 116),(R u108 Z2205 108),Z3616,(R Z6080 u6 6)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z6821 u24 24),(R u72 Z172 72),(R u72 Z172 72)⟩,(R u91 Z1422 91),(R u116 Z2676 116),(R Z4112 u124 124)⟩,⟨⟨Z507,Z7043,Z507,Z507⟩,(R Z1734 u38 38),(R u57 Z2952 57),Z4520⟩,⟨⟨Z771,(R Z7643 u24 24),Z771,Z771⟩,(R u37 Z1962 37),(R u128 (R Z3315 u124 124) 128),Z5378⟩,⟨Z1167,Z2276,Z3666,(R Z6305 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6536,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u27 Z1258 27) 57),(R Z2353 u38 38),Z3756⟩,⟨⟨(R u72 Z383 72),(R Z6895 u6 6),(R u72 Z383 72),(R u72 Z383 72)⟩,(R Z1551 u86 86),(R u54 (R (R Z2774 u38 38) u53 53) 54),Z4208⟩,⟨⟨(R Z588 u44 44),(R (R Z7140 u47 47) u111 111),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1822,Z3105,Z4608⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z7742,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u57 Z2076 57),Z3417,(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z6713 u6 6),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u27 Z1363 27),(R u108 Z2474 108),Z3859⟩,⟨⟨(R u72 Z401 72),(R Z6923 u6 6),(R u72 Z401 72),(R u72 Z401 72)⟩,(R u91 Z1596 91),Z2859,Z4312⟩,⟨⟨Z668,(R (R Z7267 u47 47) u111 111),Z668,Z668⟩,(R u116 (R u108 Z1861 108) 116),(R u128 Z3188 128),Z4692⟩,⟨(R u91 Z971 91),(R u108 Z2147 108),Z3510,Z6006⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6743 u47 47) u111 111),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u91 Z1392 91),Z2594,Z3885⟩,⟨⟨Z475,(R Z6993 u6 6),Z475,Z475⟩,(R u128 Z1651 128),(R u121 Z2932 121),Z4448⟩,⟨⟨Z714,(R Z7434 u30 30),Z714,Z714⟩,(R u101 Z1901 101),(R u128 Z3293 128),Z5113⟩,⟨(R u116 (R u82 Z1028 82) 116),(R u108 Z2254 108),Z3632,(R Z6094 u6 6)⟩⟩,⟨⟨⟨Z191,(R Z6829 u30 30),Z191,Z191⟩,(R u91 Z1428 91),(R u116 Z2685 116),Z4128⟩,⟨⟨Z511,Z7058,Z511,Z511⟩,Z1759,(R u121 Z2977 121),Z4536⟩,⟨⟨Z784,(R Z7650 u24 24),Z784,Z784⟩,(R u101 Z1985 101),Z3327,Z5530⟩,⟨Z1184,(R u37 Z2294 37),Z3691,(R (R Z6330 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6552 u47 47) u111 111),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 (R u91 Z1284 91) 121),Z2376,Z3784⟩,⟨⟨(R u72 Z389 72),(R Z6902 u6 6),(R u72 Z389 72),(R u72 Z389 72)⟩,(R u27 Z1559 27),Z2815,Z4232⟩,⟨⟨(R u108 Z600 108),(R (R Z7165 u47 47) u111 111),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u116 Z1847 116),(R u57 Z3118 57),Z4624⟩,⟨⟨(R u82 Z929 82),(R (R Z7761 u47 47) u111 111),(R u82 Z929 82),(R u82 Z929 82)⟩,(R u121 Z2102 121),Z3436,(R Z5872 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6721 u6 6),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z1378 91),(R u108 Z2479 108),Z3863⟩,⟨⟨(R u72 Z405 72),(R Z6936 u6 6),(R u72 Z405 72),(R u72 Z405 72)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),(R u116 Z2891 116),Z4388⟩,⟨⟨Z672,Z7297,Z672,Z672⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R u128 Z3200 128),Z4708⟩,⟨(R u91 Z980 91),(R u108 Z2156 108),Z3519,(R Z6044 u6 6)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6759 u47 47) u111 111),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u27 Z1398 27),(R Z2619 u52 52),Z4076⟩,⟨⟨Z482,(R (R (R Z7004 u6 6) u47 47) u111 111),Z482,Z482⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),Z4472⟩,⟨⟨Z723,Z7447,Z723,Z723⟩,(R u101 Z1932 101),(R u128 Z3300 128),Z5185⟩,⟨(R u116 Z1034 116),(R u108 Z2264 108),Z3641,Z6170⟩⟩,⟨⟨⟨(R Z298 u86 86),(R (R Z6843 u47 47) u111 111),(R Z298 u86 86),(R Z298 u86 86)⟩,Z1496,(R (R u116 Z2694 116) u124 124),Z4148⟩,⟨⟨(R u27 Z528 27),(R (R Z7077 u47 47) u111 111),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1765,(R u121 Z2981 121),Z4556⟩,⟨⟨Z796,(R Z7658 u24 24),Z796,Z796⟩,(R u101 Z2000 101),Z3351,Z5676⟩,⟨(R Z1196 u85 85),(R u101 Z2311 101),Z3712,(R (R (R Z6473 u24 24) u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6488 u24 24),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1232,Z2336,Z3721⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R (R Z6876 u47 47) u111 111),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,Z1532,(R (R u116 Z2699 116) u124 124),Z4164⟩,⟨⟨(R u91 Z557 91),(R Z7116 u24 24),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1799,(R u57 (R u27 Z3015 27) 57),Z4576⟩,⟨⟨(R u72 Z814 72),(R (R (R Z7692 u30 30) u47 47) u111 111),(R u72 Z814 72),(R u72 Z814 72)⟩,(R (R Z2035 u8 8) u38 38),Z3384,Z5707⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6580,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1329 u18 18) u30 30),Z2435,Z3824⟩,⟨⟨(R u72 Z394 72),(R Z6909 u6 6),(R u72 Z394 72),(R u72 Z394 72)⟩,(R u27 Z1572 27),Z2841,Z4268⟩,⟨⟨Z612,(R Z7228 u24 24),Z612,Z612⟩,(R u108 Z1853 108),(R u121 Z3142 121),(R Z4664 u124 124)⟩,⟨⟨(R (R u82 Z934 82) u86 86),(R (R Z7810 u47 47) u111 111),(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,Z2126,Z3446,Z5966⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6729 u6 6),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1383 91),Z2541,Z3875⟩,⟨⟨(R u65 Z441 65),(R (R Z6973 u6 6) u24 24),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u128 Z1636 128),(R u128 (R u116 Z2903 116) 128),(R Z4412 u124 124)⟩,⟨⟨Z703,(R Z7347 u30 30),Z703,Z703⟩,(R u101 Z1893 101),(R (R Z3234 u47 47) u64 64),(R Z4724 u124 124)⟩,⟨(R (R (R Z1012 u18 18) u24 24) u52 52),(R (R Z2193 u44 44) u47 47),Z3591,(R Z6065 u6 6)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6785,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u27 Z1403 27),(R u116 Z2630 116),Z4100⟩,⟨⟨Z499,(R Z7025 u6 6),Z499,Z499⟩,Z1712,(R u57 Z2948 57),Z4508⟩,⟨⟨(R Z747 u47 47),(R (R Z7474 u47 47) u111 111),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u101 Z1940 101),(R u128 (R Z3311 u124 124) 128),Z5192⟩,⟨(R u21 Z1160 21),(R (R u108 Z2273 108) u124 124),Z3661,Z6254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z6514 u30 30) u47 47) u111 111),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u72 Z1246 72),Z2345,Z3743⟩,⟨⟨(R u72 Z380 72),(R (R Z6890 u6 6) u30 30),(R u72 Z380 72),(R u72 Z380 72)⟩,Z1542,(R u54 (R u22 Z2766 22) 54),Z4184⟩,⟨⟨Z576,Z7131,Z576,Z576⟩,Z1817,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4596⟩,⟨⟨Z822,(R (R (R Z7718 u30 30) u47 47) u111 111),Z822,Z822⟩,Z2058,Z3403,Z5813⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6610 u47 47) u111 111),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u82 Z1350 82),(R (R Z2461 u44 44) u64 64),Z3840⟩,⟨⟨(R u72 Z398 72),(R Z6917 u6 6),(R u72 Z398 72),(R u72 Z398 72)⟩,(R u91 Z1586 91),Z2855,Z4300⟩,⟨⟨Z647,(R Z7242 u30 30),Z647,Z647⟩,(R u116 (R u108 Z1858 108) 116),Z3158,Z4680⟩,⟨(R u27 Z945 27),(R Z2138 u44 44),Z3469,Z5996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6738,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u91 Z1389 91),(R u116 Z2581 116),Z3882⟩,⟨⟨Z463,(R (R Z6986 u6 6) u30 30),Z463,Z463⟩,(R u128 Z1647 128),(R u57 Z2929 57),Z4432⟩,⟨⟨Z707,(R (R Z7390 u47 47) u111 111),Z707,Z707⟩,(R u101 Z1897 101),(R u128 Z3246 128),Z4948⟩,⟨(R u116 Z1022 116),(R Z2222 u111 111),Z3618,(R (R (R Z6081 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z6823 u24 24),(R u72 Z178 72),(R u72 Z178 72)⟩,(R u91 Z1423 91),(R u116 Z2677 116),Z4116⟩,⟨⟨Z508,(R (R Z7048 u47 47) u111 111),Z508,Z508⟩,(R Z1735 u38 38),(R u57 Z2953 57),Z4524⟩,⟨⟨(R Z773 u111 111),(R Z7644 u24 24),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u37 Z1970 37),(R u128 (R Z3316 u124 124) 128),Z5388⟩,⟨Z1168,(R u37 Z2281 37),Z3670,(R Z6307 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6538,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 (R u27 Z1267 27) 57),(R Z2355 u38 38),Z3760⟩,⟨⟨(R u72 Z385 72),(R (R (R Z6896 u6 6) u47 47) u111 111),(R u72 Z385 72),(R u72 Z385 72)⟩,(R Z1552 u86 86),Z2806,Z4216⟩,⟨⟨(R Z589 u44 44),(R (R Z7147 u47 47) u111 111),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1825,(R u57 Z3106 57),(R Z4612 u124 124)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z7743 u47 47) u111 111),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u121 Z2093 121),Z3420,Z5868⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6714 u6 6),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z1364 27),(R u128 Z2475 128),Z3860⟩,⟨⟨(R u72 Z402 72),(R Z6926 u6 6),(R u72 Z402 72),(R u72 Z402 72)⟩,(R u91 Z1597 91),(R u54 Z2862 54),Z4376⟩,⟨⟨Z669,(R (R Z7278 u47 47) u111 111),Z669,Z669⟩,(R u108 Z1862 108),Z3194,Z4696⟩,⟨(R u91 Z973 91),Z2150,Z3512,(R Z6033 u6 6)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6746,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u91 Z1393 91),Z2613,Z4052⟩,⟨⟨Z478,(R Z6995 u6 6),Z478,Z478⟩,(R u128 Z1652 128),(R u121 Z2935 121),Z4456⟩,⟨⟨Z715,(R Z7438 u30 30),Z715,Z715⟩,(R u101 Z1902 101),(R u128 Z3294 128),Z5134⟩,⟨(R u116 (R u82 Z1030 82) 116),(R u108 Z2256 108),Z3633,Z6101⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z6834 u30 30) u47 47) u111 111),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,Z1447,(R u116 Z2686 116),Z4136⟩,⟨⟨Z512,(R (R Z7063 u47 47) u111 111),Z512,Z512⟩,Z1760,(R u121 Z2978 121),(R Z4544 u124 124)⟩,⟨⟨Z787,(R Z7652 u24 24),Z787,Z787⟩,(R u101 Z1987 101),Z3337,(R Z5584 u124 124)⟩,⟨Z1193,(R u37 Z2296 37),Z3694,(R (R Z6331 u47 47) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6564,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 (R u91 Z1293 91) 121),Z2377,Z3787⟩,⟨⟨(R u72 Z390 72),(R (R Z6905 u6 6) u24 24),(R u72 Z390 72),(R u72 Z390 72)⟩,(R u27 Z1560 27),Z2824,Z4236⟩,⟨⟨(R u108 Z604 108),Z7178,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1848,(R u121 Z3132 121),Z4636⟩,⟨⟨(R (R u82 Z930 82) u86 86),(R (R Z7771 u47 47) u111 111),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,(R u121 Z2106 121),Z3437,(R Z5953 u6 6)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z6722 u6 6),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u91 Z1379 91),(R u128 (R u108 Z2480 108) 128),Z3864⟩,⟨⟨Z406,(R Z6938 u6 6),Z406,Z406⟩,(R (R Z1629 u30 30) u64 64),(R u116 Z2892 116),Z4396⟩,⟨⟨Z675,(R (R Z7302 u47 47) u111 111),Z675,Z675⟩,(R u101 Z1889 101),Z3203,(R Z4710 u124 124)⟩,⟨(R u91 Z982 91),(R u108 Z2158 108),Z3564,(R (R Z6054 u6 6) u24 24)⟩⟩,⟨⟨⟨Z141,(R Z6767 u24 24),Z141,Z141⟩,(R u27 Z1399 27),(R u116 Z2621 116),Z4080⟩,⟨⟨Z485,(R Z7007 u6 6),Z485,Z485⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2944 121),Z4476⟩,⟨⟨Z724,(R (R Z7448 u47 47) u111 111),Z724,Z724⟩,(R u101 Z1933 101),(R u128 Z3304 128),(R Z5187 u124 124)⟩,⟨(R u116 Z1035 116),(R u108 Z2267 108),Z3642,Z6200⟩⟩,⟨⟨⟨Z300,(R (R Z6851 u47 47) u111 111),Z300,Z300⟩,(R Z1499 u85 85),(R (R u116 Z2695 116) u124 124),Z4150⟩,⟨⟨(R u27 Z531 27),(R Z7108 u24 24),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1773,(R u121 Z2982 121),Z4560⟩,⟨⟨(R Z799 u8 8),(R (R (R Z7662 u24 24) u47 47) u111 111),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2011,Z3352,Z5678⟩,⟨(R Z1197 u85 85),(R u101 Z2320 101),Z3713,(R (R (R Z6474 u24 24) u47 47) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6496 u30 30),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u72 Z1233 72),Z2339,Z3722⟩,⟨⟨(R u72 Z331 72),(R Z6884 u6 6),(R u72 Z331 72),(R u72 Z331 72)⟩,Z1536,(R u101 Z2738 101),Z4168⟩,⟨⟨Z565,(R Z7118 u30 30),Z565,Z565⟩,Z1812,(R u121 (R u91 Z3038 91) 121),(R Z4580 u124 124)⟩,⟨⟨(R u72 Z817 72),(R Z7695 u30 30),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u72 Z2055 72),Z3385,(R Z5783 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z6581 u47 47) u111 111),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1330 u30 30),Z2450,Z3829⟩,⟨⟨(R u72 Z395 72),(R Z6911 u6 6),(R u72 Z395 72),(R u72 Z395 72)⟩,(R u91 Z1580 91),Z2850,Z4272⟩,⟨⟨Z618,(R Z7232 u24 24),Z618,Z618⟩,(R u116 Z1854 116),(R u121 Z3143 121),Z4668⟩,⟨⟨(R (R u82 Z935 82) u86 86),(R (R Z7835 u47 47) u111 111),(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,Z2134,Z3449,Z5990⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6731,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1385 91),(R u54 Z2547 54),Z3876⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z6977 u6 6) u24 24) u47 47) u111 111),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u128 Z1641 128),(R u116 Z2904 116),Z4416⟩,⟨⟨Z704,(R (R Z7357 u47 47) u111 111),Z704,Z704⟩,(R u101 Z1894 101),(R (R Z3236 u47 47) u64 64),(R Z4728 u124 124)⟩,⟨(R (R Z1014 u24 24) u52 52),(R Z2194 u44 44),Z3613,(R Z6067 u6 6)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6788 u47 47) u111 111),(R Z166 u8 8),(R Z166 u8 8)⟩,(R u27 Z1404 27),Z2646,Z4107⟩,⟨⟨Z504,(R (R (R Z7029 u6 6) u47 47) u111 111),Z504,Z504⟩,Z1726,(R u57 Z2949 57),Z4512⟩,⟨⟨Z761,(R (R Z7481 u47 47) u111 111),Z761,Z761⟩,(R u37 Z1959 37),(R u128 (R Z3312 u124 124) 128),Z5338⟩,⟨(R u21 Z1162 21),(R (R u108 Z2274 108) u124 124),Z3663,Z6270⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z6516 u30 30) u47 47) u111 111),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u72 Z1247 72),Z2348,Z3746⟩,⟨⟨(R u72 Z381 72),(R Z6891 u6 6),(R u72 Z381 72),(R u72 Z381 72)⟩,Z1545,(R u54 (R u22 Z2768 22) 54),Z4188⟩,⟨⟨Z579,(R (R Z7132 u47 47) u111 111),Z579,Z579⟩,Z1818,(R (R Z3076 u44 44) u52 52),Z4600⟩,⟨⟨(R u72 Z823 72),(R (R (R Z7725 u30 30) u47 47) u111 111),(R u72 Z823 72),(R u72 Z823 72)⟩,(R u57 Z2067 57),Z3412,(R Z5814 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6612 u47 47) u111 111),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1352,(R u108 Z2472 108),Z3854⟩,⟨⟨(R u72 Z399 72),(R (R Z6921 u6 6) u30 30),(R u72 Z399 72),(R u72 Z399 72)⟩,(R u91 Z1591 91),Z2856,(R Z4304 u124 124)⟩,⟨⟨Z665,(R (R (R Z7243 u30 30) u47 47) u111 111),Z665,Z665⟩,(R u108 Z1859 108),(R (R Z3181 u30 30) u64 64),(R Z4684 u124 124)⟩,⟨(R u27 Z954 27),(R Z2140 u44 44),Z3475,Z5998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6739,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1390 91),(R u116 (R u82 Z2582 82) 116),Z3883⟩,⟨⟨Z471,(R (R (R (R Z6987 u6 6) u30 30) u47 47) u111 111),Z471,Z471⟩,(R u128 Z1648 128),(R u121 Z2930 121),Z4436⟩,⟨⟨Z708,(R (R Z7423 u24 24) u30 30),Z708,Z708⟩,(R u101 Z1898 101),(R Z3263 u111 111),Z5025⟩,⟨(R u116 Z1025 116),(R u108 Z2250 108),Z3619,(R (R (R Z6082 u6 6) u47 47) u111 111)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R Z6824 u24 24) u47 47) u111 111),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u91 Z1425 91),(R u116 Z2680 116),Z4120⟩,⟨⟨Z509,(R Z7056 u24 24),Z509,Z509⟩,Z1736,(R u57 Z2954 57),Z4528⟩,⟨⟨(R Z775 u111 111),(R Z7646 u24 24),(R Z775 u111 111),(R Z775 u111 111)⟩,(R u37 Z1971 37),Z3317,Z5410⟩,⟨Z1181,(R u37 Z2284 37),Z3689,Z6309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6540,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u27 Z1269 27) 57),Z2368,Z3762⟩,⟨⟨(R u72 Z386 72),(R Z6899 u6 6),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u27 Z1554 27),Z2811,Z4220⟩,⟨⟨(R Z590 u44 44),(R (R Z7158 u47 47) u111 111),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1831,(R u57 Z3112 57),Z4616⟩,⟨⟨(R u82 Z918 82),(R (R Z7754 u47 47) u111 111),(R u82 Z918 82),(R u82 Z918 82)⟩,(R u121 Z2096 121),Z3432,(R Z5869 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6715 u6 6),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z1371 27),(R u128 Z2477 128),Z3861⟩,⟨⟨(R u72 Z403 72),(R (R (R Z6927 u6 6) u47 47) u111 111),(R u72 Z403 72),(R u72 Z403 72)⟩,(R u91 Z1598 91),(R (R (R Z2884 u24 24) u52 52) u64 64),Z4380⟩,⟨⟨Z670,(R (R Z7285 u47 47) u111 111),Z670,Z670⟩,(R u116 (R u108 Z1864 108) 116),(R u128 Z3196 128),(R Z4700 u124 124)⟩,⟨(R u91 Z977 91),(R u108 Z2154 108),Z3514,(R Z6035 u6 6)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6752 u24 24),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u27 Z1395 27),(R Z2616 u52 52),Z4056⟩,⟨⟨Z480,(R (R (R Z6996 u6 6) u47 47) u111 111),Z480,Z480⟩,Z1653,(R u121 Z2939 121),(R Z4460 u124 124)⟩,⟨⟨Z716,(R (R (R Z7439 u30 30) u47 47) u111 111),Z716,Z716⟩,(R u101 Z1903 101),(R u128 Z3298 128),Z5136⟩,⟨(R u116 (R u82 Z1031 82) 116),(R u108 Z2260 108),Z3635,Z6106⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z6840,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,(R Z1470 u30 30),(R u116 Z2689 116),Z4140⟩,⟨⟨(R u27 Z518 27),(R Z7071 u30 30),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1761,(R u121 Z2979 121),Z4548⟩,⟨⟨Z789,(R Z7654 u24 24),Z789,Z789⟩,(R u101 Z1996 101),Z3339,Z5586⟩,⟨Z1194,(R u101 Z2307 101),Z3696,(R Z6456 u24 24)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6570,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u121 (R u91 Z1295 91) 121),Z2378,Z3791⟩,⟨⟨(R u72 Z391 72),(R (R Z6906 u6 6) u30 30),(R u72 Z391 72),(R u72 Z391 72)⟩,(R u27 Z1566 27),(R Z2827 u53 53),(R Z4244 u124 124)⟩,⟨⟨(R u108 Z606 108),(R Z7191 u30 30),(R u108 Z606 108),(R u108 Z606 108)⟩,(R u108 Z1849 108),(R u121 Z3136 121),(R Z4640 u124 124)⟩,⟨⟨(R (R u82 Z931 82) u86 86),(R (R Z7782 u47 47) u111 111),(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,Z2112,Z3439,(R Z5954 u6 6)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6723 u6 6),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z1380 91),(R u57 Z2490 57),Z3866⟩,⟨⟨(R u1 Z411 1),(R Z6940 u6 6),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),(R u128 Z2894 128),Z4400⟩,⟨⟨Z678,(R Z7333 u24 24),Z678,Z678⟩,(R u101 Z1890 101),(R Z3209 u118 118),(R Z4712 u124 124)⟩,⟨Z985,(R u108 Z2159 108),Z3572,(R (R Z6057 u6 6) u30 30)⟩⟩,⟨⟨⟨Z161,(R Z6768 u30 30),Z161,Z161⟩,(R u27 Z1400 27),(R u116 Z2623 116),Z4084⟩,⟨⟨Z488,(R Z7010 u6 6),Z488,Z488⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2945 121),Z4480⟩,⟨⟨Z726,Z7453,Z726,Z726⟩,(R u101 Z1935 101),(R u128 Z3305 128),Z5188⟩,⟨(R u22 (R u21 Z1044 21) 22),(R (R u108 Z2270 108) u124 124),Z3644,Z6204⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6854,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,Z1527,(R u116 Z2696 116),Z4152⟩,⟨⟨(R u91 Z544 91),(R Z7109 u24 24),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1786,(R u57 (R u27 Z3003 27) 57),Z4564⟩,⟨⟨(R Z803 u8 8),(R (R (R Z7673 u24 24) u47 47) u111 111),(R Z803 u8 8),(R Z803 u8 8)⟩,Z2028,Z3353,Z5700⟩,⟨(R Z1198 u85 85),(R u101 Z2322 101),Z3716,(R (R (R Z6475 u24 24) u47 47) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15729 ok15729)
