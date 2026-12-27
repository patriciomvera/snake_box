import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s27215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855464061865049227292) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 14764703795) (lf 1384489) (lf 1384489)) (node (lf 51132995625029) (lf 140752253354076) (lf 51132995625029) (lf 51132995625029)) (lf 139104127525053)) (node (node (lf 147337511141389) (lf 8855301941074556616748) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564857) (lf 7305757404690416893960) (lf 1564857) (lf 1564857)) (lf 105784551419033653416149022) (lf 3326211)) (node (node (lf 14429642887) (lf 1135009369001033786) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021037) (lf 8781641047976964751372) (lf 139100906021037) (lf 139100906021037)) (lf 893035) (lf 3227975)) (node (node (lf 8117414155484147122316) (lf 8855473108646722584676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126458200121478) (lf 9445615752638705991700) (lf 126458200121478) (lf 126458200121478)) (lf 2056439) (lf 8855220865286147522584))) (node (node (node (lf 1335443) (lf 9371720695450234617886) (lf 1335443) (lf 1335443)) (node (lf 1342130966965354530) (lf 891816092325429308) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12618104422856248573974) (lf 8191291225207982391364) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140203773386943)) (node (node (lf 14026907785) (lf 1144008871808598060) (lf 14026907785) (lf 14026907785)) (node (lf 4362543145) (lf 7674485122781442850828) (lf 4362543145) (lf 4362543145)) (lf 15504023779) (lf 3244303)) (node (node (lf 1253525) (lf 1135012667535917120) (lf 1253525) (lf 1253525)) (node (lf 4228341791) (lf 107761669537806) (lf 4228341791) (lf 4228341791)) (lf 16175177957) (lf 3424599)) (node (node (lf 14966841503) (lf 891787497708085256) (lf 14966841503) (lf 14966841503)) (node (lf 13490512009) (lf 120956614574106) (lf 13490512009) (lf 13490512009)) (lf 16712114405) (lf 8486258964412544385052))) (node (node (node (lf 13221666949) (lf 8486285992607378423848) (lf 13221666949) (lf 13221666949)) (node (lf 104465350049934) (lf 1062963873282097232) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295834777) (lf 8781650087062056714310) (lf 14295834777) (lf 14295834777)) (lf 70927023611969)) (node (node (lf 46731190509587) (lf 8486529190285791756334) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559963) (lf 7231817308207136849932) (lf 105016045559963) (lf 105016045559963)) (lf 108203214782563297027211302) (lf 3359007)) (node (node (lf 102815008792731) (lf 9371909869724328706120) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441222253865320508) (lf 8707754993589701623822) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 132507192058031) (lf 3195245)) (node (node (lf 11611218083) (lf 1112510063769780238) (lf 11611218083) (lf 11611218083)) (node (lf 1941701) (lf 8191345245313766752282) (lf 1941701) (lf 1941701)) (lf 2023639) (lf 8412526031313100505116))) (node (node (node (lf 1122313) (lf 9150368781461153497132) (lf 1122313) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 8117233999950018412552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 68725987057749) (lf 141304358969537)) (node (node (lf 7822122132367603810436) (lf 9371846808334429126708) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 33539064438813) (lf 8117414146134136815628) (lf 33539064438813) (lf 33539064438813)) (lf 8121016393) (lf 3522875)) (node (node (lf 51131384569877) (lf 9298276015816687157320) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940559313576148996) (lf 8781343814799604269076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584194641) (lf 3416479)) (node (node (lf 1026915284316078212) (lf 936847139119169562) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1712209) (lf 130855037943876) (lf 1712209) (lf 1712209)) (lf 70926889492541) (lf 9298023790048298139676)))) (node (node (node (node (lf 155655) (lf 9298239962830412316700) (lf 155655) (lf 155655)) (node (lf 12416524425) (lf 14899634270) (lf 12416524425) (lf 12416524425)) (node (lf 14295916741) (lf 130857722298476) (lf 14295916741) (lf 14295916741)) (lf 9335178535360133824700)) (node (node (lf 1215997190170861574) (lf 900814489917128748) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1466535) (lf 9445615746041636225032) (lf 1466535) (lf 1466535)) (lf 17047478486) (lf 3178761)) (node (node (lf 31337759285257) (lf 7822320312737077985344) (lf 31337759285257) (lf 31337759285257)) (node (lf 139101174472885) (lf 81373390077966) (lf 139101174472885) (lf 139101174472885)) (lf 1007723) (lf 3244363)) (node (node (lf 52228882882575) (lf 9150666050922397696102) (lf 52228882882575) (lf 52228882882575)) (node (lf 40136939708425) (lf 8117504222524730900500) (lf 40136939708425) (lf 40136939708425)) (lf 2056371) (lf 8855301930079440338968))) (node (node (node (lf 4630585349) (lf 864777996316704798) (lf 4630585349) (lf 4630585349)) (node (lf 7315234829) (lf 936857579513495603) (lf 7315234829) (lf 7315234829)) (node (lf 14967038151) (lf 8707854102468317904964) (lf 14967038151) (lf 14967038151)) (lf 9445881518900173848766)) (node (node (lf 1204243) (lf 9150666019036560490540) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 9445372553860781031436) (lf 12953526453) (lf 12953526453)) (lf 6778806341) (lf 3227925)) (node (node (lf 1253513) (lf 9371972915721065496640) (lf 1253513) (lf 1253513)) (node (lf 12953575599) (lf 122055320911886) (lf 12953575599) (lf 12953575599)) (lf 16175177901) (lf 3195229)) (node (node (lf 8191210140077751713934) (lf 9395658764) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 647235) (lf 140747824168986) (lf 647235) (lf 647235)) (lf 16980549813) (lf 6862963500321660567580))) (node (node (node (lf 4764803079) (lf 8855337967672552390696) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 7305541231908302716936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1117010369560772760) (lf 8707854109065387671632) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889525345)) (node (node (lf 46732801187861) (lf 7379535397975390371892) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004373065261234) (lf 8781343810401557757964) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1108016365720846534) (lf 3195179)) (node (node (lf 102265185861787) (lf 1135017065582428232) (lf 102265185861787) (lf 102265185861787)) (node (lf 17248559295) (lf 8781587005880947834894) (lf 17248559295) (lf 17248559295)) (lf 131957436235950) (lf 3211631)) (node (node (lf 15369412771) (lf 12013699092) (lf 15369412771) (lf 15369412771)) (node (lf 1941645) (lf 108864268189756) (lf 1941645) (lf 1941645)) (lf 16712114361) (lf 7084387479601361141788))) (node (node (node (lf 9740205152083657170950) (lf 7822230229749414133804) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12416622741) (lf 7674539163777948139528) (lf 12416622741) (lf 12416622741)) (lf 12839492374438441861204) (lf 1157564759124410608)) (node (node (lf 7822230220957885309060) (lf 1135006070466150452) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738221977629) (lf 8191237151226128269324) (lf 35738221977629) (lf 35738221977629)) (lf 7584129097) (lf 3408193)) (node (node (lf 12684861595) (lf 9298239993616737894484) (lf 12684861595) (lf 12684861595)) (node (lf 1026937276696404100) (lf 108861583835156) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132507192107217) (lf 3178881)) (node (node (lf 3154452519) (lf 12617441340) (lf 3154452519) (lf 3154452519)) (node (lf 12396716473473078771784) (lf 122059079008326) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 114852675792889672658419772) (lf 8412616103305648078876)))) (node (node (node (node (lf 548883) (lf 9372080982320913285148) (lf 548883) (lf 548883)) (node (lf 7181033517) (lf 15972810803) (lf 7181033517) (lf 7181033517)) (node (lf 16443482325) (lf 8117459208518689669180) (lf 16443482325) (lf 16443482325)) (lf 115457138711704186634616894)) (node (node (lf 11745222791) (lf 9298113870836938735660) (lf 11745222791) (lf 11745222791)) (node (lf 2023615) (lf 8191291192222633558024) (lf 2023615) (lf 2023615)) (lf 139652943757470) (lf 3178765)) (node (node (lf 1261038683667202056) (lf 9298059838636526469184) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 9298023808194401697948) (lf 8707529813608332689422) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 62129722662957) (lf 3178833)) (node (node (lf 10671579287) (lf 135798813253640) (lf 10671579287) (lf 10671579287)) (node (lf 5436416069) (lf 8781641052375011262484) (lf 5436416069) (lf 5436416069)) (lf 8389599349) (lf 9371846792941266337816))) (node (node (node (lf 9463472261) (lf 8855337962174994251806) (lf 9463472261) (lf 9463472261)) (node (lf 15906349229) (lf 999907975236206643) (lf 15906349229) (lf 15906349229)) (node (lf 122609976631447) (lf 9445732872617296904260) (lf 122609976631447) (lf 122609976631447)) (lf 70927023841393)) (node (node (lf 14161191059) (lf 9372062976718496792620) (lf 14161191059) (lf 14161191059)) (node (lf 12953526441) (lf 7231790286609372577804) (lf 12953526441) (lf 12953526441)) (lf 15369789637) (lf 3424537)) (node (node (lf 50029859676187) (lf 9372026958916594040896) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325179) (lf 7231970431693979353102) (lf 17114325179) (lf 17114325179)) (lf 16980484269) (lf 3211615)) (node (node (lf 1581215) (lf 846775145632071692) (lf 1581215) (lf 1581215)) (node (lf 876611) (lf 8707745992987516633114) (lf 876611) (lf 876611)) (lf 9298276040562678857908) (lf 8486276978811053899804))) (node (node (node (lf 11208302727) (lf 8486529186987256873000) (lf 11208302727) (lf 11208302727)) (node (lf 417827) (lf 9445363544462503018504) (lf 417827) (lf 417827)) (node (lf 6241869907) (lf 8781650092559614853200) (lf 6241869907) (lf 6241869907)) (lf 70926621089857)) (node (node (lf 99516339626131) (lf 7379562419573154644020) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548349) (lf 108861046964236) (lf 1548349) (lf 1548349)) (lf 9076870067985174806694) (lf 3391797)) (node (node (lf 15944730714125) (lf 9150611991234194735176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231151800) (lf 9445732842930482954254) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1974385) (lf 3391859)) (node (node (lf 12148088965) (lf 936847138716516372) (lf 12148088965) (lf 12148088965)) (node (lf 7449747535) (lf 129754989428796) (lf 7449747535) (lf 7449747535)) (lf 8389615675) (lf 8855274910680699322396))) (node (node (node (lf 110512261111943) (lf 9371756731943835041836) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702859460757) (lf 107761266884616) (lf 134702859460757) (lf 134702859460757)) (lf 138553297895580) (lf 1157564758855909568)) (node (node (lf 10268893331) (lf 9298239976024551850036) (lf 10268893331) (lf 10268893331)) (node (lf 33538661785629) (lf 8117459182130410602508) (lf 33538661785629) (lf 33538661785629)) (lf 6778593321) (lf 3178821)) (node (node (lf 121506572230805) (lf 1080981565830070358) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 129752305074196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541456) (lf 1080949679992627228)) (node (node (lf 11342766215) (lf 16577495108) (lf 11342766215) (lf 11342766215)) (node (lf 1513271053890756680) (lf 120960238452816) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 139105067180221) (lf 9371846795140289593372)))) (node (node (node (node (lf 1204357) (lf 7895981169550786134046) (lf 1204357) (lf 1204357)) (node (lf 7181131811) (lf 17181335680) (lf 7181131811) (lf 7181131811)) (node (lf 16443416725) (lf 8117459212916736180292) (lf 16443416725) (lf 16443416725)) (lf 141304358887615)) (node (node (lf 1171593) (lf 1035922479141093420) (lf 1171593) (lf 1171593)) (node (lf 1515577) (lf 9445732839631948070920) (lf 1515577) (lf 1515577)) (lf 70925010313297) (lf 3293453)) (node (node (lf 10268893321) (lf 9298113881832055013440) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 7674539167076483022862) (lf 1564735) (lf 1564735)) (lf 13429788193594314407980) (lf 3293521)) (node (node (lf 10671546511) (lf 693629112828510216) (lf 10671546511) (lf 10671546511)) (node (lf 13490512069) (lf 103364428267546) (lf 13490512069) (lf 13490512069)) (lf 8389566517) (lf 711654509474201628))) (node (node (node (lf 10000375941) (lf 7379472340983537303592) (lf 10000375941) (lf 10000375941)) (node (lf 4228243471) (lf 1071965570952183878) (lf 4228243471) (lf 4228243471)) (node (lf 16711868629) (lf 9445669823322025230406) (lf 16711868629) (lf 16711868629)) (lf 70927023808609)) (node (node (lf 7748434236364146507923) (lf 8486403089496225153070) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9150449853405299277976) (lf 8781316788803793485836) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1099008066820260036) (lf 3195163)) (node (node (lf 10404368998033204142098) (lf 954873078608461896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9371810785588751483038) (lf 8707745986390446866446) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 110620845065368920025317422) (lf 3539297)) (node (node (lf 105563720745112) (lf 12013649934) (lf 105563720745112) (lf 105563720745112)) (node (lf 1810641) (lf 8191291202118238208026) (lf 1810641) (lf 1810641)) (lf 974935) (lf 6862999529118679597084))) (node (node (node (lf 13355835527) (lf 9150620980841263448104) (lf 13355835527) (lf 13355835527)) (node (lf 1466531) (lf 8117206978352254140424) (lf 1466531) (lf 1466531)) (lf 53332555817045) (lf 116061638510497148122693696)) (node (node (lf 99516071190661) (lf 7822320306140008218676) (lf 99516071190661) (lf 99516071190661)) (node (lf 68723839311931) (lf 129751768203276) (lf 68723839311931) (lf 68723839311931)) (lf 6913040425) (lf 3424567)) (node (node (lf 51129237069837) (lf 9371981927318366765128) (lf 51129237069837) (lf 51129237069837)) (node (lf 811075) (lf 7231817312605183361044) (lf 811075) (lf 811075)) (lf 8657969263) (lf 3449251)) (node (node (lf 15369412781) (lf 12013748250) (lf 15369412781) (lf 15369412781)) (node (lf 5302181903) (lf 114362363281476) (lf 5302181903) (lf 5302181903)) (lf 139654890217658) (lf 864776896805077020))) (node (node (node (lf 7379454317793297612932) (lf 9297996777246626889772) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 466967) (lf 122054918258696) (lf 466967) (lf 466967)) (lf 53332690001951) (lf 3227907)) (node (node (lf 10671546515) (lf 9298023806540972556346) (lf 10671546515) (lf 10671546515)) (node (lf 95509714816837451367415836) (lf 8191291194421656813580) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 8120770601) (lf 3293509)) (node (node (lf 12684861581) (lf 1144046255204073568) (lf 12684861581) (lf 12684861581)) (node (lf 126458200129735) (lf 8117414150532183326740) (lf 126458200129735) (lf 126458200129735)) (lf 2056437) (lf 1117024657037197379)) (node (node (lf 11745419399) (lf 13959299123) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 140751448047696) (lf 14295916691) (lf 14295916691)) (lf 141304224653533) (lf 1116978477548699676))))) (node (node (node (node (node (lf 155653) (lf 9150611967044938924060) (lf 155653) (lf 155653)) (node (lf 2751782921) (lf 14765416540) (lf 2751782921) (lf 2751782921)) (node (lf 64327672045637) (lf 129757271130206) (lf 64327672045637) (lf 64327672045637)) (lf 9445872513900345131228)) (node (node (lf 1206988891270258692) (lf 9150449846254446313516) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1515687) (lf 8117414143935113560072) (lf 1515687) (lf 1515687)) (lf 105785658228184424664121374) (lf 3416479)) (node (node (lf 7895918115861830975622) (lf 8855464078357723643962) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139100906021021) (lf 9445723834631716569100) (lf 139100906021021) (lf 139100906021021)) (lf 7449960547) (lf 3293511)) (node (node (lf 1302559) (lf 9150621013826612281444) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 7674737328758622568468) (lf 1646665) (lf 1646665)) (lf 2023603) (lf 7379508360984463310872))) (node (node (node (lf 89070240841860) (lf 7379508364282998194206) (lf 89070240841860) (lf 89070240841860)) (node (lf 1417261) (lf 936852081955274803) (lf 1417261) (lf 1417261)) (node (lf 14967038163) (lf 8707800059272789360708) (lf 14967038163) (lf 14967038163)) (lf 9445881521099734106334)) (node (node (lf 1712269) (lf 8486529189186280128556) (lf 1712269) (lf 1712269)) (node (lf 4362543129) (lf 8117206980551277395980) (lf 4362543129) (lf 4362543129)) (lf 15504007331) (lf 3260687)) (node (node (lf 101715094446217) (lf 1144019866924875840) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 108861181181966) (lf 4228243487) (lf 4228243487)) (lf 132507057823917) (lf 3490135)) (node (node (lf 122606218076303) (lf 936823494652878856) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027399365) (lf 122056126218266) (lf 14027399365) (lf 14027399365)) (lf 16712114389) (lf 8855193845887406506012))) (node (node (node (lf 1613957) (lf 9371810772940340330536) (lf 1613957) (lf 1613957)) (node (lf 130854635823270) (lf 1071971072536854608) (lf 130854635823270) (lf 130854635823270)) (node (lf 136353804878024) (lf 9445732873716808532038) (lf 136353804878024) (lf 136353804878024)) (lf 70926889590897)) (node (node (lf 29139004497941) (lf 9150611976940543574062) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528627387) (lf 7674539165976971395084) (lf 138001528627387) (lf 138001528627387)) (lf 131407143526599) (lf 3408159)) (node (node (lf 102814874558611) (lf 1026930672914923592) (lf 102814874558611) (lf 102814874558611)) (node (lf 1441222253865320504) (lf 8781541969884674048014) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 140203907735727) (lf 3244397)) (node (node (lf 12148088995) (lf 1071955127135223822) (lf 12148088995) (lf 12148088995)) (node (lf 1613965) (lf 9445723842328297963546) (lf 1613965) (lf 1613965)) (lf 2039929) (lf 8855247889082935050268))) (node (node (node (lf 40134926082057) (lf 6862999537914772619308) (lf 40134926082057) (lf 40134926082057)) (node (lf 11363716797751741530132) (lf 8707529810309797806088) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 53332555767837) (lf 141304358904001)) (node (node (lf 7822230220957885309074) (lf 8855392017465150701620) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 68723570860077) (lf 7305793435686459179020) (lf 68723570860077) (lf 68723570860077)) (lf 8121016361) (lf 3277117)) (node (node (lf 51131384569869) (lf 9372062992111659581512) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 9445426601454356086804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 70926084186193) (lf 3539325)) (node (node (lf 1026919682362589316) (lf 999883785980239898) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 53331750412361) (lf 140750642741316) (lf 53331750412361) (lf 53331750412361)) (lf 70926889361469) (lf 9371810766343270563868)))) (node (node (node (node (lf 286727) (lf 9372026939125384740892) (lf 286727) (lf 286727)) (node (lf 101166412513416) (lf 16577708126) (lf 101166412513416) (lf 101166412513416)) (node (lf 14295916693) (lf 140753327095916) (lf 14295916693) (lf 14295916693)) (lf 9445872510601273245884)) (node (node (lf 1216014782356905990) (lf 8855337969871575646252) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1466519) (lf 7674737322161552801800) (lf 1466519) (lf 1466519)) (lf 14967029918) (lf 3211529)) (node (node (lf 1261021641035644936) (lf 900825485033406528) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 139100905971869) (lf 7231790287708884205582) (lf 139100905971869) (lf 139100905971869)) (lf 1941613) (lf 3260747)) (node (node (lf 52231030431759) (lf 9298276037806919712880) (lf 52231030431759) (lf 52231030431759)) (node (lf 5436416071) (lf 8191291198819703324692) (lf 5436416071) (lf 5436416071)) (lf 1859795) (lf 9298023787849274884120))) (node (node (node (lf 1409392645) (lf 8855301933377975222302) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 936857586157355078) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967038103) (lf 9445723865418042146884) (lf 14967038103) (lf 14967038103)) (lf 9408965512754617893054)) (node (node (lf 1812111379) (lf 9298239971626505338924) (lf 1812111379) (lf 1812111379)) (node (lf 12416622761) (lf 5682263784414951669772) (lf 12416622761) (lf 12416622761)) (lf 7852630117) (lf 3277077)) (node (node (lf 1515673) (lf 8855473088855513284672) (lf 1515673) (lf 1515673)) (node (lf 17114341567) (lf 129751902421006) (lf 17114341567) (lf 17114341567)) (lf 16980484325) (lf 3277149)) (node (node (lf 1302685) (lf 12013633548) (lf 1302685) (lf 1302685)) (node (lf 745551) (lf 7231970438291049119770) (lf 745551) (lf 745551)) (lf 16443547861) (lf 7084324429206577840156))) (node (node (node (lf 4764852231) (lf 9150485872852442087464) (lf 4764852231) (lf 4764852231)) (node (lf 1466419) (lf 7674476113383164837896) (lf 1466419) (lf 1466419)) (node (lf 136353804779672) (lf 8781641085360360095824) (lf 136353804779672) (lf 136353804779672)) (lf 70926889525313)) (node (node (lf 83418980732527781374738436) (lf 837768493180338228) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029082) (lf 9445426597056309575692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1108016365720846502) (lf 3309867)) (node (node (lf 102265051635858) (lf 1144024264971386952) (lf 102265051635858) (lf 102265051635858)) (node (lf 12953559225) (lf 8191345238716696985614) (lf 12953559225) (lf 12953559225)) (lf 139654084812974) (lf 3285391)) (node (node (lf 12148121769) (lf 891794094777851924) (lf 12148121769) (lf 12148121769)) (node (lf 1062970472298741900) (lf 114361826410556) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 17249018041) (lf 7379535384781250838556))) (node (node (node (lf 9740205152083657170948) (lf 810742497369554988) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16443187381) (lf 8117261021547782684680) (lf 16443187381) (lf 16443187381)) (lf 12839366271999406669852) (lf 9482770506747171700928)) (node (node (lf 2080579607) (lf 1144013269855109172) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311925) (lf 8707745985290935238668) (lf 68723839311925) (lf 68723839311925)) (lf 7584129065) (lf 3440961)) (node (node (lf 14832345243) (lf 9372026969911710318676) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 114359142055956) (lf 1630279) (lf 1630279)) (lf 141303419363537) (lf 3309953)) (node (node (lf 6912598055) (lf 13153894451) (lf 6912598055) (lf 6912598055)) (node (lf 1513262256791076936) (lf 129755660517446) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 141304224768237) (lf 8855337961075482624028)))) (node (node (node (node (lf 548899) (lf 9371702681051725103134) (lf 548899) (lf 548899)) (node (lf 3959808035) (lf 15973376110) (lf 3959808035) (lf 3959808035)) (node (lf 14832803989) (lf 8781541995173441486908) (lf 14832803989) (lf 14832803989)) (lf 141304358985967)) (node (node (lf 11745353871) (lf 963864884700430380) (lf 11745353871) (lf 11745353871)) (node (lf 1368215) (lf 8707800026287440527368) (lf 1368215) (lf 1368215)) (lf 53332690051153) (lf 3195149)) (node (node (lf 10268893333) (lf 9371846814931498893376) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808194401632412) (lf 84671925010446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 68727060930605) (lf 3211601)) (node (node (lf 10671579279) (lf 135802974158899) (lf 10671579279) (lf 10671579279)) (node (lf 44535120437257) (lf 9445723839029763080212) (lf 44535120437257) (lf 44535120437257)) (lf 8121131109) (lf 1080947480969609240))) (node (node (node (lf 10000343173) (lf 9371846796239801221150) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 1112511167039520838) (lf 15906218125) (lf 15906218125)) (node (lf 118211661586583) (lf 8117504250012521594950) (lf 118211661586583) (lf 118211661586583)) (lf 70927023841377)) (node (node (lf 10403111059) (lf 9372080991117006307372) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 7674512144379207122956) (lf 16711688377) (lf 16711688377)) (lf 16443613413) (lf 3490073)) (node (node (lf 50031738724379) (lf 9298276011418640646208) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 7305757407988951777294) (lf 12819226783) (lf 12819226783)) (lf 1135039063399366828) (lf 3318163)) (node (node (lf 1286297) (lf 1112497969007476748) (lf 1286297) (lf 1286297)) (node (lf 876635) (lf 9445615755937240875034) (lf 876635) (lf 876635)) (lf 991351) (lf 8855211860285916020764))) (node (node (node (lf 13355786375) (lf 8855464068462118993960) (lf 13355786375) (lf 13355786375)) (node (lf 417811) (lf 78074452492296) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 8781650099156684619868) (lf 6241869851) (lf 6241869851)) (lf 70926620958785)) (node (node (lf 117108525670547) (lf 864790090944610356) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 114358605185036) (lf 35738222026805) (lf 35738222026805)) (lf 7584145509) (lf 3473717)) (node (node (lf 33537051025429) (lf 9371972920119112007752) (lf 33537051025429) (lf 33537051025429)) (node (lf 565315) (lf 9445804900524521013262) (lf 565315) (lf 565315)) (lf 7584211053) (lf 3539315)) (node (node (lf 15369412777) (lf 999880487445356564) (lf 15369412777) (lf 15369412777)) (node (lf 5436465167) (lf 130854501072956) (lf 5436465167) (lf 5436465167)) (lf 17114833147) (lf 9150422815860589019164))) (node (node (node (lf 11342651529) (lf 7084387488397454164012) (lf 11342651529) (lf 11342651529)) (node (lf 16443154581) (lf 108860778528776) (lf 16443154581) (lf 16443154581)) (lf 1826911) (lf 1157563659344281792)) (node (node (lf 10671562903) (lf 9372026952319524274228) (lf 10671562903) (lf 10671562903)) (node (lf 68723570810925) (lf 8781541968785162420236) (lf 68723570810925) (lf 68723570810925)) (lf 8121098313) (lf 3195205)) (node (node (lf 10537312397) (lf 1080990361923141728) (lf 10537312397) (lf 10537312397)) (node (lf 98531217821732469624815622) (lf 130851816718356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140753663525072) (lf 1080969471201927232)) (node (node (lf 15503532199) (lf 13288128563) (lf 15503532199) (lf 15503532199)) (node (lf 16174948553) (lf 122059750096976) (lf 16174948553) (lf 16174948553)) (lf 141304224719085) (lf 963856088607408156)))) (node (node (node (node (lf 1335429) (lf 774706003769131038) (lf 1335429) (lf 1335429)) (node (lf 1342104577880981538) (lf 17180917879) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 9003002017000365523092) (lf 8781541999571487998020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141304358756543)) (node (node (lf 14026924169) (lf 1080958476085887020) (lf 14026924169) (lf 14026924169)) (node (lf 4362543157) (lf 78074720927756) (lf 4362543157) (lf 4362543157)) (lf 1585337444088922204) (lf 3326221)) (node (node (lf 1253527) (lf 9371900858127027437632) (lf 1253527) (lf 1253527)) (node (lf 4362592315) (lf 8117261024846317568014) (lf 4362592315) (lf 4362592315)) (lf 13429788191944845590572) (lf 3342673)) (node (node (lf 14966579351) (lf 9127223304) (lf 14966579351) (lf 14966579351)) (node (lf 110514274869385) (lf 107762474844186) (lf 110514274869385) (lf 110514274869385)) (lf 7852564533) (lf 9371657643955939688476))) (node (node (node (lf 1155205) (lf 7895981175048344272936) (lf 1155205) (lf 1155205)) (node (lf 7449468943) (lf 1112519963132674118) (lf 7449468943) (lf 7449468943)) (node (lf 14430150809) (lf 8191345269503022563398) (lf 14430150809) (lf 14430150809)) (lf 70927023808577)) (node (node (lf 1220629) (lf 9150485876150976970798) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9445399575458545303564) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 3277083)) (node (node (lf 10404369013426501156891) (lf 8855392028460266979400) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1581121) (lf 8781532962685419290638) (lf 1581121) (lf 1581121)) (lf 110621361578709332567638062) (lf 3457383)) (node (node (lf 1335331) (lf 16577052686) (lf 1335331) (lf 1335331)) (node (lf 1941713) (lf 8707800036183045177370) (lf 1941713) (lf 1941713)) (lf 2040055) (lf 7084360458003596869660))) (node (node (node (lf 13355901063) (lf 9150666016837537234984) (lf 13355901063) (lf 13355901063)) (node (lf 1466515) (lf 81372987424776) (lf 1466515) (lf 1466515)) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 117110136316053) (lf 900818887963639860) (lf 117110136316053) (lf 117110136316053)) (node (lf 33539064504365) (lf 130851279847436) (lf 33539064504365) (lf 33539064504365)) (lf 8121098343) (lf 3473719)) (node (node (lf 51131384569883) (lf 9150666034429723279432) (lf 51131384569883) (lf 51131384569883)) (node (lf 1613893) (lf 7305604288900155785236) (lf 1613893) (lf 1613893)) (lf 7584211025) (lf 3539321)) (node (node (lf 15369412741) (lf 846761396367941658) (lf 15369412741) (lf 15369412741)) (node (lf 7449862223) (lf 120959433146436) (lf 7449862223) (lf 7449862223)) (lf 2072701) (lf 8412580074508629049372))) (node (node (node (lf 1155085) (lf 7379562415175108132908) (lf 1155085) (lf 1155085)) (node (lf 516119) (lf 129751499767816) (lf 516119) (lf 516119)) (lf 69825498701855) (lf 3252619)) (node (node (lf 14429642899) (lf 8855337977568157040698) (lf 14429642899) (lf 14429642899)) (node (lf 106115557187765) (lf 8781587004781436207116) (lf 106115557187765) (lf 106115557187765)) (lf 13282160192310947151912) (lf 3342661)) (node (node (lf 14832607389) (lf 1135043453861691488) (lf 14832607389) (lf 14832607389)) (node (lf 117661167575174) (lf 7674728321559367811092) (lf 117661167575174) (lf 117661167575174)) (lf 2007267) (lf 7379400274593406222360)) (node (node (lf 15503581351) (lf 13960110160) (lf 15503581351) (lf 15503581351)) (node (lf 14430134419) (lf 122060555403356) (lf 14430134419) (lf 14430134419)) (lf 141304224653501) (lf 1134992876326617116))))) (node (node (node (node (node (lf 286725) (lf 9150620974244193681436) (lf 286725) (lf 286725)) (node (lf 3825541129) (lf 14764925020) (lf 3825541129) (lf 3825541129)) (node (lf 51132995510293) (lf 130856782774366) (lf 51132995510293) (lf 51132995510293)) (lf 9445872513900345000124)) (node (node (lf 1417357) (lf 9298023798844391161900) (lf 1417357) (lf 1417357)) (node (lf 1515671) (lf 7305793433487435923464) (lf 1515671) (lf 1515671)) (lf 105785658228184424395685918) (lf 3514795)) (node (node (lf 1253401) (lf 9150666026733141884986) (lf 1253401) (lf 1253401)) (node (lf 106115557138605) (lf 8781650055176219508748) (lf 106115557138605) (lf 106115557138605)) (lf 8255299691) (lf 3162443)) (node (node (lf 17044242358287) (lf 9150666049822886068324) (lf 17044242358287) (lf 17044242358287)) (node (lf 44535120453701) (lf 8781541973183208931348) (lf 44535120453701) (lf 44535120453701)) (lf 2056419) (lf 7379562404179991855128))) (node (node (node (lf 872488965) (lf 8855247890182446678046) (lf 872488965) (lf 872488965)) (node (lf 4094009357) (lf 1112497972765573188) (lf 4094009357) (lf 4094009357)) (node (lf 14430134471) (lf 9445669822222513602628) (lf 14430134471) (lf 14430134471)) (lf 9445881521099734106302)) (node (node (lf 1712265) (lf 9150611975841031946284) (lf 1712265) (lf 1712265)) (node (lf 8120705081) (lf 8707502790911056789516) (lf 8120705081) (lf 8120705081)) (lf 126459139874978) (lf 3293455)) (node (node (lf 10268876937) (lf 8855464081656258527296) (lf 10268876937) (lf 10268876937)) (node (lf 8523341855) (lf 114358739402766) (lf 8523341855) (lf 8523341855)) (lf 16980517101) (lf 3539287)) (node (node (lf 122606218043535) (lf 936847137911209992) (lf 122606218043535) (lf 122606218043535)) (node (lf 13490495625) (lf 129752707727386) (lf 13490495625) (lf 13490495625)) (lf 16712114357) (lf 9150341751067296202780))) (node (node (node (lf 1105927) (lf 8412616109902717845544) (lf 1105927) (lf 1105927)) (node (lf 130853629116558) (lf 1153051255569743923) (lf 130853629116558) (lf 130853629116558)) (node (lf 117661972889752) (lf 8781713137456840015942) (lf 117661972889752) (lf 117661972889752)) (lf 70926889590881)) (node (node (lf 46731190542357) (lf 9150620984139798331438) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610971) (lf 8117261023746805940236) (lf 138001528610971) (lf 138001528610971)) (lf 131407143526567) (lf 3440927)) (node (node (lf 837756402579759250) (lf 1080973869248675912) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1441222253865304120) (lf 9445624756539425865742) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 140203773452463) (lf 3309933)) (node (node (lf 15369314467) (lf 693635709898276884) (lf 15369314467) (lf 15369314467)) (node (lf 1941725) (lf 9445732849527552720922) (lf 1941725) (lf 1941725)) (lf 13872528070710259515448) (lf 9150395794262824747036))) (node (node (node (lf 9740205143286557491204) (lf 7084360466799689891884) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12685090997) (lf 84671522357256) (lf 12685090997) (lf 12685090997)) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 7822230218758660702340) (lf 963869282746941492) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 68723570860061) (lf 7674728317161321299980) (lf 68723570860061) (lf 68723570860061)) (lf 6912811049) (lf 3350935)) (node (node (lf 10537361557) (lf 9372081006510169096264) (lf 10537361557) (lf 10537361557)) (node (lf 15369674949) (lf 103364025614356) (lf 15369674949) (lf 15369674949)) (lf 8657969233) (lf 3359103)) (node (node (lf 1026919682631024772) (lf 12616958003) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 62128917192783) (lf 114362497499206) (lf 62128917192783) (lf 62128917192783)) (lf 68727329366109) (lf 7822320292945868685340)))) (node (node (node (node (lf 548871) (lf 9298275991627431346204) (lf 548871) (lf 548871)) (node (lf 3154485283) (lf 15839158380) (lf 3154485283) (lf 3154485283)) (node (lf 121510330785941) (lf 140753461313646) (lf 121510330785941) (lf 121510330785941)) (lf 2089087)) (node (node (lf 1216014783430647814) (lf 9150485875051465343020) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1564839) (lf 8781541966586139164680) (lf 1564839) (lf 1564839)) (lf 17047478430) (lf 3227913)) (node (node (lf 1261038683667218452) (lf 8855337980866691924032) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 7084401006900703232156) (lf 7305577264003856629774) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 68727060930667) (lf 3293515)) (node (node (lf 10551960982613777399830) (lf 9372063014101892137072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453641) (lf 9445669795834234535956) (lf 44535120453641) (lf 44535120453641)) (lf 1859763) (lf 900803494800850968))) (node (node (node (lf 4630618117) (lf 9298023791147809767454) (lf 4630618117) (lf 4630618117)) (node (lf 1351139265865949196) (lf 1112503470458011718) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 14430036119) (lf 8707863109667572662340) (lf 14430036119) (lf 14430036119)) (lf 2105473)) (node (node (lf 10134659219) (lf 9372026947921477763116) (lf 10134659219) (lf 10134659219)) (node (lf 12416622745) (lf 81373255860236) (lf 12416622745) (lf 12416622745)) (lf 7315693637) (lf 3375385)) (node (node (lf 1269787) (lf 9150666030031676768320) (lf 1269787) (lf 1269787)) (node (lf 12819325103) (lf 130851414065166) (lf 12819325103) (lf 12819325103)) (lf 139104127590573) (lf 3342685)) (node (node (lf 12953313437) (lf 9396215820) (lf 12953313437) (lf 12953313437)) (node (lf 876623) (lf 8117414153830718210074) (lf 876623) (lf 876623)) (lf 16443547829) (lf 7379472334386467536924))) (node (node (node (lf 9597689991) (lf 9371846801737359360040) (lf 9597689991) (lf 9597689991)) (node (lf 434227) (lf 8117197971152999383048) (lf 434227) (lf 434227)) (node (lf 136353670561944) (lf 9445723872015111913552) (lf 136353670561944) (lf 136353670561944)) (lf 70926889394241)) (node (node (lf 83418980840616371454885892) (lf 8855274923874838855732) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126003273486450842) (lf 103363488743436) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1108012517094375590) (lf 3326251)) (node (node (lf 102265185853586) (lf 8486529204579442917448) (lf 102265185853586) (lf 102265185853586)) (node (lf 17248559293) (lf 8707854072781503954958) (lf 17248559293) (lf 17248559293)) (lf 1144046262788341934) (lf 3309935)) (node (node (lf 11611218053) (lf 1112497969544347668) (lf 11611218053) (lf 11611218053)) (node (lf 5436465223) (lf 120958896275516) (lf 5436465223) (lf 5436465223)) (lf 1153058410315284664) (lf 837755299040804892))) (node (node (node (lf 11342520455) (lf 8855247897879028072492) (lf 11342520455) (lf 11342520455)) (node (lf 12685058197) (lf 9445426594857286320136) (lf 12685058197) (lf 12685058197)) (lf 12839492374438441861148) (lf 1157564759124410560)) (node (node (lf 5838675991) (lf 8855464075059188760628) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 9445615748240659480588) (lf 35738221912093) (lf 35738221912093)) (lf 8121000009) (lf 3522881)) (node (node (lf 86322065875085) (lf 9298276022413756923988) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 120956211920916) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 141303419347153) (lf 1080947480969371672)) (node (node (lf 11342766243) (lf 13154803780) (lf 11342766243) (lf 11342766243)) (node (lf 1513271052884099144) (lf 130855172161606) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 141304224768221) (lf 9150485866255372320796)))) (node (node (node (node (lf 9518817198302440767492) (lf 6641602572536254922782) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7181033507) (lf 15972884590) (lf 7181033507) (lf 7181033507)) (node (lf 16443416773) (lf 8781650081564498575420) (lf 16443416773) (lf 16443416773)) (lf 141304358985951)) (node (node (lf 95668115988614) (lf 9371909854331165917228) (lf 95668115988614) (lf 95668115988614)) (node (lf 2023591) (lf 8191345235418162102280) (lf 2023591) (lf 2023591)) (lf 70925010329693) (lf 3244301)) (node (node (lf 84122774184073) (lf 954868680561950784) (lf 84122774184073) (lf 84122774184073)) (node (lf 9298010295745849426076) (lf 7231817309306648477710) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 13429788193594314408036) (lf 3244369)) (node (node (lf 12819095707) (lf 666607515064238088) (lf 12819095707) (lf 12819095707)) (node (lf 4899512329) (lf 8781650059574266019860) (lf 4899512329) (lf 4899512329)) (lf 8121131093) (lf 1134990677303361560))) (node (node (node (lf 1122437) (lf 1080950779504492574) (lf 1122437) (lf 1122437)) (node (lf 129754989961356) (lf 1071965570347876403) (lf 129754989961356) (lf 129754989961356)) (node (lf 9076798001593970114710) (lf 8191291226307494019142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023841345)) (node (node (lf 14161207443) (lf 8855301942174068244526) (lf 14161207443) (lf 14161207443)) (node (lf 12416524441) (lf 8117234002149041668108) (lf 12416524441) (lf 12416524441)) (lf 15906676933) (lf 3522841)) (node (node (lf 50031738740763) (lf 9372062987713613070400) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 7305793436785970806798) (lf 17114325167) (lf 17114325167)) (lf 1957999) (lf 3375457)) (node (node (lf 1581213) (lf 936847138179645452) (lf 1581213) (lf 1581213)) (node (lf 1486246157188972610) (lf 8781541976481743814682) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1040503) (lf 9150359765465805717532))) (node (node (node (lf 10134610055) (lf 9150611973642008690728) (lf 10134610055) (lf 10134610055)) (node (lf 1482931) (lf 6936615357632695353352) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 8781713150650979549278) (lf 6376087579) (lf 6376087579)) (lf 70926084087873)) (node (node (lf 117110136283283) (lf 8855301945472603127860) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738222026797) (lf 120955675049996) (lf 35738222026797) (lf 35738222026797)) (lf 8121016421) (lf 3506485)) (node (node (lf 51129237069845) (lf 8855473093253559795784) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 84672327663636) (lf 581699) (lf 581699)) (lf 70926084202605) (lf 3252619)) (node (node (lf 15369314437) (lf 1062930883168067604) (lf 15369314437) (lf 15369314437)) (node (lf 6375989319) (lf 140750105870396) (lf 6375989319) (lf 6375989319)) (lf 16980598971) (lf 9297996768450533867548))) (node (node (node (lf 13490135177) (lf 7379535393577343860780) (lf 13490135177) (lf 13490135177)) (node (lf 9002857885867424759956) (lf 114358336749576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 69825498701915) (lf 3162371)) (node (node (lf 10268893319) (lf 864793389479493690) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 9445624755439914237964) (lf 68723570810909) (lf 68723570810909)) (lf 8121098281) (lf 3227973)) (node (node (lf 12684861589) (lf 1117024657037197408) (lf 12684861589) (lf 12684861589)) (node (lf 98531217821735768159698950) (lf 140747421515796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 958515) (lf 131948912312387)) (node (node (lf 11745419427) (lf 13289021510) (lf 11745419427) (lf 11745419427)) (node (lf 102157552558725185994768402) (lf 129756331606096) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 141304224719069) (lf 9371909845535072895004)))) (node (node (node (node (lf 1204359) (lf 8855211861385427648542) (lf 1204359) (lf 1204359)) (node (lf 1342130966160048162) (lf 17181892736) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1761367) (lf 9445624786226239815748) (lf 1761367) (lf 1761367)) (lf 140204578824415)) (node (node (lf 1712271) (lf 1116987273641721900) (lf 1712271) (lf 1712271)) (node (lf 3825639449) (lf 7231763265011608305676) (lf 3825639449) (lf 3825639449)) (lf 1585337444088922192) (lf 3162383)) (node (node (lf 10268876937) (lf 1080969471202164800) (lf 10268876937) (lf 10268876937)) (node (lf 4362592303) (lf 9445426598155821203470) (lf 4362592303) (lf 4362592303)) (lf 13429788193594314358828) (lf 3342675)) (node (node (lf 12819095695) (lf 12013600776) (lf 12819095695) (lf 12819095695)) (node (lf 14027399367) (lf 108861986488346) (lf 14027399367) (lf 14027399367)) (lf 7852433461) (lf 7379454319987958022172))) (node (node (node (lf 13221601413) (lf 774711501327269928) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 990906279244038224) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868617) (lf 8781641079862801956934) (lf 16711868617) (lf 16711868617)) (lf 70927023743073)) (node (node (lf 15944596496403) (lf 9371846805035894243374) (lf 15944596496403) (lf 15944596496403)) (node (lf 4094124059) (lf 84671790792716) (lf 4094124059) (lf 4094124059)) (lf 6913024071) (lf 3293467)) (node (node (lf 10404369013426366930962) (lf 9298113886230101524552) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1441187619047702584) (lf 9445615749340171108366) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 110621361578709332299202606) (lf 3309929)) (node (node (lf 1368227) (lf 882803942785318926) (lf 1368227) (lf 1368227)) (node (lf 1712269) (lf 8781587012478017601562) (lf 1712269) (lf 1712269)) (lf 2089207) (lf 7379508363183486566428))) (node (node (node (lf 13356032135) (lf 7379481350381815316524) (lf 13356032135) (lf 13356032135)) (node (lf 1482805) (lf 6936642379230459625480) (lf 1482805) (lf 1482805)) (lf 68725718605909) (lf 141304359002305)) (node (node (lf 117110136348821) (lf 8855337974269622157364) (lf 117110136348821) (lf 117110136348821)) (node (lf 33539064504349) (lf 140746884644876) (lf 33539064504349) (lf 33539064504349)) (lf 7584145481) (lf 3506487)) (node (node (lf 33537050976269) (lf 9298239987019668127816) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910847266882) (lf 7674539170375017906196) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 70926084202577) (lf 3187075)) (node (node (lf 810742502202294404) (lf 891797393312735258) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 6375989263) (lf 122058944790596) (lf 6375989263) (lf 6375989263)) (lf 68727732019293) (lf 8855301932278463594524))) (node (node (node (lf 147336437276676) (lf 7822284272944942678060) (lf 147336437276676) (lf 147336437276676)) (node (lf 93696104730989123072213014) (lf 130851011411976) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 69825364418591) (lf 3260675)) (node (node (lf 10671546503) (lf 9298059835337991585850) (lf 10671546503) (lf 10671546503)) (node (lf 139101174472891) (lf 9445669791436188024844) (lf 139101174472891) (lf 139101174472891)) (lf 13282196226605658472488) (lf 3162439)) (node (node (lf 103914386137229) (lf 1144050653250650208) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457260597382) (lf 8117450179329202356244) (lf 126457260597382) (lf 126457260597382)) (lf 2007251) (lf 711652310450946072)) (node (node (lf 15503515783) (lf 13959618640) (lf 15503515783) (lf 15503515783)) (node (lf 117661972979858) (lf 129757136912476) (lf 117661972979858) (lf 117661972979858)) (lf 141304224522429) (lf 1144000075715575836))))) (node (node (node (node (node (lf 548869) (lf 9150666010240467468316) (lf 548869) (lf 548869)) (node (lf 11342766217) (lf 14898937907) (lf 11342766217) (lf 11342766217)) (node (lf 14832804051) (lf 140752387571806) (lf 14832804051) (lf 14832804051)) (lf 9445872513899808129212)) (node (node (lf 1171471) (lf 9371810775139363586092) (lf 1171471) (lf 1171471)) (node (lf 1564851) (lf 7674728314962298044424) (lf 1564851) (lf 1564851)) (lf 140202699579551) (lf 3547567)) (node (node (lf 13745439023113) (lf 9298239979323086733370) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115557138589) (lf 9445732841830971326476) (lf 106115557138589) (lf 106115557138589)) (lf 909419) (lf 3195211)) (node (node (lf 52228882915343) (lf 9298240002412830916708) (lf 52228882915343) (lf 52228882915343)) (node (lf 4899528773) (lf 9445624759837960749076) (lf 4899528773) (lf 4899528773)) (lf 2056403) (lf 864774697781821464))) (node (node (node (lf 1409359877) (lf 7379562407478526738462) (lf 1409359877) (lf 1409359877)) (node (lf 7315365933) (lf 936856486645727300) (lf 7315365933) (lf 7315365933)) (node (lf 14430134423) (lf 8191345268403510935620) (lf 14430134423) (lf 14430134423)) (lf 9445881521099733975230)) (node (node (lf 114358739894408) (lf 9150620983040286703660) (lf 114358739894408) (lf 114358739894408)) (node (lf 3825541145) (lf 8781289767206029213708) (lf 3825541145) (lf 3825541145)) (lf 1876069) (lf 3326223)) (node (node (lf 12416393353) (lf 9298185939426093072448) (lf 12416393353) (lf 12416393353)) (node (lf 12953575611) (lf 120955809267726) (lf 12953575611) (lf 12953575611)) (lf 139104396091565) (lf 3178845)) (node (node (lf 122608365592719) (lf 999873890375589896) (lf 122608365592719) (lf 122608365592719)) (node (lf 936859236700815496) (lf 130852219371546) (lf 936859236700815496) (lf 936859236700815496)) (lf 16980549845) (lf 6641602571436743295004))) (node (node (node (lf 1006706695) (lf 8486403086197690269736) (lf 1006706695) (lf 1006706695)) (node (lf 130854635823246) (lf 76974940848136) (lf 130854635823246) (lf 130854635823246)) (node (lf 136353804877976) (lf 8191345275000580702288) (lf 136353804877976) (lf 136353804877976)) (lf 70926889590849)) (node (node (lf 46732801155093) (lf 7084387492795500675124) (lf 46732801155093) (lf 46732801155093)) (node (lf 855787295844221082) (lf 8191048000041778364428) (lf 855787295844221082) (lf 855787295844221082)) (lf 131407143297191) (lf 3162411)) (node (node (lf 86871888846994) (lf 1117002666804510792) (lf 86871888846994) (lf 86871888846994)) (node (lf 12953575613) (lf 8117504219226196017166) (lf 12953575613) (lf 12953575613)) (lf 139654084813030) (lf 3342701)) (node (node (lf 12148121763) (lf 9932529684) (lf 12148121763) (lf 12148121763)) (node (lf 1810573) (lf 107764756545596) (lf 1810573) (lf 1810573)) (lf 17249018101) (lf 9297969746852769595420))) (node (node (node (lf 9740205152082650513412) (lf 7379508371979579588652) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103916265447573) (lf 7231817306008113594376) (lf 103916265447573) (lf 103916265447573)) (lf 68725718556701) (lf 141304224751809)) (node (node (lf 7822230220957683957892) (lf 1080962874132398132) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738221977645) (lf 8117450174931155845132) (lf 35738221977645) (lf 35738221977645)) (lf 8121098341) (lf 3375425)) (node (node (lf 10537361549) (lf 1117009263874277460) (lf 10537361549) (lf 10537361549)) (node (lf 14295801989) (lf 107762072190996) (lf 14295801989) (lf 14295801989)) (lf 141303419363565) (lf 3383707)) (node (node (lf 1026919682631073924) (lf 12617932860) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 62128917192777) (lf 120959567364166) (lf 62128917192777) (lf 62128917192777)) (lf 68726792364093) (lf 900805693824106524)))) (node (node (node (node (lf 286739) (lf 9372062967922403770396) (lf 286739) (lf 286739)) (node (lf 3959808045) (lf 16577822828) (lf 3959808045) (lf 3959808045)) (node (lf 14832804037) (lf 7305793462074738245692) (lf 14832804037) (lf 14832804037)) (lf 70927023726687)) (node (node (lf 1216014783430770703) (lf 9371846803936382615596) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564823) (lf 8117504215927661133832) (lf 1564823) (lf 1564823)) (lf 139652943757470) (lf 3326217)) (node (node (lf 1261038683667218440) (lf 9150485886046581620800) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9298023808194401697964) (lf 8117234003248553295886) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 68726792478821) (lf 3342667)) (node (node (lf 10551960982613777367054) (lf 9372081028500401651824) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4899528713) (lf 8191345242015231868948) (lf 4899528713) (lf 4899528713)) (lf 9224480056518695862450) (lf 8855337958876459368472))) (node (node (node (lf 4630683653) (lf 900806793335734302) (lf 4630683653) (lf 4630683653)) (node (lf 12684992653) (lf 1112510067527876678) (lf 12684992653) (lf 12684992653)) (node (lf 122609976631495) (lf 8781650085962545086532) (lf 122609976631495) (lf 122609976631495)) (lf 70927023841401)) (node (node (lf 10403094675) (lf 9298276000423524368428) (lf 10403094675) (lf 10403094675)) (node (lf 16711622837) (lf 6936642381429482881036) (lf 16711622837) (lf 16711622837)) (lf 15906676963) (lf 3408153)) (node (node (lf 32437673631771) (lf 9298239982621621616704) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325087) (lf 140747018862606) (lf 12819325087) (lf 12819325087)) (lf 15906676909) (lf 3162463)) (node (node (lf 1302681) (lf 16577036300) (lf 1302681) (lf 1302681)) (node (lf 745539) (lf 7674728324857902694426) (lf 745539) (lf 745539)) (lf 16443416757) (lf 774704904257503260))) (node (node (node (lf 10134560903) (lf 1080956277062631464) (lf 10134560903) (lf 10134560903)) (node (lf 483379) (lf 8190984947447971807240) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 8707863116264642429008) (lf 6376104027) (lf 6376104027)) (lf 70926621089889)) (node (node (lf 99516071190675) (lf 9297996781644673400884) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126004372998078618) (lf 107761535320076) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1108016365720617126) (lf 3457325)) (node (node (lf 1286173) (lf 8855464086054305038408) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 8781641049076476379150) (lf 17248559289) (lf 17248559289)) (lf 139654017630382) (lf 3482023)) (node (node (lf 15369347241) (lf 936830091722645524) (lf 15369347241) (lf 15369347241)) (node (lf 6376005711) (lf 122058407919676) (lf 6376005711) (lf 6376005711)) (lf 8523849851) (lf 8412553052910864777244))) (node (node (node (lf 13490004103) (lf 9297969755648862617644) (lf 13490004103) (lf 13490004103)) (node (lf 16443220149) (lf 103363220307976) (lf 16443220149) (lf 16443220149)) (lf 12839492372788973043740) (lf 1157564759124345024)) (node (node (lf 5838725143) (lf 9150666023434607001652) (lf 5838725143) (lf 5838725143)) (node (lf 68723839311917) (lf 7674737324360576057356) (lf 68723839311917) (lf 68723839311917)) (lf 8120999977) (lf 3547567)) (node (node (lf 103914386186389) (lf 9372081013107238862932) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 122055723565076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507124990160) (lf 85768349966364)) (node (node (lf 11745435815) (lf 13154312260) (lf 11745435815) (lf 11745435815)) (node (lf 1513271053890756686) (lf 140750776959046) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 141304224768189) (lf 9298059818845317169180)))) (node (node (node (node (lf 1106053) (lf 7084324430306089467934) (lf 1106053) (lf 1106053)) (node (lf 7181131823) (lf 17180917811) (lf 7181131823) (lf 7181131823)) (node (lf 14295802005) (lf 7674737355146901635140) (lf 14295802005) (lf 14295802005)) (lf 141304358887647)) (node (node (lf 1171597) (lf 1026915279752134700) (lf 1171597) (lf 1171597)) (node (lf 9076653869361316282518) (lf 9445723832432693313544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010329681) (lf 3260685)) (node (node (lf 10268893333) (lf 8855392024062220468288) (lf 10268893333) (lf 10268893333)) (node (lf 9298023808193998979228) (lf 7305604285601620901902) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13429734148749317144620) (lf 3260753)) (node (node (lf 14966579355) (lf 806225706286743560) (lf 14966579355) (lf 14966579355)) (node (lf 5436416009) (lf 9445732846229017837588) (lf 5436416009) (lf 5436416009)) (lf 8121131061) (lf 7895918118056491204636))) (node (node (node (lf 13221568645) (lf 1134993975838244894) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1071965574978715718) (lf 1433647) (lf 1433647)) (node (lf 14430150857) (lf 8781587036667273412678) (lf 14430150857) (lf 14430150857)) (lf 70927023808625)) (node (node (lf 14161240211) (lf 8412616113201252728878) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 8191020978444014092300) (lf 16711622825) (lf 16711622825)) (lf 16443547845) (lf 3162395)) (node (node (lf 10404224882845128286226) (lf 9372081002112122585152) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 17114325151) (lf 8117450176030667472910) (lf 17114325151) (lf 17114325151)) (lf 110621361578709332567834702) (lf 3514795)) (node (node (lf 1581209) (lf 9529876494) (lf 1581209) (lf 1581209)) (node (lf 1712325) (lf 8117504225823265783834) (lf 1712325) (lf 1712325)) (lf 974951) (lf 9297933718055750565916))) (node (node (node (lf 11208351879) (lf 8855473075661373751336) (lf 11208351879) (lf 11208351879)) (node (lf 1532083) (lf 7231763262812585050120) (lf 1532083) (lf 1532083)) (lf 1810525) (lf 116061638510497148659695712)) (node (node (lf 99516339658901) (lf 9298023803242437673012) (lf 99516339658901) (lf 99516339658901)) (node (lf 35738222026781) (lf 122055186694156) (lf 35738222026781) (lf 35738222026781)) (lf 6913040457) (lf 3359031)) (node (node (lf 33537051025421) (lf 9150620998433449492552) (lf 33537051025421) (lf 33537051025421)) (node (lf 680003) (lf 6936669407425293664276) (lf 680003) (lf 680003)) (lf 62129856946257) (lf 3408249)) (node (node (lf 12148121733) (lf 10335182874) (lf 12148121733) (lf 12148121733)) (node (lf 7449731143) (lf 108864805060676) (lf 7449731143) (lf 7449731143)) (lf 17114816699) (lf 7379562406379015110684))) (node (node (node (lf 13490266249) (lf 8855274919476792344620) (lf 13490266249) (lf 13490266249)) (node (lf 516153) (lf 120955406614536) (lf 516153) (lf 516153)) (lf 69825498701911) (lf 3195139)) (node (node (lf 14429659287) (lf 8855301948771138011194) (lf 14429659287) (lf 14429659287)) (node (lf 68723570745373) (lf 8117504218126684389388) (lf 68723570745373) (lf 68723570745373)) (lf 7583899689) (lf 3260741)) (node (node (lf 14832345237) (lf 1135039055815114848) (lf 14832345237) (lf 14832345237)) (node (lf 127008023060679) (lf 7305757411287486660628) (lf 127008023060679) (lf 127008023060679)) (lf 111830139851395718072385586) (lf 1135033558256894019)) (node (node (lf 15503515811) (lf 13288529990) (lf 15503515811) (lf 15503515811)) (node (lf 14430150867) (lf 130855843250256) (lf 14430150867) (lf 14430150867)) (lf 141304224719037) (lf 1080949679992864796)))) (node (node (node (node (lf 1335431) (lf 9297933719155262193694) (lf 1335431) (lf 1335431)) (node (lf 1342130966965370924) (lf 891816085010481203) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12618104422856248672278) (lf 8117504248913009967172) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204578824383)) (node (node (lf 1155209) (lf 1135001672419639340) (lf 1155209) (lf 1155209)) (node (lf 8120639541) (lf 7305550241306580729868) (lf 8120639541) (lf 8120639541)) (lf 1859683) (lf 3211535)) (node (node (lf 12416393365) (lf 1116998268757999680) (lf 12416393365) (lf 12416393365)) (node (lf 4362592287) (lf 103363622961166) (lf 4362592287) (lf 4362592287)) (lf 139104396091621) (lf 3408215)) (node (node (lf 14966579343) (lf 846751500763291656) (lf 14966579343) (lf 14966579343)) (node (lf 114912455614601) (lf 114359544709146) (lf 114912455614601) (lf 114912455614601)) (lf 16980582645) (lf 8412471988117571960860))) (node (node (node (lf 1220741) (lf 8412490009113151242280) (lf 1220741) (lf 1220741)) (node (lf 131404458745999) (lf 999913478498795600) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711852233) (lf 9445723866517553774662) (lf 16711852233) (lf 16711852233)) (lf 70927023743041)) (node (node (lf 46730922074131) (lf 1080959575597514798) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550665754) (lf 6936669403027247153164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7449927751) (lf 3326235)) (node (node (lf 10404369013426501148690) (lf 9371900862525073948744) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11806492703664705601592) (lf 8117459183229922230286) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 140203907735783) (lf 3178861)) (node (node (lf 1859747) (lf 990890333842407438) (lf 1859747) (lf 1859747)) (node (lf 1810629) (lf 9445669799132769419290) (lf 1810629) (lf 1810629)) (lf 2023655) (lf 810733701276532764))) (node (node (node (lf 7305658333200028598407) (lf 8486285994806401679404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716799950966136882) (lf 7674512142180183867400) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 51133398294557) (lf 141304358969585)) (node (node (lf 6641530511650192507012) (lf 9298059832039456702516) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 68723570860085) (lf 7305757406889440149516) (lf 68723570860085) (lf 68723570860085)) (lf 7584145449) (lf 3522871)) (node (node (lf 51129237020685) (lf 9372026963314640552008) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868501719538221060) (lf 8117261028144852451348) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8657969261) (lf 3219847)) (node (node (lf 1026919682631073954) (lf 936833390257528858) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 7449731087) (lf 129755526299716) (lf 7449731087) (lf 7449731087)) (lf 70926889492573) (lf 9150449837458353291292))) (node (node (node (lf 147337511018500) (lf 864785692898099244) (lf 147337511018500) (lf 147337511018500)) (node (lf 1515699) (lf 140746616209416) (lf 1515699) (lf 1515699)) (lf 105785658228184424664186958) (lf 3318163)) (node (node (lf 14429708439) (lf 9371846811632964010042) (lf 14429708439) (lf 14429708439)) (node (lf 139100906021045) (lf 8191345237617185357836) (lf 139100906021045) (lf 139100906021045)) (lf 7449976939) (lf 3211591)) (node (node (lf 121508719730837) (lf 1144052852273938528) (lf 121508719730837) (lf 121508719730837)) (node (lf 1035945575462789254) (lf 8707745989688981749780) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 2007219) (lf 9297933715856727310360)) (node (node (lf 8486285992611741450374) (lf 16577593424) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1744981) (lf 130856648556636) (lf 1744981) (lf 1744981)) (lf 139104664527037) (lf 8486529180390187106332))))))
set_option maxRecDepth 524288 in
private def p27215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31121facb41161a0c86114808081971a643998745019611941908617091a067c5864321988a08a428c40cb8d2a1d5435486910eba1adc34d86e50e3a1a6439987451a7a28d46228b43147628dc51c834d033e12342458615083a108c11485190bb611842ee85e501322a340128d2d127610ec20b841503722e142c78169093e2ed4055813907ea04f406585770642041c3a8818f0ec21b0a696c43d1a5924ee49d87e50cbe06cc2264d3d8c2e123469e819f168134f611486170912123434c87330e8a0f0c28c85170bb6129c0cf834d0cda10e468c80a698370efc1e683d107a630f45a78b3e966b17dc1b383cd07a20f4c59a8b4f18351aee3a586ba9a43104c0bf84708bef17dc6904b1b833e065c58d4d2186ce10a41b383d107a6122c24486171a420f0c55383991a7701641bd4d2187a20f4c6904b4f833e270e30b848c8bef0d9c69183d107a6270c5a745ef8bde17dc2c74d3980a60e6c1be4d378482153a5a7c4290916122430b819f16772cec1df8b4e938701ec1e883d307c2115c1e58429073212241bc837b0b7a185c30d81fd00b2016c4e18297025634d62e5844a9a4b07ec1214c15982a01fa1b3cd23079a0f3c1f283d107a60eb41d583e11a4a0d9c5f48059165134ae0908c55882e03821b3c36717d12e562f3822b02c61464635808086cf0efc1e1839906f60df42e08425085a34ac1ff83670872105c20a8b950986131c698858f0c2634cc3368b2901323152699c349069e0a5a698c25b04b2008a62ac5db0bde2fec6018a7915ae2dbc5e7802502be08ac629c07d182b31ac28c4b95960a314c62a8b950056057c03e869b0dca1cb423785db0bce30541a68d2d8ade19ca695cc0507320dec21684250b820df41e184c3098e28246968d311a562ca2698c44d025604a414b83490ce215040538d2f83320252696c6130c32163c14b85c702561132695c5cb052e186411f80950a9619942e585c7052e163c19785d89a4b0f3c5ee4d23879e0f045ee8d2b07820f341e98d231a4a159c30b848d0a96024c2148b349a570f141e083cd079e0f4c6938d29166e347c60c4d29879a0f4c24c8b3d1a3e3072693cc310932309a692c3cd07a210a460d4d2387820f441e9848b0912185c690c19f1675347e2148d1d833e122a678c02d19e106660cc819d052d346e39987448d0716f419886828c4f16f43134d19806e0e941b44d17856e082a68ac25501ae0ab413a42c784ae0b1a689c267023e037a34ec0650d3a1d743444d11850a0a040d44d0f8d361404372870f8e1e0ed2686c6f30e25342e0168d0980fe341e1f58d058d361b9438d42c7865e0b1a681ccb701bd1a363aa868c9a031d7c3a04cff8896111432f8cfd8b46173215fc24f057d1d963b3876499f711540c3813899f302ac09c4cf799de01fa379c75f0de533d609c8cf398e21a42678c07d06be33be34d86e50df533b613680de99d71c043aa86a099d31cbc3ae871099cf01843b1c3e1014d1bb637686ef0ec53396199824096b305645ac4ce383e6133236bc32919b9098636b8260995f16ec6574ce18852122a66fc129037133760f782408887112c22181250835336e2c3860499b316ec15b8cae99af0cd42a44cd5851a0a0410545cd8b760adc2e64cd38b761732668c12101bd333e158832b06a133360b08ac484c309341304ccb8b7a174c3114cc984aa0c2415485a904e9331e03080a6996316fc6584cb984ae32e2662c255055209d23abc6d10ead2de62c2860296af2d5c0ac8b78998716a430246878d0e1bb2660c12101c132fe0a88afe997b128425c4cbb8d62043a65cc327058d1cee3a7873a996f16ec2d282af0b9932d6063810c99671b443574cb189421332368c7610da11a0e2eb8626867b1b4434186e906791b5e36886830d5e0432356c10d04fa1b5c35646eb83f6150426746b18d621d643754caf8b3e17322c4c589052d32b614b84230336040a655c5d30b1d32a609480788d67040c14b46858d0a1aca633c25718cd329e12b85bd0bae163a652c12500f1319e2eb8c66848f08a42808518848b0914146824683ff06f40ff46ab8e961aaa305c1950322052c12b82c90b020a5a303c60b0af2181a651c2570baa0b32650c257058d327e18e834304fa1b5c3734c9d8b7e07dc25184ca9937248c4bc865112f92c5e496898b0c6a2632586c14f02be05645868b171933065c64bc0af028d32562d584b899272ce41148a9c99230ad4105473d88520dea27dc6f909f619fe33f873c8e871d0c37ac7550de9323e158820b191b0a341a844218b721082645c1f3099d32260fd84a1099531f61c78c7c8d8f1d743634c8786a612b401483608cf701fc34a867b0dea0d82642c4ad0a2d320e34b8c818e961caa365c67f0d9531fe08e80de8d931d7c3644c6d98da1b2263ec04900cd1c7e20f85770e3e1d843a846fd8eba1bf263dc5010a2d1b5e3b386d698f31b1c3ae869098ef012c0464c758d2231ce3ae869c8233046414b4c718eba1ada637c6b918db1d7c34f4c6b8e8a1ccc34c427b84f209ec19f4c698b7e07cc14b4c6786620b3a632c3310bae0b2a0eac1c503aa008a631c31f068513460fd84d098c331844c484eb10b1318626984d910b5317e26984d712b531760f984ca81ef10d407b844c98b707cc1bb84cc98b30a6c12682e704bd315e0e081cd0045) (q (ReplayFast.packedGroup 6 0x35d604380a693830f7c4e04c5f87ae317a6b9c6bb0769102620484150b1d35c6229813c8233049c08c4d6f8d3601f26b6c6fd0de135ae21681029837306c37f4d698b4e18126b3c617091135960558155027103f607c80fd0045358e639808a8d471aec351808a9ac316ac20d450f8a1e11ba6afc6f108a61b6a6aec0530045356e21483789ab31a7c0464d578a021c126a0cd4106c1355637e836e9aa70e241af4d518d9a1c3a6a7c4e909d6019a6a6c165192d0dd620e83749a97113c3874d49837a008a6a3c453027535160af802b010512de0b28760896312c425b858e9a8710141b14cf5807e350a671c74d0a71333e2298af298bf12fc1b84c4186e214e4609c74d0e052f0615d82209683009403e4b3b8a021b6a54ec4550e9d2a36023808a823f044c08f82969383011c11d808c8ed7011c046476780b202523b0c0af01c11d7e2eb833105911d760c38cfb0012022a3acc02101bd04d609a86da8eab011c3488c7301191d4e046800b04390ea61a983a88ea3160459d40f78b8203da3a7c02b19e91cde1e68c408cf70f346094611879a2f022dbc3530cf513062db84c086bf0d4c1af436386a60d8a1aec35306b90d861a98360883f16e420f45c58b6617122dac5b50c210dd61aa837486db0d541b6437386aa0dca1b8c35506e11cce26a8c5e84bf093412f4263849a098a1b7c35506dd1cbe0b28b408ddf095c4e046e5953a0f3454646e18dde1b8235ac6ef0d6919f63ac867c8d031b9434046cd8dca1b3235fc6e50d7d1a9e37286a68e0b1d7c38246778ebe19da391c7370e451b3e3a786ce8e1b1d843a846c18ece1b02385c7330ed519e63aa86788e031d5438046db8eba1b6a33ac75d0ce91c263ae872e8aef1d4c2bb43b58e160ed2383c70907691c1638383b48dbb1c341da46db8e0a0ed213ec6dd04f91b6636d827c8cfb1b6413e40158cfa005233bc67700291a0634080148cf319e400a46758cea0052649c353072a12b40148c9298ef0f6463b4c8b8b7e338a375c5bf0dd532263318cce990f16fc6444c5d8b7e322a62cc395190d188e2de8622859f095c16742cd84ae0b32315c5bd0c5518962de86248c5316f431440b984b602e213ac25504e913362df84cc89a316fc26844c98b7e13222cdc59b18b1316e2df8c5c899716fc26544cf8b7e133a2c1c5c118b510d62e084348797160c1e54cf582a202ac67a80829a870a5c08f826901bd3506379868a9a530d4c6944d3f8402129c0f0474d8e661d3269ec60f0a751a4e3af86929a5b00fc0f04d29845219ea349c6931a4d348e0278d229a4f08a403f4d2380a20a5a690c4a70a3933e6114808299270d84632c7430a2d31161c2802d187a0fb2620c02518811a3e372868e98832f0461ec71318372d4403e4c1387160fb25e0c38d07d92ed62f3846c83cf01241b341df83ce006c0ef4a9d953a0f541eb8c508dbf09f437786de8d731d7c35c4b85804203925a9c68b16a31d7c349474b84ae3192395c72b0e961bda5a1cb4315fe056c5634b4382ae058c5e04b418326325a59fc5e70a312cf630c823f0a950b2e12b832f05952cee2c284cd0a9d2ce612b82ca966f0fdc2c74b358b9619b23a8c7510aed2c7609e800f04412c6e00f81e0962b007c0ee4b0d894e145a33dc02d095a19ea585c46b0e831b0c389406b8e821d7c389406980d6000403446a9819a1d543544af3815604f235bc6b70eba1bc2390c7590e412aa60f782428593095c16447458e8a01fa551c017003e08d40f04a9f83c609a414b4a9d951a30dc1ed8c34951b0f441e78c408e8b1a643998745190928ee08280e0947318842464a378ad628d630b854a8f6708d43d949c18baa0b224dfc49508d926f615883508e530eac67c46e38e961b8a34dc6e50d351c760ab80808d871d7c39444fb804a0f921fac02500fd0f961d68c1487c717042de848887970a242c684ca875313ec1b040cb8796032c1df83c307ea0ea41f283e307a20f4c3618b3b137e2a8c4e08429073217dc245848906f2017402d81a1163614fc14b812b035611143f5841702a22c3a361c3cb01960ea424fc0590bed0f2e06583bf07ea0f3c5fd40cb87ea0ea40658d23079e0f941e883d3075a0eac1f0849f17ba1c7403d86c30796014c02c8a5716720094214848b0306065c58a8c9300fe1a6434887330eba1d1435b85190bb617845988d21161624ee0a88cf88e3b10a4245819f166e0f1c54e46c380f60f2c214848b09120e040cd819f034216f459d89bd0c3a130c263829702561b0c25c858f080e0ff42238019004232dc15b81e28d8710442e48446893f0ea406583cf07a62cf468f8c3087eb0ea406583cf07ca0f8c1e883d308ae12641fa8d291a4d0fd624f83f48bef0e6439e449f9a3e301a1fac3c315522d4c5a884290732122c2448379032e14fc58e815903561faa1d4c0cb079a0ea424c8bee87530f345eb83cd077e2f9a1b3c02500cd032e69183cd07ca0f4c1d683670bee2cd41e183bf01960ea41fa8b41167e2e5454f43f5877e032c1d483c3079a0f441fa8b4f18790fd61e683e507a20eb40cf848d0c2e2bcc5ca8c4487530f341e883d318262d3c59940cb87860f341e783e507c60f441e983ad07560ea41f08c1b01962a7c5a78af28197032c1fa849f029e057c0ac819f091a185c5c28c971769127e0408b4f0452) (ReplayFast.packedGroup 6 0x1d743484ec583460532761c393008e0f4c348869518e61a34046808b00ce3aa4075832303d20a9c3564ec182ae1d7275fc04707a638a671480649d7b04942264ebb80920e240324eb98042006c0724b85807e2e140f247178e2e0faa6cbcb511b2d3ade1e98b511d6b1c4c75a4d079a0e01f275ac39107d53ace2b283f09d630e4c1f54eaf802e370a3abc75704c53ab601f80e51d5700840f14e9587b20dba439c3d307d521960c38a8c90c7057403e417f82fe038a2cac5950b891eae17682f105c2231a16ec86305ae1e9c16987aa85af218c16b82dd10c9212e74a884b09b6211a431c7a910c60ba4439487982f60c4a07ac0f5110a21bc169887881eb03d443982df10c903d616c82eb10c503c607a80f100453aa61c9802900c91d3e3a789d09d4f00b403f4e9b87a6023234ec0470d3a0232542ca851d362a1a752c17b0bfa11c2751c71107dd1d766388c7307ba1d72750cb510e260fb274fc4ad07220d82524c047009629226d9c02d1b653a7607d80229253130c1c04843808e02223b2c929126213ac42147358eca1cd264fc1e9193d3a6e1ca838f182d2a161c8838b072e2a1247ec2f505ba23f274cc3d307d93a5e68683ec9d070fb40178e508f7f1efc3e682df0ff539fe7418e7e9d2b13d426f89569d27137427984f710b13a460168cf706bd3a3e1e683ec9d1b0f4c5914e8b8b7e16f42a34e89808e019a743c03f01bd38ee1a9815d19e1261e5cd85b71579240e1c98e3a91db261c48182df11d933ee6378cfa9d0b00fc07180e104aa37e2741ce831d0a13dc27488549d0b3a0c42d84f113093a0e27984f909da214a740cd2300f139fe73f8e81129e13bc4ad4e8189d613d44a84e7f9092212c27388449cfb10d41bb844c8edf13fc1e886da8a1b1dbc28686da9cf7060c20e84849cf3060c2454e7782ea0d340dc4e7582be3954641846a9ce71bcc6c14e71885a31a2737c44f079e1c12736c43906f539ae02583709cb32d446398e5900f90b2e2ea82ca9cd305ac0a3436f80960dba733c1970915399666780cd05be11ba731c5e708dd35962298d649cc31cac2374e5f86be1cac2354e5d9a0a0fba72dc26701bd3966000808a9caf14041104e558056057c03e4e5380920dba728cd0d06bd393e0ac8e4d805a01f2287c353005a10140af807d0d221a5434b86db0dea320428783629c971504724c1fb0995043e087849d0d6a1ce2723c0231a6207d414b4e45802e007c0f24e43870a0faa720c31f067d38fe0758cb4859705041654e3d9c7a212c42384d5108938f671e84ef09c6253271ec95709b2254271dcc5919261bd41d6871507d938e61e983ed0e36023271bc5d30c4d26fe22789be9bfb061c22a8dfd01151d8609087609c6b0f442ad83ec9c3f0d5470f4e338e3631da718c49307d138be0248c5f0ab638b670c86109c5712642ae83e89bc3378464b416d82da325a714ce1d07d5046e095811b052d2f063648b510a0208a403f80051782052a099c6c916a214041148705010201fc09980050441389e1da8c8108d132660b28c989c4b06ec33b4e238cf21a5263acc751381358e6b187108e371a9c38d4e218db61c4270fcc5f09fe37ca70ec68f0e35385e2808e169c37185c2474e178ac201241e6867b0e261c4438a8d010dfa1a3428b8e059c0a0dc239bc3cd1c2e1cda70ac6ef029936a61e680251c1e36a470a4e198e021c5270ac0490d161bfc70a4e17809201f434886950dfa1a3470ac3711c27137c0f3406b8a2e01ac33d4e119a02145a635cc6b00fd383e012867b1c1b341403f4c7b9a0231ea705c4530e0938260cf848c9c0f00ac03f4e0589b231f2701c6f118e637d2700c01d00f137fe3788a3a9bfb1a9c3874dfb8412081c62b8df9815a0a5a671cce30db92ce62ea8b389b3f0f5c6cf4df7803a03926fac04b07b2022a6f9c7010e0d37c6216837a947700a41af806507fe28ea6f7ccb7088d37b659d87269bd7140410e4de980a60e8439e4de79b061bc4639823b18ed379621484cb07011a0634086fb06c1378e1ff835e8663175c19886249bc30cbc0a54d83805e360a6efc4df06e1377628385389bb71bf462f4d878d72361a6ecc5010a35375e1ed86da9bab0ff42c74dd3855a09d26d5cdab0105374611e823f052d373e3458b511681373603e8dcb8d2a372637a8c589b8f072401146e18dc215da6e2c05500ae0a5a6e1c01f03c531e62808229044231e40404dc1824a1d82652c033194936fe08a82969b7b017414b47298e52022a41cc83909ea22326ddc0af0066104c09280e09b73108c1fe4db7811631d403e4db5808e01926d9cdab00f936c66778d429b5f02bc06f8dad8386008a6d5ccef06c136a65a8807e9b4f02ac0a88cfa9b4b0dc411b84bb0a91368e058858e9b4313b43d24d9f8a0e1c126cec03f01c1366e1ee876a98ab010462a4d8987ba36226ccc02103c134b6696827481d30dc46758c7681c703a400c80e296a70fd45a983669b2f088c03f4d95832602526c9c03f03c200840704d91865a1bba6c7c5070db536360c1893a9b17057c2028cf09a5701046954d89830e022a6c3c731090136162f9858e8ea71a6434886cb18e61d4a6c1c40506bd36065a880809aff0aac13a4d7d8d22020a6bdc6730ce218ae2e9862a9af306ac04a470d8662175c31546af8e1a1aba6bbc4a10995))) (q (q (ReplayFast.packedGroup 6 0x33d232bc6a910e600b432b89a706a6094c128868106c21bc433a80470ed302944ca4681895a0eec4ea465790e600b41a9825304a2012c1ec86810cea19e433b86f10ed21a8437f835f06c231dc1b8846308ce08dc25d84d309aa15242a785690ad6183432b8a44934f053c4d18873005a0d4c1298251014a269c01f89c51332011c4f1867500421a4434486f100fe019c1b082231a7d278e1a9825304a2011c33a86891bfd27160578163029e00b41a98253049609446a489c51da21bc433a80471322267c1368f47023e037a4e2c3ff1981269e016835304a609444d089dd008e02bc33a86890de23d8a439c02d10e61aa44d189f9134e288c50389dd138a014c39e812513c60e4479b871316a21bcc726835f029e058c1ff80e313b709b44ed4a078d52281c4e34a2387a600b41a9825304a2012c1c286751c461bc4388835f08c60faa503c9a713f200b47ad8c9907fe0e441af86f50e2a3cdc50349a793f2288c4d186a9132a269c4cc4a2387a600b41a9825304a2011c33a8e230de21c4476984631d61269e4fc83531932288c0b18e231c9a011c5a889a70e263d3a511c9f910e600b45118165015e011c6768f47133d33b612580450096011c4d0899106f60df4518c42d098e33d2511c3d306a6094c12886790d42022c0c18d4c93bf00cc08e81651b5e01e24d1c1591c9e33cc12748739eae268c0b1815902be053c1c1802d06a6094c12889df14463b441ff846310e61c4c33b804b1eba3d640198dc094470e0c12982510de21bd433a871500963cdc7ae8f59015e0e8450f8f451461277e7ab89a302c605640af814f139e277c511811d006602bc67649a382c605640af814f070600b41a9825304a23d8433a86890de21c44768846310e6273c4ef89a3015e3d8e01f8a3a9ec30e0c02389a3132a26644cf8c99134e048479b87130de63b441ff8f5f84da038a7abc38306a63d5c7118e4d0d52011c3488b511346265463887131e6e093c4d38c9913313d5e7ab838306a633c472686a907fe1a44638824f1eb23d6c7aec3a113953d6e019811d096d3d661d089dc849f094c1278d709eaf0d4c0258e2384a609440168e231c99335e66b85468d030d541298251005a12b41c38680849b094c126802b02be033272dc11f1cb53d561d08ca48d5300b4129824d1caa10143544ef5807e3bd26d8c02d1b62395276bc5611dad3d4e1368d491ea3047c7434f4187a63d027a7c3911e6d1aa60af86a90d293d361a98cf0802b094c12883531e9a1aac00a4f4d84a6093420280cc9d5301247544f4b879a0e346b74f499a1a0fa27a3c169058206540a24f45832e05a40a34f43889e39d21bac4bb06ea122a677ccef1a893d062b083ec9e7f12fc11d88b89e7b355c3894f3b819e008a79ccd4f07d93cde1e7849307d53cce0148f329e6b00a41148f339b9601fa3c1c4d91add032606487829e630f442ab83ec9e5f0fb4349c6930e253cb61c682291b513cae1aa844f07aa1b6a70fc38f1c3d3ca6227846e8e2f11ac1e78c810e2d04366c1810c86df0e241b74f2788521112792c3dd01153c8e3518d649e430e2c62f4f1f871e317a78ec4ff0aa6145a6c8c5610cf50c061808d909e3702bc0a24d4980ba3522720c42b09150d961b284b9078a106a65dc6290d060cac18940db8b5e036c6e94b5581d60a8c65d8e408ddb2d540ac8aac8bd32b342e8c22917a10cfe152859105b2174419f86ed0bd13b362cb8ecc857f174415f4f19866a18a278bc64b0689087e196854a8437346c123413d8d8e31c410f821b0766003c09e46b18d62042a781c3df1e053c562f7866c9b9f00940238dcf00cd369615782748dc70f646d242f982ae0af404182f90dc61a5a789cc7516810036006808c9bbb1d346ee4f118c3606842464f0f8cf63b3c3884e33806a099410481dc8beb38cc33d45ed8bea17b2786c05900453c2e21684c7052d21961ee88649e130e5c1f645ed8bda163a77ec049071a3bf4308448380b21c64241874d076614da781cf0301193c1e0258c5e9df3114c77c47418e8211b2710ce2107d13c1663a83f4921f19044874b1b802e2c6a781c6a50e9a14ea1cfc39f1e03014c1be44c98942132277fc3d3008e0fb477ece1d00cd1af61f68e1d06cd0ec663989c0875f1a7c5a88e5480230ebc00883b11df20af435e8efb8d96088277cc2bd02b604f277bc0b30322051a77ac26d03b93bce0ba834d062d3bc610381bd03b93bbe056811501c93bb664180809dd712cc257858e8a7b397472a44838e321c443a68709090611fc0c1841d012a0e0411b84bb0a793ba60cf8429012a0e0424782370976183429e4ee789260f3c1f740cb87da032c1f84c2f87a20f3c6174ee5806e0da2771c5e709fe314a715c3d11b0634347154ee1837a33d276fc05909860df276ec0290e261c4438a86f30dfa1a3470283609db70f442ab83ee9d9f0f647674ed987a20fb276bc3911d2f3a5c74f4da5809631cc37e8da501191aee0f081df037e09bc2c743b58a02089c15e83b50dba1aec365813d001e395a76ac25d0576176c18a4ed380520e4c1af4ed1805a0d7a767c6fd18e6012c1b7808b083a39e26b7c04906e11cb62368d6f0e5932d602c873c84f317ec2994111853a32d2085c11104f2042a766c29f0b8936f602d8dbc9d9700ac03e8d051d1d3b26149820a9d8f) (ReplayFast.packedGroup 6 0xb403d807f1d22342c34a83ff09261a3437a8bfd06c23a9427584d309ce01a40828813107610b42128e691cfa08d44534e69885a016421e85cb06fa131c59e8296907701641c08447098e345c11a883a9027016420e847908ee0e0422384c71a2e172c69781990a8a204a709cda9005a39a41b086f10df61bf43478e131e9539a60248d4f09a61a2437e8f4a9b5300b47348c0907a236a2734cf2b17d639a41e78fc38e4a300a734c02d1b530fb46d487130e2a088c5a886f30d1a01f4768836107fe129c1128bd11a5a2dc44e580c502a22ff40348e6917493f060bd84709cd308046cc8e689f7f109c2c74fbd85520a5a7ddc41b08913ee60168ed69ee300b47b84fb78ab630221b6c41d09a60db26cbc02d049e3a3c25387131b2e07827dac26701c53e7e04b8f9e9f67067c04a4f9f9f3e2b4a7d8c4931f5b360c3958fac9f5f10740c182ac9f5b114c202815508d53eae13480e29f3f025c7cf4fa98b8216f42474ce38a0e338a7cfcad90d6a3e0c1e883cd079e2b6c5688ad70e4b01647cf46b58132291a086c7250d6a04327d3c17701c13e9611f8d2e9f33067c7cc4fa382423d7e0ba8f5e9f43179c0ad846c9c0b01247024d3f9a7e3cda7cfc429033e123c1c08545012938160148e049f3b34cc0dc4f9b879e113c79e8f369c630f3c7184f998c2e10a42474f9786a6355a734c1931cd13e5619483509f2716ec225474386c21d0c28d4e3f8bb611c20bec17d04da38fc7c8c0211d0d1c7e20184010e3d3e3e136817d0076038c0738105004201a41008e3e9f1b0cac3144f8b80ca019c08282011d5936e62058db882ff104c0bf4f89883a394a7c3c6f50e2a3ac27c2c6f118b13e0e0148ed69f03131c1c04db9816236e27bfc1bf09493cae1e68f2a9efb016421483809ef713fc28c4f798c3a17627bbc4a706b93dd60738f738042079205fc0bf0ce93dc61e68ed69e57012476e86108247048c7954f6f88a61dba7b6c6c91bd53dae05980229ed3095412c81e29ecf0f341e78be89ecb14046424f63805e3b5a7b0c4ad0a393d761f687130de600bc74f4f5984aa09642bf858d0972078a7abc033022a02b40704f538412081c14b4f4f82de052a795c2691d0d3bee08a80ad02050ed6229815b07693bc61ff835c9ddf0cb41214e23806a08247114ee3804207720bfc26d02fd3ad611f87669d270e441c38a2c9cd70e5453a41a7847e069c04a4e3f845e3bd2717c0b30299388e13481dc9bff02bc0b78e8695170e1c1ca8a8a9bfb013401a8d309b8f076c6e34d99803236626ebc25504b20792641cc83010537062de85c1033e12426ddc5bf0b8201641c04daf83260522126c02d02ae0af412680828d6f360c35b8d649533124c24c8a9899df33bc6c14da9805a367670683ec834b121c223411780aa069421580ad022e040a6c5c5bf0701350e1eb8e529a7f0f3469ec0491db934b61368b8503be041410080689a1b113c2838dd68f071a5434686910dfa0f543c181e699e7114c2278bb899db095412b831481f3096c12b814a81e703e40798e86936f0e141f646a9870a3a3a00ac0150d5226da667c0af02de00fc13680e693af0d7c4e3cd0d07e1268e3898ee68d530f1450089a30d52275c39789c6998306546a48cf4997704846ce4c9f9cba01f2632c4250b1d291613281de946305a41674a298b8203fc14b4a2387b634f250fc38706c1093e016867b070a093a503cf2b0e2127ce1b08d0d1e6d278e13681de85f3089417c49dd84563b8a150c2a1193d276e1ee8dfc8f57332c65d433f8c8e0cfa16bc7ab05ad1cde012873693ab0a7471f49d3872e38ba1b7c3d906dd0046009801090c700bc431471d84561c72425ce931095273e1c78da893970d4c6c549c5805e350a4d3c0331ddd268601a8ef0933f0f64735499b832e270a4ccc155199d265663283609327093c1f64015878a0052439cd2d03bd19e61c38c5e849f34341b0424d8d32141c77d417182e236ea00ac0151401092e1c883611a1a38d200ac24b002a1bdc355824d138d092e00a86f118e2093c4eb801506a600b412982510de219d402589f30ed2092a240c3911c69092e00a86fb0d3639340b18353005a094c12886f10cea011c0258c71049e26644d0824b133d117622e8514855b113c2404015802a029433c40158cf221cc00a8de9055a1aa44e742ad855a28441ef86a913a62646283849306a639bc75a4015802a288c35489ca802b00b44e78a2902be012c00a487393f219e409289a30cf200cc1568a11005a156c1c8835f1d320ffc3898b511c9a053c0b180e101c602bc4ed476980a60e844ef424b82ca02bc4c8824b1e8e195a33cc2ad142200b41a9825304a2266c02386790d422702126c4050499195e01f8f52849f056412742ad93461aa44398353055a388c022804b008e195c4d0839d049626844c88999132a0dec057842d007e35240b2812119ea1a060b281951e360c9c0dc4657814a21ca156c6a910e6053c0b1865707060e1c1ca87691346092c15680a5134226444cc899f06f60df40578f4714610ab64d1802d06a6094c128801d002e011433a86f10d020d8c1ff80e701c20ab408e801d049626844c88999133e3d1c6de4681805a0d4c1298251008a19d4348807f0446129c340899f04da3912340c01d1346092c0298051009e264c4ee8a1f1e8e)) (q (ReplayFast.packedGroup 6 0xd8437d869b00fe088c11289e70bf60d3418748a59002283481e89b11149282612c8255007e078a4d8c9b1051209fc10583e1132e029a4d8c28904fe082c1c883e104b2095c12a8097007e07740f18f0d0462148c29683a711ba23ec4ae82df1362365c51048a590022834144827f041622944cbc25904aa00ec11981dc914b26ac4528997051209fc105839104aa284c1e8824b1b3a129c11181de914b265c1c889ab139222944e589b914063f441118225206a279a452c39104ae27244e58a031a5a27640a8807d114a2d444fa871307da1c941e78a08932f00a401789969e1b096412d8f0c900300d4400500b82d603e2400c801013226e2400c09f04aa096c805811d01be20040a783ff207d33c61a98cf0a07f0d4c4d58cf1872233c2805ca0d2016027c118903513560e444e489cb1405402e04f83911aba26ac4e4802f201605744f3500b9b6601f43488b510dfa1c4c74c900b13e940f61e08a0c807b00f4053503b851209fc105825904aa12d40f15039812e26aa81bc197029940d612b82550c0205ec18a4f4389263d0a819c231061d40c617582d9119940be1d9846ea05b1c4c6c8403d807a34c2815c229205300941cb85611b3939663898e590e2100c60188d5ca04f1c4476d5025844a3f1a811c25904aa12d40f25021844a342a80fc6170cdd40761cb8d078056341a6aec25904b6357280dc04d19d140663f082df0f91405e1148a0c801f00b41128083049a1a440078c711df135f61128d7ca02b129c1ff83689cd700941cb8e6a9bb73dbc3884c9d8d36020262ec38b202926564ca8c850002376c39f470398ba132464e81e08a6f14dc38141e7804a09b401f804903ce019410081050eb31d6477a4e319cde1c4c718501586d62a2c1c78a86a027108c20d4f4f8346122a754c7130e2a2d44379868d16823b4c0628ea89cd708a47354f1f80923c7a765c0af1e9d387e229804907ae387a694c3871a51361e1678312927711546c3893a99d300dc6984c5f9d1e386462f48a587163b2a242cce90909228e1e883cf160920fe451883f09c622925d6c1511759336e2be8cdaa0231704223500f8c1e157424b897896af2d5c0ab816316bd14de3a68536a01b05340a38169059116263ec87fb0c6a1ff22c0c5810b11397672e807e861b05d4136830c881b103405880e09eeb09b47ba48499096256c4aa84e310913ce634f86a118e61bcc34687111e720d827bac03f1ee921ce64e8872827705d43008da8826f04dc09d800f07660882805c4d3133d3f5e0bb8fd69cc706541608e629eeb0d841af84a707fe3dd2804c39d1e4d391e1e68e4283f3391c0fc8296a00f00840a35005818a0d7a75cc1590eb92a6602983a100f217342264a978a121c7a356c2a7008e1dac04581e90d592a5654c8a95092e2a5a305c60b028d006e010801b1d7206cc0734c83805a058c64189bf8bc626fa801c3cd1c093fbe7f784469f8f141c7e346ad81d60c8c3565001928a192c4854fff815e3ff60b280de9ff704946ff4ff984da3bd40108c7e938f271c1b0445b88b61b6a76cc55d1db13d560298f549fef0cac2a5480184b620027fac16f192d3f1e0168fc69fe70b3c1874ff184aa09640ee4a9f829602dc2c74055807e3da400f8055153d3ef612a8fbc9fdf10741b94df984d237e27f6c16302ae2eda4cac4ff095a154c4ca4d7d9a1a058c6be4fdd82ca3f7265dc165015e32ea7f5c49707d13fa60cb8ce09fcf177c6354f618bb631ae6358f609fcb0f7436d45558bbe15526e9c2370ea516b62d68dd29b4f32042374d7388aa35cc6d3437f80a60dfa6afcd5f1b053f8e22784689fb709b47ed4fe18042006c0734fdf82ba058c5c94fdd815e33d27edcf911de93dee05789288aab15547bd4fd982ba020a7ebcef702ee330601f8d4d015e33027eac3ff096d3f4e2dd85bd0ce13f461e98d9c9f9f08a41fa4c6b805a31aa785c6730cde172c30c8dbd06f63c2c1be4fcd9b7a1cf27e5c02d1f930f4c76b4a59887e19ca52aca5902c629527e3c3df1f8b08ec3a9c75300fd394672883ec9f871bbc3af866e9f4f04843ac49dd82c627727cfc18319c104f615e8157027a35f27ccc237030602226ffc26d1bfd3cae0a8807c9cd7155c1e88d9c9cd307bc68b44079f3e101c5fa8229080e2fd47cf85b7013239aa642c4ff0aa6321250fc02d095a287a731c16b0291384e202844f1cc538361a68169037136a6209847085fb0c9c17e86ee9a5b05ac6d749298242104c7d348a782be21e62ef8c5290770e240f340bf817e0192409c1bf0045200612a80e48e6b13bc40045b583f6133a203c391080d11d627f855700fe1a643488b510e9a1dbc389853708ea0fba24dc5b50e6a126a0bfc12502fd101e7cf80991a52101a208ce0d1d1d101e20383d1079a0f3c6048fc317d5101e53d8e1317d601646d48551005a156c2b28c0918163e646018813044620ec1b086f50e2a3cdc5fe88a7069a3a942fe88790822101c3378673194e10e449448a7844a2f4241dc2231b52159460584a709d608945e8883b0d161a3437987151da23cdc1ff8ea517f920ee1a6835300d2041441d83ff1da233c437886f5029e31c438a81b91e6e060c0c98bfd174a104c22a893b16e120ee7528d2d17fa272c5b8481394f6384c5f58da90ab630242b28c0b1f32300c2a88a0d141e) (ReplayFast.packedGroup 6 0x53c0ab841d01c62f54223827104ce334a17cc09914fe01241c683e107aa101c721825d813229fc01280c916ea124c60089b10e5e36a409d825d1752176c17c8bd4819303245f183a3211124ee70c8e98919f061c49d43a3874632d46038de917de424456e8099165e02945fc8e550d220e2c4674cb5a1222b741d180c917c602945fc8e5516a21c4c8438ee687470e8c60080c9077e2f8a1d1c3a301920edc5f143a3874629fc0648be317f232d480e8bef071a35546038493211a3c8e0af8d069aab29fc80e8bef00922fe41c683a3196a3c8c84a8b2f012e3d3c56e841d02be35545a0509597f229fc80e8bef071a424456e815f16823b3c348501d87462fe465a8f23203a3fa4603501d97f20e8c65a80c917c60f0c5fc849314fe2b740af901ca127057c84b4cb5879a0f4c1e78bef165e32d46034f2397520e8c53f8f23180e425465a909317dd3c8e5d48bf921322cbc6378f2317dd42665fc8ba902aa29fc04b8add212f124c1e7901c9e4729fc02383d31e46060c0c38ce1180d42560648be30786029a849c04906aa02ac2298027012e2b743e4869118e219d436d821913310e8e1d18a7ea1230324847c3c317c53cf679e8d90874703245f183a3211b0f0c56e43a381922f8c1d18bf907322fbc39b815f21110e8e06483a317c5422e1e08c0aa1130efc60050878782085e2b08c0a8193032456e82171f930f1c60040c980f63f2406480a7042e42161dc8c0081930274064477b812e2b72064c2171802031e1e28406818b031c06280c8818f1dec06387bc9f933f2404c8b2e9f93085c60080a517f200bc7e49083878a302a83fced71815411e03e8f87a0be311264aca1f1815085e83f8217180e101453f8c9517f20f3c2498f871da5325664a80a315b9085e82382172103028c5fc4217842e231e1c988c714fd085e239907f042e29fa83fc09f208f325456e4af3813e2b7210bcd830df61a3c3788c7118e600bc1a98a1b142e025c5978e89008e36d41e98e9b0116041c153832303d219f4362818d08a6055457982171abd325603d89cb208e29fc64a80a517f2231e1c288c6a08f41cc56e450f889e0f742874c95980e2b742028f43014a2fe2467cecf118f37a45f74895847e0252449cd5102b23b1a410c229181518ae04b8b2e868b16ac20d858b19290d0612a82ab052d0bc619a862a84ef0d1413b834085c30b8416d82f305e21f52170c2e10f720bdc46742e185c60b843e3481b85e60b8c46348199032224c40d847d1141206644a881908ee208244ac47908f62252822c2d505de0b9c4674b17926a411c58b9045126141f602c8fb2a0f700dc1cd805300f1174611285d0a08f183482350438c76410a81dc04320753cae0158f2a932b0e1c4ca4a8b87222a2a19fc31b067d367e1aa8d9e894b12bc2524de1815e3782811c0432045098e2ce8262a0f3068451c4da982ee36a277dc04f1df529064008a408caf05d432b448387b6120a76ec3951db91aee7b486ba9c2f0e5c70b4df38a0e37cc78f50778d1a1bd46a783609aab35543485075a0022522839c395139541c60528bcaa0df0f745e7506d872e3cda835c3990242105c7934737871a1cda834c0410242105c25b5067808e08ec74d4e439dba390a832c12120c700e425b4d6387a6011c6b18eb081d3012c30b854b0a8e08dc25d80e8a0c3061c598505f8d221a5437e86f5133e134c1b0505d87222f2a82dc02d070a104282cc6190cdd415e26f8f4a894b06fc26184a49c3b0fb470e8db49e830e5c7a0505596a21c4c1cb80ca9c530f341c68e28a0a7335c1204d3d9a7a1bc2828c6a10e0219e2643c541190d3f161148fc49a7b1bf433c496f871234f24b5cc99179d25a61c28ed0923725a44b5891b0c9625ba4b5c6310c7e24624b4c969122e18d44b5504f8456302a826cceb1d29304e7838c132097154c25f84ff07ae14e2824cb9b17ba061c59044d189a207ec2c68296a08f412458b9045208d412631b863f0c6224ca822c6510c764112823c6370c5e24ba822c647131d410e3178639124141061588f94915722044558635115931be0c38d6518de37d281fc6ad1b69384e0b08e12817f009c05f503d8a9e152430b8572a06f101c0535035805a0d4c22986db0d2235427fec6bf0e1d2b860128b511aa1068e0d1848c9017048479347c982b22d02251c1f709461332131c29d018e098a16ec80b100e18e43fb42d785ba0b5c3e487b905aa1eea3e4c2e705b61f2249acae1126a247c31f897c926b18f432a893495c31944327863712452afe01f826d03c92abe5708aaf02aa2afa736c43f1cd93db67b6869e9e4b08a47e34dc3806a370c03c4e57806a07841558f531a463daa716c945106211ec4af4d5182b201f258ec3fb01f602e2366c0471e491afe35f86cd163934b67168f4a826b0cac19385d8826314040028007026a395a097c3d302661a7c28082291a4e02040028001000e022c09781311aa2395a5e0cb51045202040a78bc082672d4469380070265334602c837c936305dc09089b082731ae409c4a218066095412d811d1ff9265e144827f0416265a400c801207a27b24f3c25504b633424d8c41301c5229612b825b206d200612b8a0d1002229412a899d072600a44f389971356159450c89b1132e26ac50489c913960f1450149e7851209fc10549b1894e)))) (q (q (ReplayFast.packedGroup 6 0x24ee53f89688d170e2476743bd804a2c7c4f489e51aa2056434886950eba31cc3468bcf077a2f241c483d91076272c81f450f8d2231cc58f83b907762f345e8868b07122f241de8bcf0d9a143c0c18d4d16c91a2e34a868d0d2231cc01289e913ca272c6da8e8916ca1ab464c906e877b0ee45e684291cce2e646f48a6f076e0eec1de8bc717a22b340168dcb1aa114466398e7901150866025838b1e42156c49d410d94de043410c8459878e2b3210cc10d179608645e583891d1e043401484590d162d44379807f06c2144450ec3c517a1116602483890052019c5e583cd1d1e11641b086f10dfa137c6b7445980920e24014806709d63a3a10cc3890052012438987151d522d44379868d16ca01fc1b0806702ee04842098223094e08046c9410d97960e245e6810d159a34fc1c489cb16ca0f345e78c9917321f240ac8a1c821b2f2c1e68029179a0e24024835516ea2f3c08682190d161bfc38980671ade137c30842198d721bcc1af8d8307fe11642318b6502e63264090803901c22e640548d7104321c12086c3cd00520e240248e471c521c4c38887150de61bf4346835f1ca6019c20080ed054e043420f4b75879a0e240248edd1e6d2cbe26f8c7c94ff0f4c37886f518e61bf438a8a1b9bea3a5423c83ea942f156c62f46dd8dba388436d8d1b0de21454230835c918f164c2e241ed83da008a429c4171d791dee1a98d0c8e8f101473a46bf877e2fc232bc5f908e118ae30d8333091911ae47482d31241103626f885484cf099c206885309aa215a206c4ef09c62602133c4f509b6139c42842178d7e1d1a064c0c92102085c5f183c30191085e064862b0192085c04f8a7e842f0f4c01480c91dae339a064c217180e032450d8a1715ba099c5f1802d0cae2fe42068c0108d6231c3bd8bee918f2b742068c0108d6085c603865717f2099c5f188c701922dd41e68c9917522084597809914fe2d0450ecdb30d221a5437e868d1c09286637e8f8890430f340168f871aa11dee6f48a7f16821dec7618b2e8ef7195c5fc8add081a30042358217180e37a453f8b4116a21c4c1338be3118e38d43928c0c881b195c5fc826717c62b741e28407165e0f4c20646939bea1c6c7234657a10a085c603826717c62b740648b7508d6195c5f78de9073a29fc0908f2707fe0e547a646578cae2cbc56e846b04ce2f8c01680c916ea01f434886950dfa1a3437a838706c20d7c1ff8693013629fa349c4a700920d9c0328f8b09b2041465b8fee8caf099c5f18add0cae1a5437a8691192a1bf402583870cf230342b486e28caf2b7423582671c9a2f8a289c19b03423d4a235c217180e03245ba815919322ea2133c3bf18022b741db82668747009460d899e84cf0d6c10b8c0701922dd45fc83c1181615841d1838b04cd0e8e10b8c0701922dd464c8ba9074629fc04c8b2f07a6032c0998712874741543e44267a0d62fba10bc2671802195c5fc84930d262cbc1d182171752061c2358a7f1ac6423a235c09f0745085e0648b751a9a060c1d18693165e099c600865717f2124c10b8bef07862f8c6b1876914fd0e8e1338c01042e2fbc0648b751432287456e846b02b20e8a235c46b0e262d44410446b8ef6195c5fc82671802124c1e7844f01922dd47738513175202bc4108697190211ac1ff8f5b14fe3ac46958be2904339340408be307822082289c693165e195c5fc82671802124c227875d0d221c9c726808108da2f8c289908a8ef71a4c59780c916ea05d40b28bd517521d743488e4d01022f8c1e0904e8d271dec349809914fd1a4e0128cb518161a4c1338c010cae09745fc4cb5996a0f045f14cb58cae2fe41338c0109260f3c0648b751d621c4c5a887c90e5e2ea232bc0c916ea0edc5f180a514fe00a40518add02420eec60582671802372c6a883f5175208ac65a43a39752058c0578bd51e8e195a133c267042e2fbc0648b75074629fc08e84131eaa0e846d48cd908991036016907e87470f841d18add01922dd40128d6d165e1cbc5d48e430e262d4403e815717aa03245ba83bf02761032721c397079e0fb42b090829adb0e8c6aac06107c235d21d1c0a3012e027c5fc8b2f14fe0f3c02383a3011631cc388839707da1584673c3c918150e8e06483a316e91dbe3b7902695e7367c3894217842e2b74579844f1f912bce10b8add0146339c38986ff0d3e2fe46aa8a7f042e2bca6aac21715ba0f541c68e5307d611e404b86cd165d339e0648b75042e2b7401c83d506aa1ae43798ce717c605cc051809717f22cbc0258705013e29fc0148ed302420ffc25b80e1175202a40c3813f0433086433b4ce7842e4232206c40717c50be66b68ed0842f085c5fc80c916ea0edc5f182f91802048420686911c9a393c0b18ba9196b37fc5ea440d842e2fe4639840d013a2cba206c0c916ea37d41d1c183030e35345d442f9842e099e1dc8bf8842f0dac23980c916ea04841338be3070a085c53f803305f230044d8841302ee3d5c20684351bdd0be601680c916ea3cdc3898b510de6393c1af8fd51751085e03d821719cd099e0648b75042e2cbc0908041082e12dc5d481871bea31cc38883bf07823004605825d8ac23b9a10bc09914fe0e341ea82f917c6099c1f683eb04ba085a133c0c916ea04840208417096e2ea41c687130e222d4437e8b411ca6) (q (ReplayFast.packedGroup 6 0x15b61db850b00c20e7a1d4c50b00c20edc01d839f851209fc1058f588143158c064409b8136088c2b680a1044a0a2413f825704aa04341cf820b03be147c18781b519d90e7e2b6850b100227ec2b483cb0142026c111902313da00b42a88035073e3fc46eb89f510c208042538387075115b6050901701350286050809b04460a2413f89ab0a46027c10540a190b226ac05089968a4716342bf825904aa07740ef80430971145e014839513821a7c35086f30d1a148c1b044f1873233421f9c35507ae37ca124c75507e9026e28b809d0136217450989b9049226741f984f11e0a26aa291c4d91d1113c6253885487e726e4124899d008e026c50983f3141a13fc1ef855110be0234708869e8493026c42f809b07e626e442e8289050e092428b85511426283427f83cb073e27d44308c13209621042788e110e910fce04d8289050e092428b857f04fe15b41e58cd310be0fcc2914861942612fc4fa485f942608ec4dc485d8a2e026c1e5827f0512082c1cf83b7129a2542291c85f10c2217445d852309aa22da430c4d709c2218429188c290bf22e442f88c50a4613b4460495185120a1c1248a13137227b44fa83871e7d25361f9851692730e4c77f4517813627ec400850b0add026e04d856910b1026e50689390a2e026c2a8893d84fe0a24105899d13f60e5c04b89b907a60fb442a8713094e31ea49cc0a30135145e04f809a882331b474d409b8a2e026c2a8841113f626e44d5899d07a621261cb88488823145c42c8a4101361544098c9fb137226ac1e98fb913da24e44fa838b1b221044389871100561b2463989c91bea288409889d8927300dc6ae4517814a09fc144820b0ad2154450689ab133a0fd434c86951a361bd462c89ed0a02145c253884b80863da204dc551051209fc12c8255109615a450689ab0a02026c4ce820b004a324c03f89ed0d32010c68d8b0d03c5212e42c885710b215444fd89ab080e212c4f6885b80863c3242cc50b100227ea42bc407203627b242ac03b1ed1214612b825b08a63b144f0484b93ea383c4ce4849804a3672243c69906c6346c1ff8e3f0a3903fe243833701fe189c2c384348f6b0e4c3d2446790921ed42338966909321244bf863712ed2126317864312f1201e53b8a4702be296a3d8c229159d0d8e0168cf706c51e663d887f90f321fda3d8c7b1101a192440347b18c9e1ec2423c32b0c4d21165608ae702aa2ac23d0cadd0bbe2b62399c0350f411196232873290072a2c54247ff872a2a3a3e9c15515791196232846708c62522232c93d08ca24e23dac97b08c625b23d2c3d31c391e8e2038bde8f43081c3ce479f87ba35ca2e7c5cf02b2055455d45cf960605445c9449b82922c72192c5cf08f60c9424d440d8f3e1034401479f8f461e7c26a87a08f47138c27787fe85c71f4c40682e30f69139e3cf87a509ce1e8a3f4c80709d6200a27cc6450c66203a279c4f309f213c46d044f9900613e43cf44f7899a1372279c4f30fd1136e27b84da901329ac526815715052016086816302b62af23fdcb43179d1fd65ea8bcf092e2f2a09ec22502791fce31c88108fdb1fe43fd862f0ff91f9602e8f808f63191440447998c861e623cec1bd03c11e5e3cb879d16ae057c5d6479d8f2e2aba3cdc3df09fe3f123ccc80d0c9e1fea399c7e50fde11843f344e589ca212442584e109f2215a272c84910962624272885a89ef1ccc27b895709ce25523cbc7970f322aac0ad8ab48f33054c666479782ba2d5a279c79d09de1fb226ece3d09ba135c27884ed10b1137626e84e109ca215226ec85109f2260a26dc4db09ba2604279898289bb138426e898489b725444a684db129d13de27484ed131111f63da84d50f61103640284d90f49099e1338c61130a10344c1447988f211f426f84f7129911f623c884509ba214223cc4d309d613a4423447788ee11e43f9847d0ff911e623d84790fe911de3cc879708ee1e6a4b4cbe10aae2f62410c4ff172917a656b822b1805036606c8f3a83e307c40f6450f82be1cda22cc38b0cf6386474a43bd99fe122212ec159104104ce22784930e8d043608689e5021a41c4086825d179204cc5e38459179a0ef458f8de9179e124c75b8133178e11645e6825d179204347278e5517321da45b2425d821a25a4086907107b204cc5e3802d070a0974348869516a21bf437a8713133e0d8426989b684bb04cc5e38459179a0e144e58b65005a04347278b9912d63d6c53f8de282670434838810d13ca0ef458f83d308b22f34086825d0e262d4472a8b650782105c5e88f5b02662e6212ec10d08b22f340528bcb07822f44287825d179d143e1e08bd1021a02945e58de91b222f221dec099021b11645e68a6f13d22b341de8bcb014e143c5a08b510e2604345e385e9093e41b45e745e993d22b341de8bcb14de143c39b8bc8821b27a456683bd179629bc2878b4116a21c4c0538459179a04341c98bc91e6e2f3c3928e3517a5143e4f483bd014e2b3422c8bcd02b2057c5cc872f16c90ef61de83b7178d0ef653789e9159a11645e6809d077a2e6428783f5077617a24f4ca6f07862f1c0518bcb0052025c58f83d31dae0f245e849e5813e2b3222cc45913d20efc4f249e9877201ec1df8bc7078a40da4f2c0a5178e2f2c4f283e107a6031c58f49e59f7228724b4c099163d) (ReplayFast.packedGroup 6 0x5062cf81409283095472b493f872e3ce2489c3851b2d23fe7e98f0a918f016477440e987b203a2461c38720bd229e01588a680ab015c02a4783871e1e0a2dfc3cd188913462df84d0801f055c00748bda0163f5a126c22504990d962d5836491630c9c15482fb06a122861948ff691370ca4120488f81d60442422c7b117bd138e2718844818703ac061484d8b4e106a419cbe104762c823f8c801144d1f561418c8c8fa70264590479199121d6e0da83148d3b0f344b789b6826f0af409b4295804a1a72148c5bf05220a542de8d368747373c1d184d91b651d661c283d9005a411a387c4051d05054e0a9802f11851ac60e381d70045199e5618ab302aa2bda308d01905a60bac3ea460982d2065c0a445d5807e09b411881750eb11716014839313e516ce6fb8ca48b33096c05b8eea8b2b06447174593879e3faa2c8cb8d092a2e2a2bacb93092e2e3a277c5650191138e4a78b5916f912864c48cb10a8d0c6e2df831a86870e5c0338610863b39844e24303884a3baa180c3010606228431b889c863716ec27243038c7a193c4584301915222b431c889a85eb10f41fe42e9851a133466b42cb85461ac41a142a580a607f426642a186a61c3a14ec3d7188109864a787d315a9083e2ea860883b3388c0108122809f013c7b540c3853a030c2cc82f504c10506333826281b7258c16588e101b61d6c34389131296194c15281d9041e223c0a08c631065083e4a5891312c6194c064894b1226258c16588e101b61d6c3438653054a19b41a1831d06360c020ecc94b1226258c16588e101b61d6c343865304ed036e489894b0ca60a942ca893f01b61e442e2859312a607640e9884c83b30a942e2859312a616444b285750b5e09542d984f509c6257c4ac85bf190e128445e82a103b203b4447894107ee083c181858e81b7244c152894b0ca6165449f80db05d221344dc888f09de254c15285c509ea1644271895f12ca256417f8c8711fe083c45e42e992260a9432981d3118e254a165c9631226252c16586531d9a1d6c34382768597194c15282d105d20bac16987f112ca23fc16588331d9a1d6c3438c62937313bc0ec895282830bbc0a089648607175447f414185aa0bb447f87f102820cbc181430191fe0c0445e47239d42020223bc1b5036211da210cdbd070109f62dc827d0e4610824d5cb5f02a22b124cecdc501290216042852904690c16154830506a1265e2df81fb052d26262a381fb0a95261e486895d05b223ea459c4a300451e9e16f87a69107220c4594985888a33f422549838b823e4a4c0c5fb04da08c4779497f846214ca4bec19f037125b61368fe1127925ae1e98e5c92a325d44bb8647123925362078fc082a325340a88951173d259e1d084c31e01255e29f866c92a3255c4a7894d02a200ac5d2896716260f4c76b895092cf101c4a84957878a253a4a8c3bf1735031605d83ff018a148c226494d82a225340528a648a6f12fc29b8f1e929b25340a88b9f02a2253c1df895100f60eec5d28229130d25461ca8b9a86f317042df8378929b25344a7c15102be2e824a6c3bf078a05441f0806100f6029c1f08407173522be4be897f0c8e248a442c2b5056e112a441c8af110a18bc44148af8c7618d445748b39166221c32388b0927b08c455f49039b1e1bc2462c5a904e9230e0558453080a360c37886f718e21aac6408e648ea7113c7f246dd86a61b7238bc493089e3882352c5011fc9019e014804920ae019a29cc493089e1c5a208c4ff07a608a411d8753000a00042088dea8a2f2704352874d0d420094023850704760f7c1ca851720ee14e2460c4930a7922ee0578bc091730e2c50b48b787261bf480148619bea1c6c6c8485f99f6219209cc1390d3d2176140828d04162c6a42dc85b101e19043fc485b8c76194c3fe485980523504744485780ba131c1be43e996160fa242ac2251b3921462808227167d212e4e08ceb1e3d21066878d268eab1264759463389be19ea2bfc567146915b62b08f4918b10c9623086330649098e1598cd28223098c65981108a4716946d2410182023a72181c303167113ee1fc80d3028602e225cc3971c690ea61e983d1154d0a2e27d8d9c8263141c1eb870e80e313fc1ef870e80d7113c249872c80bf367c37f403d90a2113c51f4031807a26e481c83a913f620042858031133a01ac4fa828904fe082c4e782230a4500f61d489fb00d627d41e68801007a00ec02189ab1f7227b201ec031075227ec400850b073e01ac144828b0062021c02f83a9007901ae01883a913f62004285828904fe15841058523044624f41d489fb1002142c13f82890062082c29182230ac226741cb89ab004a240c7e889ed10b626e2018c3a913f62004098806b00623c044d58383073608a42db89ec80d70ea44fd880113ea15841c5807113da33a403584a700da212a035c9f50ada00d412c8255097201ac11181dc8adb0ea44fd8501100101ae1d489fb1002158403544b9875227ec40089f50ac20e2c03889ed00da33a2038c0350a16026c2c6857f06b612b425c8f59129e01c469841318b1a0a2426683a913f620042858857006226ac114856102610ea61d480a513390ea61d483bb14190ea62b6803f13920ea44d583b713da00a43aa8a03201627640a88dcc8eab15b401f89c9075226ac1db907313d9))) (q (q (ReplayFast.packedGroup 6 0x2c9c4e58163021a2c2408e8b2e90c32e6c6ff810c8d5318044bf46938c3a1d42255c5e509561452102c23104f10286204861d091101a64e980650d260814567838500d21aa456b871701423c3a354c06500d21a4c56782050ac20e14032804b079a1aa43888c731bea36240c18f5d163d01a60328ad9078a01a222ecd8915790816349806507c20814285845c840b1a4c03483e100ca0f141024693877e01a20c2c4931fc501a6034818500ca35520c2c18500d201941e6835515aa15846c8886108b217d420f8712830b01a402589d300ca268c1c58ad915aa291c5678035025206142b280c915622b5c53f84930d26360c5098abd155a134c59c418580ca26b44d483cd07da1c4c38886f318e6360c6fa8aad03062cbc08681851a9a2af24d1c06507822b62102c20515d5266630e8e0880d301941f089a30a1601a422ec9c9153501a64cc89a300ca2b541c689d300ca0f341aa85611b2234b438987150d1a2bcc26c8efd00d2009c0828aad14321172579cd010a16140470581eb0a2a2af456b899b0f412abe0a781b89433105c7af49a380ca2b644cc806507822a6c56a880100ca268c55689d3071a01941e689af159e1a744b785510aca3cdc0648ad70afe045c30b823d1ba234cc2e5867093470e3403283cd159e1a746c189a314321bc24d1c027071a274c0328565155e032479b89a315ad26664cc8af2965f09b40ba8e8701c600841ff8f7712792a962298fa0883f0c8c07785011aae382c0f5841e93a7019456d8aa50132274c579c065148d2a9603282191535298e00c8eaa8dff39cc37f4a4f83ca1d5c1a04a1b80ca1d8a4d1c19f1c35266603280991535253e2ad8ada8e2f270c6b38183083a41346fa46c5879a1a7c37f87131435019e0338ed08d67129c4a780678de2019c37d46ab84f219f653f84a7129d09e62b382788caf104c32b467b892634222dccb9b16ce29c40b88bda8a73117c6cf4375878a2f7a09cc1391be90d0e79b844f15e508e608c86b2842b0dd42a44205880e2a920f5ce6f134506360ac8bda82f3404c22641078bce40bc5ca40e98132293a066c6911ca902fe24b8bdc80cb0f1c03240bd965e2d32032c0bd00ca1aaa05ec0bd00ca05e205ecb5700cb027c1e1810700ca0f0c07483c917be2dc46c1834314f501961e183cd031a0334096809700ca2d647b18b2080cb364438a868d0e26158407483cd06aa012c71c84590b7207ac7b18a7113d6009c4cc8065017e083405e867683d7158452d869d16cd06361e1810787c2317205fc02700960e2c1e6835507da17d433d8efd0f4a1c4438a823903d608140838c730d1a19f404586c5031a14e438b8215017d1d0622784930e823b9a3d1c7a3165526660138e16819b03341e4899907862e6a4ccc3c308a60f341aa8f3d17bd1bde2b08fb689bf137c1f644bd897a3cda0bcc3cd1ec605e2066c0cd079a3d8c06683cd1f0603a404f8a5a819b0334355c3c917f905e60748b6c819b03a406683c916be2dc2066c3c9174a114c531802f1b061014055815502a61bc437b8bd118e21aac6408179045e26640668ed508dd298e074809f14c52d7e1a18d8280cf1bf4347806696b303a458446a38a02276a074c3c707161a8c07483c3012e2c82351c0e90d462d5e1e18bda9687325c5d246a3879203a41e183cd06aa2f7c6c888610e26060c2808e0b02da2e6a22ec6a3021903a604f83c901d229dc34e856117f903a61e483e1080e03a422e869d0ac22caa22ec3e106b62cda1aecfab1d0903a61e483cd009622e41ae869d12de15442b085651e6e302460180e901910d761e6835514f615846c884ad0e263404379835d0a0211746ab4b3f9986038a59ccef1096d2cde529840714e1281e5038f3693c708c44f14b2f880e30a258fcabd1a9a2ab2586c04f052d2b9e00c8e008013002477c429d80960a7256ec5630932327a566c7111dcd2b165a8902c958300cc7fc4ab5816a3baa541c6ff0de6253a14ec23b0a0e0a7238fc4a30a9d1a8e2b0838b150514266ed8f30897b1d743884185879a056c02582bd0d460614349838508a60d5435484590cf61c4c25e86b90e0a3be428480030e3e3942558c56701d11a4e0c386928d471a8c6a34aaf8e221c5437e868d165e3d2a390c4931e450d0e37886fb0dea1bf434787150685114630b84a0883f063422886c50e42107a555c16317692a9e2f58d84950b06fc0f24a8387da1c4c680885094df2d4438984b894d707840ef81bf0b5e163a526c0af0082008a178c54505e1094e0b28f1a84a309441298674947f07cc6584a1d830e0f740ac8db6941b16bc66245ab8b562cda3aac3910ea9267e5ee8335880e2ca20fbc1f703fa008a0fcc33503f119ee1e68a0d0cf516862d084151dc9255e73f8cb109c922664ab86728c670e2c319899e907b226444b84d91079285e073844101bd1a4e249869294270f347238a0d9c320dc23dac0290f69280e79b877b0e2127ee0f7854893eb01dc105459b869a19ca19ec33d0b3527b62dd901093d30b6c5e749e5844a04324eccbe5097e2fda4e7c407165927262038ace9373155c56d4597805a36aa14fc597053d26de37e8d6e92cb16ec2de866a92c7101c4b48bde92b308ec5924757850a3b2214fc29f0eae3b324a9c0291d7504c61aa813090a70e94429481b85de206a4a7c02d06c1) (ReplayFast.packedGroup 6 0x194389871116a231cc6fa8183041a04bc19088bb06d904be7fa812f14c908363898b51001201a4032820d0056201c03e421984322d443898d9101790866033800900d2019405e8219064208a47038367077e0db43978a5486db29940ac880886cf019c004806914ba058c1df8a60843302f4034821906ce381c106800904da26c40348a7702b214045328a07193229e21b3c22900d1086610c80bc841b002452d40bd80ce00241e08a7a80cf01a405e8049071a0f3403386910d2a2d4437e868d0e2635bc26f836680cf02f403483f5041a019c03283c51089083603483cd1f720834043800914350836106806684570fec21a40bd8bea01a405e8009079a3ee453d4171807e3dea05ec3c500cf02f40b8806717b60e3403483cd0d3a25bc115883b10b21a2426989b6845701a431984eb1505019e0b884bf00ce01a41f58171097e019c359417182e202f40048a7100d20e143ac81631396002452d86c50219019e36d8069083e1a741c28066817b08ac5ed8069017a084403487370bea08ae11580bd00d20db40868b270a7305740ab8b6d0e5e2e821b6c21100d108ae11580691c9a0f341c286910dfa36cc7a683ff0b7e00241f0812106d60e9c1b6844482e3002453b40bd80d202f45ed817102be2d9c1f5c12102fd05c603486ab017b02f4285800900d20f841c28407166e2c9c4e5841f0d8a2c2205ec539017a1acc5ed814f001201a403283cd02b21c0c1c6802507d605c461688450cf50fae1c68069079a08c44c081e70d1a1c541f584990dc22eca381ca570e5e299a359cbdb00d2057c5b340bd8a72053c004806907c20e1401686b30d8a02f41188f750df61a3c0f38a768d8b01a40168385029e00241e681590d8a088c7ba86fb0d1e079c53286e1824237fa359c53907c21b8405e82310e061a742a886b30a6617ec27746b3870a1acc03447038012019440346e180d200241c289cb14b61a7436d806788c6019a36dc3cd12de391a362ce9108c6342a29cc53900d21aae39b85f5801229c229cc069070a3d341ff8fa3045700241158a77097f1cdc034441f870a01a472686910d2a1a3445b8db2845701a41c289cb1c9a1a4434a868d1b66002445b8a5a831b02d46e3417f82c605644304009883e06340a7811d079a01a40308009017605fc086816302ae11647dc85b8831b01a4004817f021a08ac29c417f883e04740048069079a12fc50c811d1bfe3ee45cd817f031912fe20f811d143212fa29ccac5010112fe00483cd00d23ee42b0838b00ca1ec4391449184da05d47434459874a105c62a845f1a32074c573441f801201a420f802b00d20f341c585611e5d107e0048d910e2231cc389856100160f341aa83bf16da02645848c771bea107c22c42bf85861762127c6e1057d0866190806880170024034800b16ce00ac0348065079a0e2c2b087b11b39002e0048f7100d1002600483bf04990026005800907c208643d1424d87160934248814f07c2002c00485350ade00d403483cd06d612fc2ad88b900023674111870312aa01dc03a8fdb0ba10936005800900d2093c10c80991622057c5a6400b8716002c086800900d20f342ad88b900022152005c5f502fe0f04005421182c60432005c38b0bea01a4248800b17b605640b182111735002e034802d029e17d400483cd0ab622e41258e510016129c1ff853912da3d6c086824d174117d61e283c1092200242fa80690432057c04c8b268beb124400482190bea026458745f596ce14e61e6838b1c6a1c4c2ad88b9000214e472844918012093e034838b117238d40008c3c801300241e08069092219dc0af8159049d12462488009078217d433bc3bf17f917d61c580690cee2dc433e85d100d202043488b510d8a17d233ec125143119de03483cd1a0e395424986910beb3b3c601449180120f0404c8b2a88bf105c09280e286e305d449e826d023a3e4212ec85b0fb105c60af815916fe32645d840c1964e272c584400981822f7c1e280088183002412e83c500d21d6460480c117a205740ab81708183283c0348759029e012c1c28801006a05fc5b881511cc63bdc7a980c10aca032438b8ea518060ffc49d40c180d200b41c283cd06aa3a3c72889130e2603047124171974a05c45b8425d801208361f083c50f4500261068bdf041a0024400806907162f845ed825d16ce0dc42b280c9156226045ee810d0d8a058c1128d8086e30e2c12e8b67010e01a41e68e8f08b21c4420e8c731bea0dc40868163044a1c8a1b8c1831df604744f88dff0baa41247a982798c42124212ec069079a057c72a8d070d22124c7678bdc841b002410680690eb20e145fe825d1396093e0b18ba504222dc2106c0690eb20e141068bff04ba272c0b18ba716e608467fd810c841b0844034802d070a08342b288c301923a9c5588223044a2fec355810c841b01a43ac814f005a0e1402583cd06aa3a3c2fa905b049e3944389820d044a129c1ff8677021a25b40608b6c842309e40648565042109e6034875902c60434118838513962ac44c082790cfa2dba108c0690eb20e1401683cd06aa3a3c2fa905b1ca21c4422f82110db500261f087a30fa60e2c03483cd013225fc2b28b270192272c5848981021a058c6d98f4d1c9a134c1ff86911eb631c437e8b1300120dc24bfc09900d23a3c2df87130de6)) (q (ReplayFast.packedGroup 6 0x3ab400e80ad016227ec15884a5014e35e422384d50a8e39f42c18f2689ab08dc6508e8b094a28242a28f7d1c6e1354347413d977e309409e8afc89ab043427784d511d91c0e144870285cf2624120854a85ab0b9c16a88cc925706ac06744d589aa241e81888f105a6241a26ac92d09aa24aa504c6730c263612381c27f0416282208acd171d5e39b2067ce8b094a1c0c12a8273022a0ccc52e80b1019e163c30f854b065206e2347c68f179529763818a5d00a600fc530cdad1ea9297608a8a5186663ad405341158e063a2c52881151ea9295e2758bca822b09a412a8dbd007e070c7a98115015a03f46b54a518e0609a412a80a714533a2c50c80ad052e37442638548943300fc6a48199143127ee3ab89fb04151c0e01f84a514520a1c3814a299d16048c528875714522f2c01f850b13ce04847ff8e8701c613ac00e80211cda32840f28a1b0a620cfa528c03f1489048e01f8123040e08243fe829704b631fa3fec0530ff9048e01f8f6903c600840de80df024636fa514c03f094a142c4008a290e07294408e8e87004202c40f180770e0529561a48f951fed1c0e08e870301c5056e5ea815b067d1c0e1998281051e3a2c38184190b1e337c30f8f950a952946140828d007e082c522cfa703c50cce19b83330a9528c601081bd1ea128a628588011d1600fc0908fff1d0e038c650801d004202b405881e31ea6286c3ffc1b91cda1ffa50dce8b137a0d3c69989fb98d227ea3ffc50b10023a2c25280a70362024c0cf854b0b4e19cc3e287fb021a056c24b84ef12a1056e3ff815b16051ffe0b181571785169e2d38caa8f8b19cc3cc8bd5067f18443e287bb0f8e0cfc3dc47fd815a10b408a80f302051e9e60f87a71842178c24a889e8ff32bf46268b8d1b6230923f4c7e915ee058455947e982c605745c444eb9fda13ac57b47d98302053c5e581b5035605341798fc30f9b04bc3dbc7a9183e308424a8c248f5336cc3ff8db10b2104be57b812f15f11e9e1128ae485c30b843db87a70f511cd60d58d6a8c6f24d464d89750c7624720adc15b159513d63fc86370ff9139e27387e909ea1cd23d7c7cd0f5e0b543ec425d979e2f5424b825c942700fc7b98a12943300fc6a482971b7a10b408f8102942700fc7438e4501ce10ec50b837a940f3f7c55d8161160523e619d80f51036235c16d88f893fb274c435856512a121ae4358db3186230ac5c08721879e1c824fcc39707222a22435cb0715da2c0c528802913e51eb63f787ad05de1f5a179c86b05e623a4173892093a7274c24b8493185636cc58149d393a62bfc6d98c2685e70bcc17788d290d721ac44f82eb10fd274e24c8b97160e36c461849c98f7a0bcc3f7433b8676411407a49b7945236f41bd4153872a054a4d8c39517b110de21b8380830b061479b49ad8ebe087c16449a9872229c213cc1a104f1268e24b849917f525fe16b810c92df0cdc71b496d82ea396a4aac0591b2924fe014893e927b34143e4493b884a10b4381447f883a11fa489c1751f69230e0af8b689177061c2498d6291730e841bd48b787423c02430c1571d8e393242dc43b06f521660648bf119062fca18ec405063921562278746901305647638e4e8eb31f9414b474f82c6327a39bc3911a151c5e016839109de3f42381c37910ae159c6998aa711fd13f625d84fc8df70f4c24b875d1d451b6e5c3813318851b16658854c8d67124c2278b0b1dcd1aae5f48f4316d112f60ac84bc8d3b08c410285670bf6128418b830f0c2628c20c2c7130d8606121f4c44f02c20fa2347cbd915a62e7c09ec02d027919ee69180b5004519de1188a448c67385429945f587ee106a01eca3d007a1d3c4f045bf82420dca275c15b1585137e6b48b3e89b300ac7ec44a9877e2f62034c3c500d10dce118849100422afa1b6c1930371094e0c9825283cf32645cf412f892a2bf2034c00917e20f0403440ef8ebe152a034c06900122f641c380ef14ea00a41b683c9025e0e8c0a78163179608c40f3436d89be0f241b640ef80122f641c389f913fa01a402583d906e6027c097802d09b22f2c0b18db71c9a3d346d9869107fe12a463986fd1d2a03bc7ad8b9f1b122a5c81a44d9870e00b4004823102ea04747ba8dff0df62e7c34d8e4e86e7137c04f836c80d30f0403480090b7e2f2c0b184eb00620dac4ff8bd9164a0e1c0168e4d1e9a36cc348869507fe129c37e868d01320e9c53a80490f0620ec4a98f8b17e613640828269022e0dcc6e8841d0afe32dc22445bf89d601a40048bd9164a0e1c01680090462026453a817503cf079c34786fb1ee9143e1d387ac89d701a426fc00916d62f64269c387139512fe118826d1709116e0908b2e883f18443ef8cb70f750e36399809b01fe0cdc1c281191bde077a1c2c07700e626121b6c3bb025d0d9e829854881b306fc01f80551026078c06c80d101aa0d7210cc1e30946099a106c405070e39846c1412f80122b4a034c00900d22c940518a9a80d3027403440bd851a32c466b40698012019e04b8ad2801301a40048f2d017a019c1e08676817b0d541e6806900120e3401280bd097e08a42808d271a12116c34840bd817a01a403383c1025e058c0328bd0825f12fc00440bd801201a4287806707822dc2004c38b001101960908a188013019c1df80bd1b2202f410c800900d2) (ReplayFast.packedGroup 6 0x3d4c531814a85b3072c143c3a100f109767a98a62807b0f04053803d0ace016400d82870a460b6412e8d790a82150c6688f7d0706032420582d485b30aa40d88f950ecd097600d8523014e00f42b381b9033e06740c987970192097431382d90af235fa12ec25d0b110b6629f840c850f029c01e856700b2006c16c81b51af215042a18cd107023df41c1843d0a520a1c064840b93462f645f8812f1396164216cc0a7007a159c00d82d9191e14a40ef42d98372064c3cb82c701c2043201ec0a71b76016400d84a50a6600f412a85230d62072c20582d9030235e40598143016e3744135858f0bb21514133449b92a2160c4bd865112410b6629182d90f321e5c0c98daf116206e2205c5230ce619a40da8a0d03621d7c24d844685b32f5450384e6807b14cc11183c1014e016400d803d05b206040da81ab1af2102c62b8e690286032458b85451efa043423589a3120118462c189510fea191426a45838c961924321891e8817016444a801b03020f04531814d201a1d7c2c385790836032448d82e30816131c27d898f0c8224ba27dc6550c7a24da263c795111e20da205c10d05d6102c20fc6310c92248a171c2e3083e23a432a88d6883f18c432488ea88170bac3b2891d10560c9448b42e391e2209447188f3064a239a16fc785104e223c48442db91be238441188db064a236216cc03d014e006c16c81b1191e1d9c5318f95028e0acc3cb84e685b3029c28581b903261e5c16387c50b8603240868611083e1f0c32587c6807b029c02c801b167a00f40c081b5035635e43398fc31cd2298c0a6403d814e2cf42998059007a315c3ab81cd04b6220450d8d170ce500f600d80a70a660f041118dbb00b2142c01e81b1069e1d9c5318147023e160a0a9c7ef0f960b7c3de411f90021fc44d289e113a22f2c0a98a3c807b029c6dd850b0ce606e40c1809303261524263803d0b96066201ec801007a26d2070c6110f721f1c16c87ba8037048400d40cf814e06bc75a401b819e14940678567003609a4139803f01c2034406e8a99023d04d644f889d0c8e21fa08fc1ab0136029c02c8dbb05b50386067801b023e0b8c134809b00a60a7c39982730ace00fc252840b03720d4409a80e0881709a404d8053053e182c139803f094a13ec16385d901c3163c058840b01c1182e057860a89f714fc45b42e3823e0b8c00d44f9890a0894569448587222c845ee86fb17350fc65e78bd517960e4459886fb17550b8e0e58f54823f029c6dd8059003609a4067809b007e047c06a8d491f4a286208fc0cf003614a43978dbb0ace32dc13482730136154401f84a501c2111c6c980ad0162107466a8c8f068237442c78ca10372215c83e85d903060e0c306811f0fea048c27582e30192194c32287e08247268c064411f82461ebc52b811f0ff5048e5e58bcf023f0fc41e78484803713e4091811f051e00fc00d811d1ffe014c067856700ee06d40d58f010a8214fc19c8ca3059a12342bc85cd153213ec62b82870e6b0324347c9a317e212545f9428785aa0a1a27cc03f003604740678e87004222a221bc7ed04bb13e43f9880c82b7056c19c81a104b9048e7aa801a823f006c06b80cf0136048c7aa8f53015a047402987348037047c66a8eaf019e00fc45781e3086e006a08fc11f115e033c05381b300b235e42a088cb014e01646bc8e690a86150411b8567191e059429383c11efa032416a89a30d1d047e457803f01ae033c04d81e31d5e06f408f8ead086f029c6bc8541086d232e21b8b84915f00fc4578cd5148922be457803f01ae033c2b3809b1462078c64780a701361d9c11e811f037122be457819d014d22be079803f01ae033c04d886d115314a40f2433f8832038a12ec2d504ba295c24b87fa84bb0cfc12e486d80423b82381c03f015e35247ee42d5915e410c4bd8635123d0a7e2e08d8a850f0bcc5ea425d84ba2f2a09ec3a1136d035e6dd8290819f035c02980cf007e23d406b80530e0601dc1bd88f707ee0f0421c80cf01a6232c199889502ca0a0452a8e8b050e02ec2528de9127610642c7861f0a9608dc196813d18ae0a7c436890505aa24b4276892490db38b446e89e911f50a7e43688a906020a7a47bc0d700a61c0c03b80cf11960ccc44a81650502295408e8287170a088c47b413d89de24d409e8bca91ef014c1bd83c1094a37a449d844d0b9a33642bc89ad11ee24142358901072202fe05f80c8920b2f2c5e78bd509de0e4424b883520c22eaa47bc8f7130e11ac2778901825e216642c8bd891ef2f2c5e78bd509de125c800895c91eb034453048ef80a63a2c1b383770471232e01f8e8b01ae014c3818207041201dc1bd842d1aba0a5a381cf5501ad11ae381846b12011c0e38182eb05be23d2381c8cb05b2234a26ac8ef13160b7c48240d794a2035a08ac2c51359035e38180cf1d1624ac08a826901a2035c6de84d4919b1ac429944d59d16029c16dc5831af10456381803f0242220416d8d17022a3ab216dc03f0e06033c0b28ca10782048449584d501a60b6a440c283037a27ec0f1487780b635aa16dce8b014e06d402c8d79004608dc21b854510ee070416d487780b20ae42c1cd6b1ba10b6e3478671021a160c27782d511aa0b6c47b458389de21b443b82d3110110de02c843719a1135601f80cf02ca1c0c1e0812101ca))))) (q (q (q (ReplayFast.packedGroup 6 0x352450b80f901e60de467a401b8792006a01ec87b10ce0b4c43a401b807a04a4073803d00a600d400d84b3096a12941d0837b084a3584018893b1531076608c8053053e00d403c837b038a04047a940e7807a006c0ec801b0a42039c01e8053053e22840db81b50ffa3a1c7aa825b1ea5039e073803d003607660e98f5481cf006c29080e703b2006c0b2852b043e0b82073c03d01ce006a0ecc01b0a42006c01e850b01ce26840ec81dd04ae200416b8bca83bb1ff4029829f052e0ccc08e81b881cf073c7aa403d8036148401e40cf803200fc0738a171d0e215c64881dd003e216a01ec0cf036a00f20a1c86b0ff104be219810282471fe44fc886a81eb27e43fc40b38ebe0b9a01ec36d019e053c745801b096a129c05380591af208f426a81810a5602cc2918dc7007a050c2cc8f790bb215146688383021a27f43fc849b0f4e1ea409740b38036029c74584d501de033c0c0852b04ba01646bc81ab06da12d4253810d05e602cc0a1875f1f86123409187d881670bcc11e814d0b2a0cec07a80191ba2206c15b80b3125e190c06444d5814e0164067801b09aa03446e344d5819e059410f836d003614ac170c8f90219006600c8ee281bf335415889fa819f0db400d84b3014e016406f80cf05c2148c13a85ad1b8e0a1458e80b908ef0fe422342e181be006c1b680a701de033c3cb821f09aa14ac74584b305c211dc5ea82630f3111de0d88767047a01645a78d33179e10b41c0854508ed135606f801b06da029c067821f12fd033e25981931b5e14ac77b81470ebe033c00c802109ce148c66284d489cf077415b82b109ab2c5c33580c881bf029c12e805906da3a2c01f89e71452048414282691ffe037c071886d043e02c40ee82b105ae1ffc5e5436d8a5e006a0d6c62f12f104f63f48bca822b345c3f2843d10ad033e4d685d7058a26242c040b39a2e00f63398669035a1d7c0a68e2f04b634ca00dc03d003604a404d80a7019e06bc6dd80b2803700f40948e8b003600f405380cf01de06bc059c767047a046a01ec03d0a4a006c0598181035600f409e8035013204542988209118a07940108582827b3a2c00d80b30356060401e80a712aa097411e86ef027a1d5c1a085310c6600647b9413d8a6236640a6411f8a62077a077c50b207620043f889b5134a27448398a3c816700f429280b3007a04f408f820906da03bc205ca5506a10fc65ed8163159d03be01a801b041223142988dd701de328c4bf436d80a601dc1bd8f01041237f412e8e70823f00f4059813d0036142c0538cd5191e1bbc1b685310782047c4fd82ab12fd0db6647836c87cf216456943258fba1f4416987c2850f0e5c538413d816604f403b803500a60dec2528d5d127504f601e80b30036129428580a719aa1bbc09e85310782047c4fd82ab056225fa09ec13d0326096c0a240b3807a149408a80b2827b3a2c2f985eb135a2a7a059c03d0036029c12e86ef1b5e1e5c29881df0a46139a01ec01b007a014c14f80b30ace04f40c081b50356045403b8f010a8214fc294848d050e0bbe064810d0d1e0bca175c8d3105224544478786858f0bcc163881710fa0c9444342d990de1dfc448888f103d0b1e1758871102a0c944344287806a070c4a0802302860ce209ec03d003604f4143811500a600d40e1807706f62c740114287827a02cc2b38287036222c40a44287803604f429180b30ace00f414381cb00ee3c0429f80c911060b1c08682f705da249c49984ed12210b1e163810d05de203431d8810858f1f8c3f0862f0fbd04f605985670aa200f402983c10036026409e8797058e06c41438077191232e41bd8b1d18ae123417087f507e21f9a163c01b027a1e5c01e80990166159c04d855100a60a7c1e08115041201dc1038f0106f6150429f82c7085a3d4c19c82cd0af217346f4801b06f62c743cb80c918ae220c08684f913910b1e16389b701c206845ea87f50b1104f601e80b30136014c14f8115041201dc10382d902790b9624c849715fe2d2c38b8c2682a7054c47e88c905ca237a061c8db105e1f9c4a480c30f190b660ca89b6827b00d4294900703c902ce01e8053006a0f0400d85331a6204f404c840b030206ac2c182d9030202cc0a181b500a60a7c53180771ea60dec51c84d5087218441f386450fea18c4323c6550c921e2c4168919111e235a322c46b02190f9e5ea846b07ce18c6483891710561e2444788d48c23032483a87f5130e195416f88d089ab18c426a849b0c221fd43218907125d190e3278655126513565ea846b07ce135427688ec87cf0f9c27487f88c63032424d861112c2193c4ae45839a9205343af89ad0a960b14120440b8a6600f4029803505b200f404c8533006a014c698801b01de18c4143c03d022b00d4029828681df014c14f80351dee03bc5318f53066604540a440ef828e052c6a48ce501dd09761998eb4827b00f401a80531a620a7c00d813d030206d40d586730cde148c30c875f0c2640342ca825c827b14cc01e803500a634c400d813d06920d3c16c81b10132014c20585830c63315c03b8b1d06f5160e029803500f2298c6a488ee88173bdc0a38a1b14c504f600d813d0a4619ca09ec03d203e026401a80531a620a7c205866f037218640d48d11052604f210fc75f043e3282205c053053e3bdc33786190ebe) (q (ReplayFast.packedGroup 6 0x77c2bc8cd50c4d0b7e0b183cf0e4508fe07b82df196e08c400d82db0a52024e1e480a70b76006c16a85471312152c2668d17012608fc06c8a63029a06040a9810c85b714a416d42df996e04540ef85c904a90b6e2998547131208c4266858513590b561e0880281ef0f2407b429b81b60a6c821890e857f099418740f78a4203da14dc94b129218bc4a34205936628945168a2f040a28ca07bc01b096a0a6c1d380bd0942189c2c3852f057e037c4ab87d5096a0e9c0db85d51ac203da15fc01b017a128431385870d0601a425a829b09660e9c40180a7094e0ae40e481db057e09644c3827f05aa345422542d59b5e1eb42778a56857f0c341898d61036603de07b844685730c3c47c8258853714841e4852f0966098c65b801b096a200c253806909421a0c12f830f04b109fe080843484bf32dc13188f884b32f2c56f8c11179e303c102c02d13e5074645082e680370f1400d40cf8b9209ac2d8401b819e37a400d80cf03a200d41188dd70e6609641048205068e082a12ec26f0bfe16c2102c01b03a2081439a81d10036081406480cf003608c40e8803500a60a7c12c825d1bae129403b8f0106f6097c2ff85f118c9097e299853f05a909760678259041200d40298099003608c404f81d11bae1ccc10283c105a232dc6578e6d0a660c5c1d08129041612fc2a8814f02d20dec18c841d0e6a097c064848504b9097e4a188db12160a6c19e888884bb2c945f98ad3173e2dac1ee88ce84b3033c12bc035045b014c1d08ca88417014c14f83a101cd0766029829f10ae046403c4127841209941a58127057106b64ba81ad12ed0746067801b03a200d40298d310a560a7c1d0885701ce0dec2128eeb0c3e0afa0e8c0cf05020a0c01a80531a620a7c1d081d881df0ac433b40cf8792033c07780a71c12150c83e40ef803607441e480ef019e0f8c11884a50a6617fc2f8858f085e122c0cf80a683a3006c1e480ef019e0f8c0e886210c3a3bac21787e50916066c14b834b0036033c1e480ef03a218841f1861d1dd610bc3f2848b03360a5c1328e670a5608c47f941f18c92190a0e8c521131212342a58e0919c904be42b837901cd03be118825904fe0a24077820b1de9035e1e480a6819f006c11880d70be214ac29285fb019e0c2442381df13120ac410540cf8036035c2fd85250792033c5288e36822b32dc2e681de819f006c06b85ff0a4a3a2c2f884a50792033c077858f0a9614ac118811504aa077c6cc8b1b061610941bd83fd088206e404980a6822b035c295801b0a4a19dc2fd8cd90e6a18dc06440f181e2199c0a88591171103c612b8499092e26ac65f857481af033c00d8231094a03c404d8521022a09bc13281f105f60c1c06b812f0a8614fc195825f084236f40e181d1045a008a097c0f1003604540f882fb01ae0994137852101360f2411884a504aa17646cc8b1b0b1e026c0db80a703621d9c0978dd083e303c42b381150036099413785210136033c11884a504ba16f42a1853f0d060c4c12f81d119aa082c21081f102d22c7212fc5bd163607fc1c0842d084a0a5c30f858e84bb03c42b38115024732dc09142578b9e095a12dc193028d095e565815116c5045607885210ace026c00d823103be045415882550d061e4212accd50eae082c63481ef0a9d045600d823101e2159c29081df022a050e118830f0d06048e06480f38d1e0b52078c0cf003608c42528e8b0a6612cc079825504ca07240ed80f105f60c1c45081b71b7a008c0918143108e098c2c38365088e08b658e81b10291048e74589890bb22ad414b40f1803608c429980f303b607241328255094e3a2c06783c10792048c07881438c2618647758dbd004602d41fd875881e3006c11883c90782033c29984a701e609940e481db024609542528683196e0c4c0b48e8b14a236f431380230b0e2c741b280b901e2111a091ce8b1312152c3378255196e2c5c07a814f0b9e0c4c3fc832d052e3bdc27189ab14da17145e240f3803608c429984a7019e0f041e480ef01e6037c66a89fb062e0c3c15b814f01ea19cc34140f58cd6048a079c01b046200641e480cf01de03cc1a3834b069a03d4341875a81eb3a2c4c48547052e36f40738377023606c408140f3803608c400c85330966129418780f301ea2964337867305ea329a07ac3c101e60e0c00d8231062e053c18785330966129c74580cf07921a0c4c4854b02862c5c66980ef04620c3c196811b0d060e0c18b8533094e0b4414c82b9087e053c0a180f513a61f3207ac1ab01f103ce00d8231062e05a418780f318ce19ba079c857003608c418b8169029e0c3c1e480cf0a6612cc2538e8b07821a0c2a5832d01ea03cc6698123962e048a07acd610b0e0b3a079c29904620c3c1968683062e03bc29984a705a2142c08d80f5029e06ac079421f936229d20eec97912ee18d448e40f5829e06ac07a891b05c6167412f86d30d9e03e432388ab045a1edc54a8393017d03e6171891b0b3a097c36886e90daa1a1426380f91e2e107a07cc83513aa1e4a079c2db02860b7c83a864d09f62572073cdbd1be20a5a067c01b02ea006c073826d046203cc18a8317064e033c29089e3157e0b3c3ab82b1037a1602067c0cf01e7006c13682310a56284a067c01b04da08c4676831701be033a073c26d007e02bc0b78ff51bc2) (ReplayFast.packedGroup 6 0x348c06881c7119a03fc22380d51419034653181e3116606f41b34093816601442b381c911420b9c3308e8b00aa00d4049820703823d4c08c8101089502ce02a8099039208c4028856703b63a2c02a803520b20b9c059861314b204a4339843d0b8e172c69180e101a201dc53140d18a4602b425b80d1035206e2070c8131ba902ce0e48233046201442b381db021a3a2c1e28055006a02cc0a982090382072c7a98d23009e37ec0c0879701c1054e01a81fd1cfe054c18dc523055e047474041539b8606cc0a942db851a0cac19486c48127159c18d834f069200d40db8e8080ab01442b3805519aa037c4fd82b70ce5015600d82d5039208c4119805100aa076c1e083a7021a029c2b388a11d160d3c0da81b1133a02446e88ef71942054c46680ad0a4639fa02ac0510ace072411981db014e08c404986730ace2cf44b285a50a460abc337805505b6184c6d188cc8127159c3398eaf003608cc11885670782043416a83a7014e0f14049875f130e054c6bc854508f10b6e7bf84c50a8a34ba049c01b07820e9c11882db0125076e29781c980a2159c00d85331d1602f40ed81c9083e03bc3098eeb096602641a782e31a4633140588dc6883f072402885670a663a2c00d80bd01de184c77581db01320b8c20f867285c7268417141c980a2159c2998e8b003602f407786131dd6076c206834d039110862138102881b00d410481c50cf63d4a0e4c1db006a01442b38e8b0a66006c0778613017a0f2425383c100d207f434e81c904ca348c01185990572053c6c342b995a236cc5eb41fd870604a4206867283b7006c02885670a6603bc1e483c100d20b541d381fd03b6198406f82bf1072222a0edc1fd003601442b38533078a0b5474580ef0c263bac1e486731d1614cc25383c100360ae40ed8523055e0634058854903ee32c215cc01b00d21d7c15c41fd80a20d34028801b0ace14cc0778613017a0f2421082650a66076c7458eeb003606342a48cb103fa07dc2cc82cf062635e4053418d814e02440c68dd08843006c2b38533017a1a7220fc523055e02c46918dc6881b172c74043fd97ca125c5f44051878a01421b6c129089502160ab815d16b50146042809f010a026402883c106d9030e0798a6301850dde568821117cd0db6034801b0462088c06482e506cb2f945688bd71ece1cda16fcae302c63062079ca631d0d0146042809900a20f042998085006a006c03480f30b7a1a0c29f82df036a06c41958847029215e408a83650f223d4c0e1810107090d960ef82a906a20dc4206833b84c22da216fc035067601b416f833d91f240cc6078bcb15be2ccc15f8716867703240ef8cb706760afc09a82e585ca1fd45778c35182e320c619433b819214cc2a88313029e1a3c09142fb97ca2b443558be682472f945688bd71ece00b464f40f38036021402880c90e6600d4079812300da0a4c16fc1c3004603fc1c2429383ca1b5c38f41239b322c6c459889b0a9d03ce042803500a21ccc0918073052603ca15fc30d02190a4e034801b078232dc08a81e50b46128c5c2854f04821a3c19688f92066303c56f8c11179e21545bb41238246077a028c52f010a0264034801b094e12d425982df0d060afc2de808500a206d41958847036e161c19d82a500de12bc01a82e3052606f44d0843505f6008a171ccb105c50cee0e9831513790a9601a8e8100f20aa458a405185be1a0c0428035054a0144037807500d2006c25a84a70d060ae40e484b3057e12bc29080bd1b8e189c07f858705f70bec223430d844a2b4217dc0d506c90146034801b096a129c16f8683010a0a9415c81d3095e00d40288ca8854b12d42578035003601a41c18129054a074c81988f902890a9603c805180a20a94171c52106cd0afe65b8cd304c6097c15f814505710b7e00d80ee853730fc57a8c1d1b622e1a0a2d05d181d03fe1fd827e81ef3a4c51240ef8a421282042c3c5003608fc04240c3828a1e5a042c0ff018603dc1e480a7036203bc1958143046202144de8e7e82870cac2de85330a8602544ce82b1163503be07f80f7079206dc0d880a70186006c0778231191e1f5426e8e7f09ee128c375858b0896025400b827e81df03fc07b83c90362029c061853301de323c0ef8b1b055222541a840ef8362029c00d80ef04aa2c6c15a809481ff030c1e4801b05aa01a40a180ff044608c416f82310d06006c16a8529021a261c0f8849a81ff050c34185bd01ee0f2405380c3003614cc29f854305360b8426e8cd50556267407f81af13090a6e8198265062606ac6bc885d1339050e07b83c90186006c16a806902860bec18382e305350c1e155825485370f041e4801b00d2366458d829b007e1e7440984f685f7050c1e483c10186006c16a806904da0a6e14d8c39187e2bd436d8c1c856b1bac26e41438792030c00d82d500d2050c15a82e384460a6c16fcc39187e2bd46218bd509de0b7a15ac14301ee0f2405383c10186006c0ef8cd50eae095415a82e119420b2439785870af210d47dd41438286030e00d80c3047f0f041d340c3996e006c16a8069047e098c0da81b1036e168c0618465186630ec24b8c3e847f03dc11f82e3003614a417d85790af60ba431342fb85c614a465b86832066006c16a85cd19a60a0c14086270b0a133408682f588f2261a171ccb7022a))) (q (q (ReplayFast.packedGroup 6 0xac411c8fbf1ea5048e1588123046241044de832b02861532091c1350612102a06ac0b300d2006c2858051008a034405380350192035429381e103be128c18482bf05ca20f206ac0350282048c11887d504ce08642668585198502ce034801b0a16014402280d1014e129c28f82db01c202cc15880d50be20d42059c50b00d2006c02880450a3e034416d8e37094e038429680a701b60e0c0db851f0a5a129c05381410166032412c830d0601036e0db82a481a30f241e083c501b60264068414b84ce128c29881e081a3142c034801b00a2011429280d08287322c2bd85850c09034606d814301a23a2c034801b0a1601442898e4114723d4a0a1c50b00d2006c028804501fa036c081c5310245036e28580690036014402283a7014e149428580690036014402280fd01a2036c7458e7f09b61d5c66a81f319160d042bd85850c0a08c47228fb30a8a382206dccb719b2047a068c3c9078201a400d80db0a1601440228601057e0324034801b01a1036e28580690036014402285310286026428580690036014402280c90206336466a8e37074e0b5434780da8287050c285806900360144292804481ef01cc03b80f70b1e0e141fb844c81b7251c485863b01b5050e08180fd0a1601a400d8051008a029c01a8207026a050c2d486050b0a174c26685468287040c0e180690036142c0288045014e081c01a8cd90bfe09b41b38c8b0b1609fc20d812900ee112209ac1e509460d9a081c3c100d2006c2858051008a03f4081852703be32dc09a803b0f3a366458d8813013e0e9c27b4135826a03f428580690036014402281030a4e077c65b8143057e032404c82d5074e2224446865310f5050e285806900360144022852703be32dc58d83c513c60c2c04c83a709ba13cc3758d95067504d6034801b02860afc09a4143803601a407e850b00a201140818527014e077c185803503c2128c3998cdf19ca25bc2a7410387920f0407e801b0206050c04c8145874e39fa0a1c0fd003601a40538123044604d606880c8824700d46cc8b1b0e6622cc1b3410381fa142c034801b00a2011465b811e81fb142c034801b00a214ac022403d857e00f408640ef97ca13bc09140e1944a3a4c10240d5881a3baa068c3fd06c902ce29684b5094e142c02886010be2027c09385d5040a02cc0b485991dee3d1c0a5829705fe2682059c33b057101be24c8497187501464008a2a808b0144022806f0ace185c4508b4f05cd024e0a2839105bd01be0378099012601bc01a804500a2006c068852907c641e406a85130165035639981df1f7a06c472040d1914214cc1828231137a0342059ce411ea5024e037804500a2006c25980ef0a5e098c2de86210c3a3bac049809905c5024e15481b71a46371c1fc83fb088d01be022805101ae01bc15880df0a4214a412a819f028501be06b804500a201bc2908529033e050c704406f81ae006c1e083a7008a0144450806f0a6608c41a882b31cfd01be745801b09421874775805588463472022c051008a159c80f404581660154022807700dd02465128a2f1366272c4e640858126163a037c06f008a0154028812907c641e41de842b1ea501561e0801b008a00d4048806f0a522c6c6cc88b31026077c65b8733078a03541c18051052201a41e4812920f20904349854f01c20afc0a98db9084601547338181020604d407e883f010a11f20a9c1df0e6600d4535858f071a09ac720829681c32c6c6cc8677195a1aea06ac045012201bc2948035163632a203accb70252370a037c0450132024429983c5078201447458045017a188406a807700d2006c04883c9078214cc111810300a2011474583c5017a188406a803501a232dc0378075119a03842118476820730e45a28c1d0e2e2bd2070c0510a66088c1e283c10792006c034849b04ce03f408185af01c1040e30e86211d16006c034858f098a37e420d80e181c20694557808081fb2bbc24c8af081c32d443898be517ce1d545eb40d5806a03540e08f5301fa040424540d5806a04a47408dc304d209ac65b817906d902f64c4854b05ce339451c4091808a0264290852f00a23a2c00d84a10c3a3bac04880450036108c250812905c6122c65b81a507f201bc6e34091812202ce04c8044812314840288e8b0036128430e8eeb017a011404880938412081c7a985131a46046421880b50205024600d804500a214bc74584a10c3a3bac05e82e3196e035401a8d231d02371c0d780b2808b006c11f80450126024406b852900a2067c66a8dc101c20c1c1558543133903867228fb30a863822049c051008a035c04885290036077c58d8cb7056a3eca022c0910792014406b801b05aa01a429982230462024c1008cd5039627ec0e68881056e136c2668585059238242a28fb3008a03844c384ef08d607c461c40e195022d4c56f40939cfe32dc00d82d50a66067c1188eaf012a0434704875f0a8a0bd2048c52100a2035c00d8e8b094218747758093147e15240cf809103aa02ce1fd848a8127035c02883c90a5e3a2c00d84a10c3a3bac05e819f012632dc00d80bd1d1602cc06ac28312ad02ce0c6899c8127006480682cf20660b8202acadf1822303c4e58b7680a3015404c805103b602cc02a81c90036024c03b80d481a33abc06840d58ace228417386611d1600d4118834f0252) (ReplayFast.packedGroup 6 0x16a443940ad836206d40a48a5705ba13d4327863d101d01ce0a3814905fe0062037cb9102b22d82027c10d07ce00245f38bd715a2320c5f4400b878a0f240058073009e06c40da81b7015a0f0400d8f8d019210dc05a8d4d027a002403782bf06c902b605382b3196e098c1a8857d0966168c064828f064e10d42228077021a030c34787be81270e9c272400b8792002a03ac55917ed002e04980730036002c3148623051a0a042bc84cf19a6029c297826700ee136a005c0f70126029c01a822300e6013c2dd8cb701921a3c29781290016070410482070b9a01dc2be85a3021a11142358435051e037a005c3c1196e029c03a843f1d5a04341b2800b07cd024e039804f014e024c00d8533096612d405686290e1a0cdc311828f0502161c21a80db04ea04740dc80dd01e9036e28588f9067a09345e540ad809e03dc049ccb705dd01ce1e4804f00e6029c3ea801b0782014c0568f8d036a06dc12b82b1137a024c1478f0106f6316c2c5857b1cfa106c30580c9016b10dc52b87fb092e15940d640ad996e098c2bd84b301b61f5464784cb1d5e02b2039c04f003602d412280a704ae081c10481cb0036036c01a83c100a6142c03b80731e02316c2c5857b0b0a188c62b820b1532106c0698769059a056a06fcb0d1941036e12b85cd074215ec62d8f0081af18a431182810af2334a05ac01b0a6612bc053825718b622da056c381087a0df2027c0d7009e0f141e482310a6612d4253850b014e038412689fe809f0f141e480a701b60d1c0db80b51ea602b402780c8815b02b4248404f81b60d1c11883c901ae029c05a8f53006a14cc0e2804f03a612cc13184b5068e006c7c68533036a0c5416785871ac203c205ac0db069608c41e480d7014e0d1c691801b1f1a14cc2598263099212d406f81b1036a09140ff8297016a3bdc6b080c901e3142c3cc833b01e2119c1268bf081b708c429984b30036036c2e681d3061e0cc407bcb170191036e11883c901ae029c00d8533096612d406d828f0502334c06f80c9162e188c3d58587086a358407ac1b3088d037e0ba8ac081b708c41e480d7014e14cc25a84a70036142c31480db162e04a42ea829b049a1fe206dc2310792029c01a8533096612d425382d10a1604a466982af0baa0a647198317003e053c0b480791a220e0c21f82b9049a1fe434780f881af0f2406d829f00a6035a06dc3c501be0d1c1a58dbd0462029c1d0820b06fa07cc06d40df846214cc257801b01ea0a3426580df116e335207ac2310a6612cc25784b5094e006c31480df18b617340e98317029e05d445b80f481bf095c05340b5816a046c210406f80de30cc24a8c3481b30f5c29b40d589660972068c5bd0b4d02de0928458816717042d54093856227d2048c3a50b4102162578f7e80d30f3c23a4051871e0e8a026c3950ad9011600d903c807b0d4c6af401b8782013404c801b010a142c0348051008a00f432e856709420504048404d80d2006c04285670a160144022803d0cba074201ec03d010a159c7e980d10412142c034801b00a2013433886191a463d4c07e8207006a046403b844b09b603ec459404d81a200f410380350a1601a400d8051008a02142f985f90ace16ec32d83c101262cf402685471ea6046445984a3016a0404056841b00ee1112049c50b00d2006c0288045010a196c2b380930afe18ac173409380d2006c2858051010a159c02285fb01fa00f4068820701aa0f242f983c10cb600d42fc810d01262fa45f380d9026a02cc0928fff024a176c05b83ff00ee039205bc18515de305c52b8f4c816704a401a807700da02dc65180b2816f070405b8c56812701a400d850b00a2011404285670bf600f406880d517d2196c01a809301b3072c0e182e705d20ccc2c5827f1031024e00d850b00d20144022808501fa034401e83c10ace0f242fd8207021a17e406f8129070600d409a8fff1946039404980d900da03da049c09309d503de0698c5681cb11144d3822b01c9037e2f9812907060f0410380350ace0f242fd85f90a4604d40e080df016e01b462b40b781fe02dc20d844481bf328c0c0879701b30c9427487cf0f820b4c3ed40d587920afa01ec3c100360e9c0688cd50a1601a402880850ace27ec15580450bf60f242f589ad05aa14c401e40d181aa02641e0801b010a159c07e80d10289035628580690036014402280850ace03f408180d681a303f428580690036014402280850bf6159c2dd865b01a200d406a8b3d1312151c25184cd03c6036429140d581fa034428580690036014402280850ace040a068c50b00d2006c0288045010a196c2dd856701fa0f242fd80a7167a26242a384cd01b2148c08f40b383021e5c3e587bd05a61f5a042c3c907820212048c3a7012102161e280850132006c285806900a2011429580d102820e9c292809181be39fa042c0d10a1601a400d8051008a024405380350a5602cc10381230a4e035418482930b7a021206ac527208232243a88cc30525021601a85ff0be20c241a38a85010902ce29585250205024628580690036014402280d1014e00d405980d5040e048c293814100ee032404882bf05ca227444b84ed11110246034801b0a16014402280d1014e02cc06a8035040e048c29381410bfe17c4184834706e2079401081bf01ee02440d8806d040e)) (q (ReplayFast.packedGroup 6 0x8a4040869719023ca41ff86991a36069405341ad871e394a0d2cd19094e37620c7c18f01ae06b420381a515360f3c2b083911dae0fb40008711035e31cc22e41af80122b444d78f63117a2ab20d6c0d715a608a4064818f1d4e1a5437a81ad18b229d20d6c10d080e2c94569815b173e05ac1148ea70d2a1bd40d781ac83673c945fb41af80a63a9c34c8d1b13fe00c425685b7190a0d8c1c18bf707fe0dec238842512ce17b20d6ca1f17c906a62438ea6831f035c0c78561035103ee114844f092603ea0d4c353034a2b5428081ea834b0f3c7dc4195801204345f383770bce1d020c7c40706a604345f88ad3164a113c0b1802d04520f746878082831b1dd43b741799ea607620adcec10d221c720a9c0291271052e103816b1dee3d4c699819519bd05160908dff17a1050e7738713079e113c7cb41419c261cac6c141258ce60cac33440d182520e6c029837b12ce049469c8425085a0d3c2e58e7d01a223fa07fc05306f6259c21280fe826f0e644a24135800e07aa095c0071aad049609483a51306014c4b3837b025e10941a4861901fe08d4456833308f62072091cd3b1f5e1d9a08fc1751a5503f67e980fc8233179c0b08740820719cc178867081ef34ec216842519a23c341a681030172064c4aa8e0d01ee04ac4cb41039a7610946688f0d00b236ec6a4881301fe132a068c0d10ce104061cc84170242215c2268b3d0b96039a07fc5ef11fd03f647f8d3b1dbe10942f740fb82c63bb455540f98bfa166a07bc1950582037a06bcbf31806158407b8bdd133e12b41e980f901ae29e207ccbdd1f96027c56b40f797e6300c06480f7078629e41cb856101f229e456b800917d200941cc80a7010e03ec5e782290bce0a2a07dc0c905a20d34032890d16de09dc0af86e70fd61b040d581b310621e3c075831f031d03de601809f00622b5c07b80f9877e2fea07bc099165200245f480370ac208b410480f70822301207bc39b00a6282c4b3837b025e10941a4850101d22e542f78bce81eb10b469940f38bfa2532074c39b11fd019e307862d00cd01be074806f157103a60a88b0102aa2b22070c225026d035e01483931325030e72680ad96a21c4c240409380b2183c1e784970e22030c2418709046e12ec3b38e7b0701019e4bc8f8d1996035c24d400b878a019c5f9800b01c2019c5ee8093012e006c5828aff0e5e2adc715839301d1024e0338bdd015a2f3c0498bfa81df0eac3964093805a024c2ae83d100ed02b60338bfb015a0f4407085650932019c29e86e116dd03860338bf300ce002c00d809701c22bfc56388a315d22c1424c84530aba0d4c28383911c4103860568507015a0f440338bfb17ba40d45d140ad80ce024e00d8c0480cf0f14049800b00ce024c5ec835317e202b401680e11afa2f2a070c09301de2fc434780ad0016113c5ec877b0d221bc407040ef8126002c0798bf100ce03bc04980ad0c1e002c283844f06a60f6c3828749206a14ec5cf823712a903ce0498bd881df156405640e1805a0264726807f0e8e03840a782231eea2daa061c0590aba125c1ed860f0e321c44241874d0e1212ec5118381076611fa05ac00917ad024e05a80930186002a05ac0b5012602b42ae800b012e2b3c1c985930e261bcc76983ff01de03c61e28ad481df15742c987130d86043471589bf155a32ec40240b58126002c05a80c3812e1ad205ac0930016025c056855d159e00a41c985930e261bcc1b084a70d522b5471585bf1559024e1e280ef016a002c056860f07b6125c2ae80c3021a024c1118c83013229da049c0ad001618b400d900f0c521c347c6862319963c64146819d0af2161429988f90ece132c04c825f03a6024a077c00b015a183c1ed84970aba02d407780c3804a0fbc64f87130e322d44385807f021a0bdc1768658816b030c0568231005a157424b83db0c1e18b400d80b4818708c4056855d092e0f6c307800b0c5a006c06180ef813229c2061c025016b327c0a787ab12f102ce29e8b66815b006c5fb800b015a0f3c24b801b17c202cc00d80c3021a0e4c81040b3812e2b6a056c3c50016025c24b801b01662b6c05a80ad0187026453e40ad805a0f3c1c98993094e02b205ac62d09dd02b62df80ac8167006c5f0400b8c5a00c400540b180122ffc5f6876910122e9a056cbff10aa2dca03bc4990e9d002e1e480c9078a002a03ac9350c6e01d43298641131901d631b8935126218e4496404f89de01d2005c0a70016006c02781b5036e03bc0a080b1016601dc26f82fd1996161462d80ad09de030c4d1897509c225ca059c141003614ac079853104d202d2058c1b7036a17fc2f8826d06e6175424880e3096a12bc03b80b10166110a077c04f036e002c05380ef19b6050407880770782213422640f1828200d411680f081df013c00581b7014e17fc1a58caf01de01dc1e0844d0bea0db2077c231009e002c66481df014e17c434780ee81e314ac0a5404f814e002c078868f0036332c31b859f006a33641e0822d009e14ac111811481e31a3c00d800b199603c431b40ef878200d400d84af01ea03bc11683a118b60dfc2e0830281df2f9c07788c315a103d60048bd916d62fc42698ad281e3002c2ff82310a560452070ca8b17b1037e0b4814881b72514485863f1295030e4ad895f0c72251205ac1df04ce) (ReplayFast.packedGroup 6 0x6c1e2801517ae2f7407b8be106862f6a00ac04100f200542fd834d003619bc38683c501ee02ec07a816900122fa45b48be71f622e7205dc981002b02d41e2850b002a09345684015821a03dc00d86e5002a03e45f48b6917ce2fb42ad8493080a0fa200ac015005a03dc1a981290036018405d80f917d227dc5f38bed06ee156c249844f1c621e4c72f810b0a06141420184010d5d03e6285824c80f3010406483c500f203145ec40f584620c4a06bc3871bcd03165698be517e2134c5b5407997e601e404c801b13022f6452b8bcb018a2a845a38b19001e2d22062cad31c9a1a443ae8b9e80f327fc51081290d023d6c05780331ffe006c6a681b1032235ec157843f1a460a5c0f680788083035c02080a9078e2ff404f83c3007729ec5fa8493079e1e8c5ef88bb07263ac40148ba50e263afc01d86f3020a360c7698fd516e102a602080c901ae02a41df8bf515b21e8c5ef903717be00245f580530722070c08680c510c22e92062c3a102521da40b58b71021a031471d40e997ea00245f540a981ae032402080f917ea2ff42498ad9079e00c40048beb073203a453d80a700b202a46ca8123174a2b8439840a9873234ec2168cd1141e07ec69981030dee02a2074c00917d603242498a0f00c204a404c907b165603a45b884170ed2214c68c8ba50b9602dc10381d3030e082c0d581b505d60c64165877c81d304a41cc8493089e0f3c015815f1e8614f439683ff0dee176c222885701ea03a207ccbf50f462f7c81b8bfd17be2b6422784930e8e2dc40048beb0ed22e941c884bc809b014c45c404180820f0c02640a9872e04da026c0f901ae010402680a9078e2f6a054c0a9079e3e0c1e38a76809b035c064804101f202a402680ff14e20a1c22783cf1e6e1c4c388871518e61a3404b8b210d9a060c8248e0d020a04ac6da40ff815203fc1a98f9a81ff0e4c4d4404d821a0134538839701fb179c249844f1e6e061438983ff0d862a942368b9b029e05845b380390ec1013608683910282179c24983cf1e6e061438983ff0d862a940268a5b20ca299207cc09f008103de1c5839117ad02a61e180a881e7353c28d40a981ee027c0548a7517b2101c592821f01e503de1e38bf081e700a41a9844f0d4a1a24378835f1b060ffc7c78b6a81530f1c04f8bd9080e2c940868a75008e0f74014835317e2113c07b8b6b02e600e40798b3b0d121bc43938a3b06be02a40578b9f154a118c42f40f7889e0f741a98ded1c2503ce04f821e81a32cec378406b8ac23ee405940498a0204d4693404181e6034406b8049079e010406480f700d62b5424980f9159e0e6407b8ad50926113c1a68031014e158407e81c681f3013452340f79d4a03e47368059014d01ae07980d101ae0124020806b00ca0e641e780f7205629da07bc0c9069a00c405380fd0ac20632035c0c901e60344020834d01ae01241e7803100d6029c2038bdb16ce124c390853d070603f44b1406b879e05d409081b9206e029c0c98a7117b62e6c012844f09261f240ac806b193e143434840f38092044c06880d70092010406480f701e600245398be700ca424c5b440d181ae01240208031019203440d981c1077e0e6c56a844f092615844d7834d01fe071e3ba876f15b50706068803100a626bc1a683a101fe26e456d84ff0382070e7528e6d01f10706567835315aa0e4471841b381ae0324020804901a2044e0048ad081a3044c1df80f91d4a034407b4113822600c404c8065036606920dbc22912d506ce1cd834d0252260c07f8561031a2c9c2088bfe831b0f3c22784930a7a06345b941a580120f3c5f38b690926158429e418f9ff62e720aecbd717ce0bec2028b68822700c407b834d079e0e847e980ff0ac23ee45f08bdb089e124c0c640f780120f3c7dc8bd68093010406480d70092044c07b80f317e103de22780a715a605745f283990086019407b415d94ea00941aa83d51081044e81b8bd88093010406480d715a6012435f8ad30092044c04c8b250736113c1a689ff006203fc5fb84ff0aa601945b5815f1caa1a4475c8fe5173e05a43b8411395a601245f2806987aa04a404c8b25009601945b5815f18de00ac6db8b9f03063832024cbd9080e2c940248ea501f201a4068c0531cd901a65f2817b069a337c0c18e03143d01265ec8407164a2fc40248be517b2101c592834d13fe00c41d080ff036501261ee802d009628745cf81291c1a060c6db815f1ff62daa020c0c901ae063c034804100920efc1e78acf205629c2034c041077e0264567804900820434590815b173605ac567822900c2115c08685b902ba15843d94049895201060248031079e04340048069135e2b545688acf089e179c249856107de1d04389814f100a05843618aad08d201041ff84b702263302034c3cf021a08a407d8bdb0ac2212453b8099164e043407d815b174208a40048be700a615841e7876916da00ac7038d9d12d61a640688d1b17fe3c7425384d709da34640348e6d0ef101265ec8ad3045204345f8816301021a44638844f0bce27fc01881a5013229d4012804917ca0e6402c8cd11a7610b40d78bf70202215c5b58d33020636543b38d8d173d040e6e885cb020506be2a989dc8093009434a868d0d221bf434c8d1b07aa01243c18c7d071e377c28e41a595a604345f881630bce)))) (q (q (q (ReplayFast.packedGroup 6 0x3a41e2898117b62d9c0af80c081d32f640048bd7001e01b4062c0330add00d605f8bd91642003c0868035078a00245eb807b0aa22f6c1f880c19bd22c841e98bdd09263b9c359853d1cb20ffc5b38f5b209100d60868bd900122f5c007806d01362f7c060803513e237a41168bdd0296056c5cd40c1821a00245eb8bdb01f637a45ee40bf817e003c03680e9072203141e289810182003c03689810bf608c41e28009069a00b403d809b0aa20f4c74c89931ca21c4c25383ff16a21ccc09489ed00fa053c189831719be0cbc132820b052e066c0ae40c5817e03a4007806d0aa215bc062810304521e8a081c0091f9600cc5f540e9801e01b42a88b2501d2006c1e2898117ee2fc45b583df12b236c472a89cb09ae377434c40e9805a003c2a88bf50a0208a43a240bf817e0434016800f0aa20e44074801b044a3f446ce80ff87a22cb2074c5d1018b0e440168fd10b6e1e8a05fcb25021a003c2a882251f8e3a9c5fb86990036346c7b28bf480ef014c14f803502f100ce1a68053053e00d404d83a112ce01341168f011c9610942168f530a7e00ca036c573003615c2019c5ef1132171c2c782c3067206ac18881cb0625003e00783c10065003e0368033001e37a4005406d80660f04019801b001e01b404f809900122f5c5918bed15a20f4c2ae802d00ee0f145f340778012126429e8077193e2da40868159031d01b65ec8be50066026400d8bf712b22c9402583d920a20232019c033077e003c05f8bf517fa126401980c501322cac1e9809f15b218b4277853d00da2dc42f1867d0219031607480bf813e00cc1df800f017e158c0198099018a37a4347806d0bbe17845938ad5021a19f45b6802b036d01b601b822d0c5a03dc4bb8cd900d903de3038976818b00242b18ad117ce2c8c24c83d30a7a0fbc5b487130cfa2d441bb8320817f02fc2af800e817f00cc0078bf10bbe2b4c05f867d16d603dc72a40bf801e177c019862d0c0e2f2c114816312ee020434c86971a363204078810680db0e94094862d040e01b467489830896113421684150176180c2e980748067027c019800f017e2f7c0048beb0c5a37a41d08c03092e13bc1c88944817f0314019800f0ac618b43e98129159e01841e9800917ae37a45ee80bf07de1c4c3888b5118e61ec403f8e07010200045b3817f1b1216e2062c033080e031454d800f0ac603e61c883d300123b5c7b183ed15a2000455687111bd21da4639845d15ad0316019800f1f96031207ac4ad138d0316203802d0ac60e4474f86f50e2a164c19a8de900122c8a019c09f17ea003c2af8bf515a608a45fa8bd901ea03140078ad316d603e45f8817b006503e62af84050452057c2ef8d45114e1a5c1d98da681ef086c34c40f5801e2f645698bf50452157c7f38bf11ec236a2062c00f17ea157c0078bf517961784569822918d62f62019c4ad0351003e04f80c900660f0400740159caa2f6a007c00f001200cc00d8015013237a45918ad117da2f5c01680f70ab6120412583c51fa21c4c253822316a214cc72685fb06ed00ce0078015018a00cc0078015001203d46f48ad081eb0024064809900c204a46f48b69164600ac1e980f9077e2f9c72a869118e203fc5f6855713ba0434058834d01ea2e7207fcde90056026459182290a02374c51a40f9801202646f48b2307a62da47b18bd681eb3dbc6b2876d16aa1dca078c3ff08c2348468c40bd832e3832019c00f002a02f41df8033001237a45f34033817a019400a800f018a005400780bd021a00246f4803315a22fb42b08820817b003c00a80bd018b00246f48bea817b00540078009013237a45688b231f962f5a05dc34b068e0a5a007c09f001d02ce1aa83d9076901c6256831c801f005403880c9078a0f045ec8ad317e202cc00d8bf701322c946f48be5001e0d340018b6b070e3c1c20282f8801f37a45ec8ad317e22f2c062801b17ee32640078b9e8167057c0ac81e716d502c60cb81291c19000e04c8b2519322e7c22983d9009604740ba81b9030604e40018db6812312b42cb4071802a37a4048807117ea2b4c5fb8bf117ca0efc5ec8229132901c60488015025202642398061048a03245fa8ad317ee256403882d1069a154c05840719796058c03840b1917e22d43c0849d05461ce4087868704f501c65fb8bf5179601c45b5802b035d01c61148de917ca0d5404c8b2519322e7c2298c9d00e1024600a80990192185c05e4033806637a409483a5082e214c1b480b10122114466940b180660abc15b85b280f309c419f4015813e01041e080c9002a0e84020801b00f202c45678ad7129e0e444a2849301e102c60208015078a01e400d80b1069a17ec337870d130203d40a780b3185e2f745f08bdb16ce156c46040b3818602ea058c079003604340588c2f07e22f745f08bdb0ab6124c3fb80b301321da40d59049106902c60868079003602c405d80f917f62dbc0b1840519e103e61d083910ab612044a2871309262d444318b6c81772dcc602813317fd02c601683a102523d5404c8201072202c41e8855b0902394438c83ff0cfe113478085c309f902c659680b1180901e600d8bf717b22b4c5f9835300f20d342fd866f0e1a260407a8b6b013205a42838b250f3e2e7a03cc01b17e60f145e58ad3005a0d4c5fb8d7d17e1005606480790082) (ReplayFast.packedGroup 6 0x124c64f83eb00d500ce00c809700c62f841e8801900662f7425c855b0e321d34463403380c600642498acf004a2f841e88033009a2e6a019cacf0066424c5b3403380b236540c989f10062048412980af10ee0cb4381401980c600cc59083e100362f7c02383d300320e5c2b083ed0e2231cc7cf808a80332c8402983e100362f7c02383d306d62f7407f8ee70e2231cc045904907c2006c5ef8493089e3b9c38983d3008e1c44639808b030605b45b3802702ce06240c58d010a6a27bc4f583971d7e3bfc07e81090402080c08686d90dbe08bc39d80730a022cec0a384ab06b20d5c00c8d990aee13041378cbd0bba1dda029c3e100362f7c4f789eb00a62b3a019c06317c22c8402383d300ea060c019808a80eb018c5f0876300ea10a4590804707c2123c30680fb17be25a427f88331e0501d65ee8b2109260f4c1e48bdf01ca3b6a037ca6f1aa1018e078806f02020e6442b8edf1a76334424f8063012e0f840188dbb0332064c0c18425085a107400d80b100ea02ec0d580a1008212642b287f6814301b429f85cb1e2901d608680a90e261cc40508ad7180617a42b080251e12179c1f2406380de0e6469d842d10ae334424f83e1003636ec01887671d6a15042a2811b008218b424c856501ee02ec06d810500ea07740318cd9109d03de31680f68203105c1cc885700b236ec09081010ece35e40ce835c8203048420b83991a7610b4668849f07c2006c6dd80311ba2150402081010932159448980f7821a178c07b410587c201042b287928163115c13086ec815320140868b510d862d0456b8abd15b2124c552406f812e02c4083849f07c2142c2b7856108ae02a431684990bbe03dc032810500b235e43fb826100de2dbc04984b881ef115c07b41078162127c02c8d9507c2142c2b7856108ae02a431684990bbe04164bb84f11c9215ec5bc40b1820a0f0456c8c0901622e92082c12d03260f0456c8c0909721c4c5a88b411caa053c5a18b708207094c52681f51ddd03fe1f085510ac6010207dc3c90ec503e62a8804081e30f0c3b1404d82b20132077c03100d103a61e980fe802305642298010818b156c07440118a0e089415e80111ff90126773871316a20122034c069018903a677380e58e220036639823b001a3432003c55707a21dbc0038c9e818b0e642fb84291ab60de402e84cb0b0a338424481a10c4a3f3408d8d34818302bc08f40b798e6419a058c93d097102861e78493055901a6034839906f1027e0af809b8932177c0778adc80ef0f3c81540698732215c2148d5b04f2130c08d80a11e4d014e012804707a60e5c7a085610d7a1e94389871116a231cc72a86ac809b156c64f403784520f4c8144035938200ce38d84b8801f002429e8b688007000c01a83c1001e01b4062804c800700cc04f8113000500ce00780b7001e01b402680330132003c01a804d00da026c01b800f006a0efc00180bf00a6006c2a8806917fa2dc44608c0280d3014c01a83bf000600240d28be880a700d433e804c8007003c01a8053009a003c036800300662f92001c09f15a602641aa836b001e01b401a855100d201dc5928bf3173e0f641df8bf108a6000c5fb89d912b2338a001c035009a0efc5f8834d00362fd41ec8355009a0564229800316d600ac040cb3b0d2233e203bc069001e01b402680b117e501a6007806d00d20efc01a406997e201340348034806f00dc09483a51306270c0d085131d02172c093404d806a0efc01a800f009a014e1e0856e809b003c036803500ee006c0408053013e04342a88de9009a2b5456c8aad02322b5a026c10d0ba20132029c11d20f6014c14f839b06f6215c04f810d013637a4216841710a634cc68c804d0cca073c0e985d115ae0bcc2498ad48103006c01a80770736027c0868037001e15445f88bf515a6179c114816301022dac01584d918a61a6434b83b31a36320428e901508dd0206086803500ee027c569816300362fd4114800f0736014c2a889df01022e7a03bc077001e02de2b783c1006901de01a83bf001e01b400d80350aa202dc060899b00ee027c086879700122fac5f38ad1173a08a4040c453010101de05b810d17e22fd403b8b9f08a6027c0868035001e1544569822901010306007806d016e154404f80e9021a00d4007855115a62fc45fa8bf300ee08a42278080816f04a401a83a5130600dc007809b0aa20f0c20b88531a323d6c32f80c103a60c6c05b8f11029e0394074c00917d606545f440e5821a00d4007855115a62fc45fa822919e6020203bc09f0fd1013601b822d0412026c026842d074a01dc69c85410a7e04a44c188571a66109404f8053077e039411a80e91a3211340e981c50962199401188f9058a2c72074c415087209d444c820f067206ac16b40e58252105c42980b71a3219940d581d3039e0b1c16c40c1882e0e94094803708be03940d5848c8103020434b8c810d32346c08380f1155500d604c8034817f0f347464035817e00d404f8ace817f03041e2809f0182006c05f8035001e01b42a88ad507520e4407489810e1e2ab2074c0bf006a0e44060801b07522b5454d800f0aa200241f68ad10e261c443798d83155a1da46f48abd100a1d7456b40c1817e003c01a8551013e2a6c07c8ad8817f00d404f8ad2806b003c0368551017e2f640048bd7006a)) (q (ReplayFast.packedGroup 6 0x1c5c540e3800e2e2206dc00714bd032e0038ab2818b001c5b540c3800e3142060c007189502fe0038bf2816f001c5d740b5800e2d72056c007177502a60038bbc8143001c4f0409f800e2ee204dc007176d024e0038a6880ef001c5cf4075800e30da039c007170501be0038aee80d7001c6194063800e2f92026c007151d00de0038a74806b001c5694019964a001e00383e10005003e2b7804080131cf402e8017003a0de4765816f0582344c073400780320f1c0078a77000e0f8401a840714f6002453c80ff0286001a004c00f000e0d6c4d4800f14a60024539803700773fa4532403787a6001c22984ad0ac2140436e4035879200660078a470032003c53d800707c2101c7e58a5280330f1400783e1003629f4003835b003229e44d4800f14ee280c0034019801e001c1f0801b14fa29dc523802d001229cc7f48a65015a3542007c00f078e0f840039037078a003e01a800f000e00a404b8b2707a6006476b8bfc806b00d4007800700520d6c00c806f1dae001c1ad83e10076300a01ac00f000e0f840048019080e00d401b8beb017e3e0a01bc00908e600a41c98353006210a43f28279006e0f4c023804d019212641f18eb11d7e358c38987110e2a03ac3798c7304a21a341af8e9b1d120ffc0f48323054e044413e811b088e32dc472404d808e0f4c0268e1a806f10a413c87e507c2101c014835b00621e8c4dd80371dae3164256856109320eb437c80c91a36185c70d85150336176c14b8d33166900d61f084070012018c5f58b23006a2fb2031c3e1080e03a401483931fd201ac03986f71ca210140318b7080e710a41f0840701d200a41c9817302421bdc1f68e510e220ffc63980e3088e2a3465b8183091e19840dc406b87c2101c1ad83530f46273c2848b1280330f24007c00707c2003c00c90370192001c1ad83e100d501be1f083d3079e267a035c01b0ae2002a00cc00f000e00a41c9801915aa032424c83e100122b442148fe9157a3eb4556812100da13bc3c9897113ae03b41ff8111088e32dc4734019801e032400383e1001200645f3806b17fe006c3928bfd1f962c9a035c00917ce3fa45d08a0514020e4c1e88ed90aba1c4c38c871116a21d346398f2b118e2c9c3da86ad02a5006600780c9000e0f8481b83e10036029c003839313960024014806b16d22dcc7f4801880d7001c014819f00d604347d48009072600c464c8121022e05d44be80bb068e0d2c4ce81fb00323df45f64019893200241e88ed90aba006438c81590e9a231c5ce406b893200240b1801900e5003e1f0806b0036001c014839300de01d403b800f15aa253c728840513022ab2007c00700d61d8c03780770bf60d341f0801b001200a40498be717fe030c125814f094e26041188b6d001e0984336825b12aa39a46cc4093800e01ac03780770726272c04983e1003626045b94093800e0e4c4e583e1003601d44c0899116dd01de003806b00de0f8400d839300ee2b5456d8a0315ad01de086800700d61d8c03783e1003601dc5ff8539018501de03a839302c639345a887131e6e0fb42ad8c0480eb0f441e78c0480df1d8c004806b000e0e4c0cf806f19c22f9c4c08ad113962da2037c763033e00241f0806b003601dc037807517cd01de0cf800907c2006c568807580b210a483e848f0702186c692407399c22fb2037c007021a058c7268b510e2601ac3b1800907c2006c68f848117d901ae00383e1206d018e584803516e5014e28389da809b060c49f8a8c809316f40fc403587a600d201bc0290726158407a403580520e4c2ab8e96800f00d45388007077e29da01ac037000e2f6c1e3803707c22b3c01a801b17be15841cb884507ea2d4438980ca806b00dc0038bdb06ea00dc5f084b90ab600d405a83e10a1615bc68f804917b900d601b8be1006a2c8201bc0f1012e00da024c093008100de1df800707c22b54024801b17fa00dc03b8bfa8093001c02483c117f901260038bff07a240ac56a4037800e00245f3849f01e100ce7b6808c80330f442ae8c9e801f1c343d585fb0625001e0078a710786003c0038a710066291c00c8a6502b20f8400d8a53006e29ec53c80ff0eba2b32019ca4707c2006c53d800914e61584024803280330f8400d8a47003229ec22b8c991336201c52d80c90056026a00cca7b14f203fc0244007801e29c40038097003100de018800900d229ca00cc00914e629f400c8a5307a20312003c00f14fa29c45238763006e29ec0268a6508a60564004800714e6124c019404d8ec6002453980330ec60024539895500b229f452384570926113c0038103100d00de00783c114e100ce24f8a78803303bc53c400f803200cc01b80b5012e0024568802507c2006c5f5800f173a05646a8809b16a203243898b4f17d62fa407f8ee6801f2b4401283e100362fac22b804d1ece2fa407f8493032a03040074037803202d400c8033012e00245f68ad1078239ac5f54033803200cc1e180b4806700641f080b500122c8c5688033003600dc5f5404d80120f8400d8beb13363264064809f16d100ce0048ad1004a2c8c05f8bed006601340378b9c809b002464c8b691caa02dc348403380122fb45688025008e2fa42498a1d173a41a42ad800e8033006404b806307c200cc00d8bdf00322b3c0128561009a1c945ee404d879e) (ReplayFast.packedGroup 6 0x561dc803907be1dac34f8b51002901ae1ca802b0ed60a5434f8b510de64014726403982de029401c83b714e100ee03c8a7c807304e40688a7700d600e41ef803a80d704e4068806a8077141c1a9803b14f23434066403b870e40d401d8a7281df19e41c386fe81a30ee40b740b1829e287a01cc18d06b600e453e408388a6020c34d81308157057c0ac80b4802702ac0b585dd0bca31cc01280470ea62874366801306b20d5c0c5824f044101e601c83b700f102be1ec81ac80f3021c03c80a780f6000c05340ab8a0202c203cc039078600d2038c3bf020501861aa83d90101014635380de80730184028803900e202aa01cc07917ba02bc01c80d1004a011c05583b900f22f6c50e8b9a815f018405580af00a1034605580a500f229c2055c079007201ec0438cc702ad01e60308051015601c403c40b39bd200fc1cf84290242202c6ad873d08963f3420c8cbd02ea172c11a8114815700e4028806100f204cc05980af01a202ac023802d174a287460140ab826602aa068c0391e6a02ce030803900a201e405783b9014a29e4532880914ed02be0908681073a0de4018812f050a1c0a03cc01b007201ec001903680a300e403c80af00a202941dc856b028e2f7c53880c917b600940b640af820e014603c814700a101e6099805102722f7c5eb8a71071e00e437186911f9d014601c8061027201e40578beb14f601441dc8bfd02b2058c0a28ba4815f34a479a8a7280f300e403d8d7480e30e7439e8017003a0484214844b19c2359c0d58d02807301c401c8061024201e40a3856b015e0e742148f271ab61cf42258985083232f465b8eae815f00e403c814700c201c41dc8c99014602bc01c806100e202940518a47159e3e8c1ff8a4900522b441c4835f0de21bf41b7841d07b2144203cc061007e01c401c80a5014604841f18079073a10a479388571ab604cc39e82790896106465e839f02ea3f3415b8aa280f304cc030803900e2028c56783b91932028c03c80af81662b6203cc0a501463e8c1ff8a4715a200a41c480f306bd01c603c8039077601c203cc03901462b3c01c80a307722b540c2804581a22b5a01cc039006a041c00d8109008a04ac1e380030206179c0778036808b0184090817300f2006c043822f02fa12440109079157e32f466e8044807305740838039003604241a98003006e05e405f4039803604240b383530256018401c812120c60ffc05789290036040c05f85010bce0f7422787531c4e1cfc24a80f910a1059e370806082bb000c6ba40ef805203ba079c18f0de103be25683950311037e1a98d4a80c304cc030406b939629da030c06b17be01ac5b3817b02fe037c0358061077200543488c73008e1404114815d17b6059c0644061808e0184079869118e231cc0778fe919c202dc0a881830e5103be07788031d9d03ce0138d2681bf01ac5b3806b17ba05ec03580f302fe0f741dc807b008e1ec41fa86990d221a545ed8d1b18e61a34227815f0d9a060c0c8807b0f62140459d816b0026043463c82bb01bd0646043904882ff03cc035813f81462b3a079c06b020d02c6079824680e3028c56c406b80d62dc4038806b02f6028c56c8395139602ae1dc8bfc80e30424035c07100d605ec79a80a3155901c6062806b82f63cd4035817f02f601c422b80ab073a10a439e885706f209e40188dbd02362214222844b068a0abc75740ab8146316437886fd072a2b441b7841d1cce2af405884530d6e08340c18e1b0f4101c605183b915a901ae0bf817b00d602ac2148fe9072a01dc22981550d6e01c40c185df1c360322055c17b02fe01ac045c19100c501ae03581031fd200a41a9804719c2060c62c86f1078e31cc6388113015619d4023808b10860eac109813e80d70184401819500d601ba0cacecf1f0906461c48d830d161bc2035c3c700d505fe0bd8f35032a06440bf419582f63cd40bf80a302f6065456a80d1889e0f741a980d082ff06541a9817b02fe039407183dd089e03460688c5882ff06540bf8102832b065479a817a832b0ee41e3803482f3011c0bc419181462b5a0c7c04b07b231cc37e8df518ee060c11b821483131404113874282f706240b7818d14e229ec52d817b077229da0c6c0a502dd06260b78185814a028c523417f8a020d4c25689c50de21d4c05f417b895a36c20bcc6a300ed05d600b801d12da36f20b7c003006d05b628082290bbe157c60a40b395aa2b4455e80b3021905ae01285e701e62e520b3c55f114d05861a989da82bb185c51b8f99091900ce0008bfc800b0424000c3df04761e6c1148005000200ca0add0250255055e00180f482a71dec378414f809634f20a5d03514c900361ef800c81c3055c07041478ad2006a0a1cc751aa105061d789c0827b08ec1244139814a000a099c3bb00350236099808c800f001c52b4137800e04f209ac00713b104ce0038958825b001c333412b800e2f2a094c0071369049e0038afa8247001c515411d800e274208cc0071485045e0038a4a8227001c5614111800e2bf2087c0071525042e0038c4e8213001c5fa4107800e2f62082c00717ed040e0038bf08203001c4ff40ff800e312207ec007147903ee0038c4681ef001c54840f5800e2a1a078c007184503be0038c1681db001c60f40eb800e3082074c00716f5039e0038a2681cb))) (q (q (ReplayFast.packedGroup 6 0x842588048804300c40cf8fa91332015404b809d003600542588020802b005401a4049833e025c04e801b1f5200c40d38fb3047a046c0218099004601ec11a8065033e3ea42458e41163a02ec0b4897c8043067c04b809d00363ea40188fb300aa26640218099006e08dc01081bb037e10242c7848d169e390402480cf0bb60424280821d0d961b1c34c873f07ea1464014811080f7293c0f04079813a012a039c0a3007501be1ea808080d70e244e54069845200ea028c2bd00a1018604b805d8146006202dc0a50452012c79983b70065014e112803480a314044288453042d013e401850e80030004595404d80022c9a025c00114a5011e0008b08808b0004589403b80022a6a01cc001165900ce0008b20805b0004591401980020062015c57d14c609cc05c4029809e006c009c55f021100160cf81211ced000600080a3000900361df8106800b000400283c7020500060ae83b9000a000456a400989fe154c06c4005800a028c004400580120294002800d0002291c022801300022b3a006c001001a2b62009c3b7001100361dd8009800200d401583df010e0f241e18109020e13fc006816f017e011c06f86a70119001600680090002001403c81270026044c64c80cb1fd2035c03740138002002400680050052045c6f4806f0096004a014c009001a0014023801380f2000409383df06a608ec2838e0b1ab100361e48139001200dc002800d00ee32647f4808b018900360048109000a04e401b801309fe0d4c1ef800c802700ac004c0a3001100362298dc90e0d00260048005001a00040238029157a114c009402999323fa455680ef15a1004e0028009005200341ca83df06a6004c481835e802700140008009001a0ffc2028aad000204841f9900915a1003603c800115b500260528001148d001600283b7000a05bc004802b0aa601e4018806900c604d41c7829c801301e40828001001204a4034884b00dd00261e48108800b041c09f800180020eec0008139000a00241e2804c801300140008033078a0f0428b80ec800b04e40068013000a002405a80db006600b435087011fd23c7c039402d8272004c06d89c10065002609c8013000a002406d40058272001401b4009804a354434883b1006500160128033000a050c03b4005827232640064001800204241dc8033000a0edc00480330002145c5ef40098272004c52d816f076e04e4006803307be29c40188a7b14ee00b427f8061035e29cc086839d0012052a000c001006701e4019813914f900ce019802b076e2f82019c03300262dcc01583bb02720034015839d0e7a01746ad84290242112c6bb837906b601ec1e58d1708520484225880b0e7a016c02e80b31d5e068406e8f9d196d00ce0098b730272003401d8bed193228445ff8a1500662e9a00ac22902110036035800d076e014c01c801518062f7c1dc805117f9014e1e080530072145c00a405380a62e6c01c801507be04f400989e50dc22d9a029c039002a31d400683b700fa00e40128d51008e00545ed8bfb06a6014a03ec3b9001901d6032812a801b01d40068039004a011c00a801300fa02d4449850701c60efc0b080e880fb01d40068039002a01ec03e8089082e3c4c7d18006811300941ef808910ca115444986a701da141c15040898136014405b407d801a005403e8001078a02b203ec41300ea00e443281870d3e1ae436480e11f4604aa03ac0150026039403a80fb0002042c1e080eb204a022203ac00d013e00e4012814300290036009800d01ca01d40958039002a333c20b851701d501d6006807501f600e4012801502c631d403e400d801a01d60b88074801b0054009800d01c641a4076815b00261b84071400d8072009400a808f0256058c006807c811f1b8403ac013018900e6009807501b603dc00a808f030e024c83480f5204a00e2047c001021e141c11d801301b60f7c04786a7078203d406f9025009a022609d812a80eb01ac1dd8a7a80d7000400a4061816229ea028c3df0a0e01444e0401580f200545ff803b80f20ee4082401580f200540098b7280731b84095401580f200e45d3803b00f200540308be10dc201ac1088e4c80d705943488c730d9a060c64b406180f2301201cc03b00f200940238a1d180900ce0128d510d2a1a343488c7300260f644a986ad1075005601d8079004a011c00a8033143a0edc061403380f20edc1df80c0802b00541db80a8802b004c8348b72801b00343484013802a004c03c823b02090056019800100c200cc1ef8015002600e403580f080c300e401983df0ed61a7c5a88e55002a004c00083bf01fd00ce009802b80f2041200ac0130072011c00d801500561a44639808918ee366c0c1807519c2030a015c013003639541e280c0802b004c01c83df0ed61a7c5a88e5500d60f141e080ec802701e40198039002a30141dc8bff1caa1a4434a868d0d321b2c68d8a15142200ac00983bb1811004e02385010452004a019c0d1077200e4019851717b500ce1dc83c1006500561db8061019a01e40438833002901861dc807917fe033403c806107822f82030c079019a03cc057841d1cce30245f68061174d02be03c80cd0072395434880f30dfa02bc5f6406182be00ac229806081e700c40348be0819b033428b803881a3050401c40cd877201e401c907317fd) (ReplayFast.packedGroup 5 0x2464c804508a6029402583f300710076002800d00ba00ec0048c99008a056400b8033000e02940258395026600e47268f4d0d220ffc37e880b1e3e00b2006c005002e00cc00380a50096028c01d8395000a0004004801700660034022822902b20244000400d8012001400080170066001c64c800d008e00ec202802f003a351434a86f5014a3fa40258d5300590076002800d00d1005e1db8006801300140268005001200ec006c00500b900261dc8005014d001e00c8005813a025c01a800d020a02640038037004a002468f8063020e2a2c0028cef018a326403b815901050016003800d1a3e018c1eb83550012041c04c8a8b000a01f47048331044a04ac283860900ee114c01e8707018a1bd422d4009800a003400383c1012e026401b8015006a009403f86991a36042406485550209001e0388103018e041a002c09d002e00740038d1d1a3e10ec00483f7033e3ea4006842b078a106c018803f000a17ac2c78085004225f406981f7099d00861a4834f09a22672002c00d1a3e347400383f7003a10e4018842b033e3ea400286690ce6049430a834f0b1e26742688084800b34740038009003a0fdc21c83c508360014095843b0042198c7044021993225f433680dd0e9614a447c401d802e001c68e8d1f0876025c00483ff01320f1420c8803003a00d47a68106803b012405e8136802f01f4004c007081e001c68e800d078210542148099006e0fdc0cf8fa9002e123430a861b0962163c7bf85b5099e0a0c4ce40079a3a067c0068099000e0f042148037091a183408480630012041200bc8a50232028407e81231c3e2902003c07d078a02640038059003a347420e800d0042041c01b8017020500860cf81a3029a3d143af401780ee04140318a8b08a6017c6a140078132041c20383c5006e001c00b80fc800f34740068097020e101c1e2842b085201547d9819f1f5202642468f110c2a008400382428043067c7d48107080e015424686151dd63ecc0cf8d4d091a1854788800d155240346cc8a63046214a42988523059219cc0da8148800f3bac0f781fb037a02142c785c70be600ac06a85b1004604ac00381d704e6014c0c0804e802f1634144800d012e34c46f28129008600fc09180e700d60472006c097033e02740068021003a123430e8621201a040c0068017169e0274024801b002a026401b801f821200d406480250052019200bcdc101020f040108057003e005c00e809900aa2664018811f20f208d4258807a8103027400d807d880e041a032c50110f100361e2809d080e0032024c12d02a202ac0714021813a006c2038107033e3ea44cc80550062)) (q (ReplayFast.packedGroup 4 0x342b78011001e1254033400d8782004a004c3bf00250006009801700e2004c00b801b0212002c062816f004e001405f800100ee055403080350012018c00c8399002200ac0198a9d0306003401185410081002600b8061006a002c062800100ee055400d8109000a02fc227816f004e0022000c017000a02fc227801b0212002c062816f004e018401a815f000200240314001802e002c0628061006a057c00e801b021200140b7810100620094000801100420054280801f172a046c706812a8027005c083400b801600140088061005e002c016801320d20054081810900ee05640288074802700a408340118aa2004c020400b8782018401a8037005e006c09080050206041405f800b07b600fc4c084b70256004403b403780360ffc0018007000a00bc03080350206041405f8107072a054c768400b820e002c014403380360052017c177077e041c014865706b600a4002800b80da002c064402d80c200d2000ceb5000100ae66880008053101c00040258ece0002011c0950001008611e8000803b064c000401980b2000200bc09d0003000400c807300b60062006c22900c9000600083bb003100261aa806e800f01e401b4005800a017401d8007002e002401980a500960e5400689cb008d00360068133000a001c00e839d005a) (ReplayFast.packedGroup 1 0xb8003000a040c000800700c200d400590730189001600083c50051000600b8001020a001405f80090206))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27215 : (runProg 6 (evenMask 217) (s27215,get4 s27215 0) p27215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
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
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h52 h72 h80 h82 h85 h88 h102 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s27215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5179,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,(R (R Z6469 u24 24) u88 88),Z989,Z989⟩,⟨Z2122,(R (R Z7677 u24 24) u88 88),Z2122,Z2122⟩,Z3204⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5460,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1379 91),Z6830,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2404,Z3327⟩,⟨⟨(R u91 Z558 91),(R Z5691 u112 112),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1535,Z7025,Z1535,Z1535⟩,(R u37 (R u21 Z2710 21) 37),Z3645⟩,⟨⟨Z722,Z5853,Z722,Z722⟩,⟨(R (R Z1817 u97 97) u103 103),Z7256,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2935 121),Z4975⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5221,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6498,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2195 u44 44),Z7743,(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3257⟩,⟨⟨(R u72 Z392 72),(R Z5493 u112 112),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1399 27),Z6893,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2516 121),Z3385⟩,⟨⟨(R u108 (R u80 Z604 80) 108),(R Z5736 u112 112),(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1565 27),(R (R Z7108 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u102 Z2791 102),Z3719⟩,⟨⟨(R u80 Z760 80),Z5993,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u108 Z1853 108),(R (R Z7337 u24 24) u88 88),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2974 121),Z5083⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5335,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z6618,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u108 Z2264 108),Z7789,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3274⟩,⟨⟨Z466,Z5572,Z466,Z466⟩,⟨Z1476,Z6922,Z1476,Z1476⟩,Z2620,Z3460⟩,⟨⟨Z647,Z5767,Z647,Z647⟩,⟨(R (R Z1630 u16 16) u24 24),Z7142,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,Z2839,Z3811⟩,⟨⟨(R u82 Z910 82),Z6148,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u102 (R u101 Z1937 101) 102),Z7383,(R u102 (R u101 Z1937 101) 102),(R u102 (R u101 Z1937 101) 102)⟩,(R u121 (R u91 Z3041 91) 121),Z5121⟩⟩,⟨⟨⟨Z141,Z5428,Z141,Z141⟩,⟨Z1330,Z6758,Z1330,Z1330⟩,Z2341,Z3297⟩,⟨⟨Z507,Z5616,Z507,Z507⟩,⟨Z1508,Z6986,Z1508,Z1508⟩,(R u52 Z2655 52),Z3596⟩,⟨⟨Z690,Z5786,Z690,Z690⟩,⟨(R Z1735 u38 38),Z7186,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u52 Z2871 52),Z3875⟩,⟨⟨(R u82 Z932 82),Z6262,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z2011,(R (R Z7650 u24 24) u88 88),Z2011,Z2011⟩,Z3173,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1029 82),(R (R Z6474 u24 24) u88 88),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u108 Z2145 108),(R (R Z7685 u24 24) u88 88),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3209⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z5466 u112 112),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),Z6847,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3351⟩,⟨⟨Z579,Z5708,Z579,Z579⟩,⟨Z1539,(R (R Z7041 u24 24) u88 88),Z1539,Z1539⟩,(R u37 (R u21 Z2720 21) 37),Z3665⟩,⟨⟨Z742,Z5863,Z742,Z742⟩,⟨Z1822,Z7266,Z1822,Z1822⟩,(R u121 Z2941 121),Z5008⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5261 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1105 21),Z6569,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2201 108),Z7756,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3262⟩,⟨⟨Z406,Z5503,Z406,Z406⟩,⟨(R u91 Z1421 91),Z6900,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u52 Z2544 52),Z3415⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z5742,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u91 Z1584 91),(R (R Z7113 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u102 Z2795 102),Z3743⟩,⟨⟨Z776,(R (R Z6053 u24 24) u88 88),Z776,Z776⟩,⟨(R u37 Z1878 37),(R (R Z7342 u24 24) u88 88),(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2979 121),Z5090⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5378,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1199 u88 88),Z6722,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u108 Z2273 108),Z7805,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3278⟩,⟨⟨Z478,Z5588,Z478,Z478⟩,⟨(R Z1495 u85 85),Z6930,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R Z2641 u116 116),Z3519⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5772 u112 112),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u80 Z1642 80),Z7150,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R (R Z2855 u103 103) u117 117),Z3820⟩,⟨⟨(R u82 Z918 82),(R (R Z6186 u24 24) u88 88),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u102 (R u101 Z1941 101) 102),(R (R Z7634 u24 24) u88 88),(R u102 (R u101 Z1941 101) 102),(R u102 (R u101 Z1941 101) 102)⟩,(R u108 Z3094 108),Z5127⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5434,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 Z1347 82),Z6771,(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R Z2350 u38 38),(R Z3311 u112 112)⟩,⟨⟨Z511,(R Z5636 u112 112),Z511,Z511⟩,⟨Z1512,Z6996,Z1512,Z1512⟩,(R u52 Z2659 52),Z3615⟩,⟨⟨(R u80 Z700 80),Z5812,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R Z1762 u97 97),(R (R Z7229 u24 24) u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2888,Z3887⟩,⟨⟨(R u27 Z941 27),(R (R Z6451 u24 24) u88 88),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z2032 u38 38),(R (R Z7655 u24 24) u88 88),(R Z2032 u38 38),(R Z2032 u38 38)⟩,Z3180,Z5151⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5192,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 Z1046 21),(R (R Z6485 u24 24) u88 88),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z2155 108),Z7699,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3234⟩,⟨⟨(R u72 Z332 72),Z5479,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u91 Z1389 91),Z6858,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2434 u103 103) u109 109),Z3372⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5715,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1549,Z7050,Z1549,Z1549⟩,Z2766,Z3689⟩,⟨⟨(R u80 Z751 80),Z5874,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u52 Z1830 52),Z7281,(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u57 Z2947 57),Z5020⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5273,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1139 82),Z6581,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2209,Z7762,Z2209,Z2209⟩,Z3266⟩,⟨⟨(R u65 Z441 65),Z5507,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1425 91),Z6907,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u82 Z2577 82),Z3434⟩,⟨⟨Z622,Z5749,Z622,Z622⟩,⟨(R u91 Z1592 91),Z7118,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u102 Z2799 102),Z3752⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z6058,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u37 Z1883 37),Z7359,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2998,Z5097⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5403,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6730,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2281 37),Z7810,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3282⟩,⟨⟨Z491,Z5598,Z491,Z491⟩,⟨Z1500,(R (R Z6973 u24 24) u88 88),Z1500,Z1500⟩,Z2646,Z3564⟩,⟨⟨Z676,Z5776,Z676,Z676⟩,⟨(R Z1654 u88 88),Z7166,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2859,Z3835⟩,⟨⟨(R u82 Z923 82),Z6202,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u37 Z1961 37),(R (R Z7640 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z3112 57),Z5134⟩⟩,⟨⟨⟨Z177,Z5442,Z177,Z177⟩,⟨Z1352,(R (R Z6819 u24 24) u88 88),Z1352,Z1352⟩,(R (R Z2378 u109 109) u112 112),(R Z3315 u112 112)⟩,⟨⟨(R u91 Z541 91),Z5648,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1517,Z7003,Z1517,Z1517⟩,(R u52 Z2663 52),Z3632⟩,⟨⟨Z704,(R Z5819 u112 112),Z704,Z704⟩,⟨Z1788,(R (R Z7235 u24 24) u88 88),Z1788,Z1788⟩,(R (R Z2910 u88 88) u116 116),Z4175⟩,⟨⟨(R u91 Z970 91),(R (R Z6456 u24 24) u88 88),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7661 u24 24) u88 88),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3193,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5214,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1060 21),(R (R Z6490 u24 24) u88 88),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z2159 108),Z7735,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3246⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5489 u112 112),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1394,Z6877,Z1394,Z1394⟩,Z2449,Z3378⟩,⟨⟨(R u80 Z596 80),Z5723,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1553,Z7060,Z1553,Z1553⟩,(R Z2777 u38 38),Z3694⟩,⟨⟨(R u80 Z755 80),Z5965,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u108 Z1846 108),(R (R Z7332 u24 24) u88 88),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2953 57),(R Z5066 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5317,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1162 21),Z6595,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z2252 108),Z7775,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3270⟩,⟨⟨Z455,Z5546,Z455,Z455⟩,⟨Z1446,Z6915,Z1446,Z1446⟩,(R Z2588 u116 116),Z3443⟩,⟨⟨(R Z640 u5 5),(R Z5754 u112 112),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1603,Z7134,Z1603,Z1603⟩,Z2829,Z3764⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R (R Z6122 u24 24) u88 88),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u102 (R u101 Z1933 101) 102),Z7372,(R u102 (R u101 Z1933 101) 102),(R u102 (R u101 Z1933 101) 102)⟩,(R u57 (R u27 Z3015 27) 57),Z5115⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5409,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6742,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2330,Z3288⟩,⟨⟨Z499,Z5608,Z499,Z499⟩,⟨Z1504,(R (R Z6979 u24 24) u88 88),Z1504,Z1504⟩,(R u52 Z2651 52),Z3575⟩,⟨⟨Z680,Z5782,Z680,Z680⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7178,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u52 Z2864 52),Z3861⟩,⟨⟨(R u82 Z927 82),(R (R Z6246 u24 24) u88 88),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1971 37),(R (R Z7644 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R (R Z3155 u109 109) u117 117),(R Z5141 u112 112)⟩⟩,⟨⟨⟨Z191,Z5452,Z191,Z191⟩,⟨(R u27 Z1365 27),(R (R Z6824 u24 24) u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2389,Z3321⟩,⟨⟨(R u91 Z550 91),Z5661,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1525,Z7011,Z1525,Z1525⟩,(R u52 Z2667 52),Z3639⟩,⟨⟨(R u80 Z711 80),(R Z5849 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1812 u97 97) u103 103),Z7242,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u121 Z2931 121),Z4711⟩,⟨⟨(R u91 Z979 91),(R (R Z6461 u24 24) u88 88),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),(R (R Z7666 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3198,(R Z5175 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5180,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z999 52),(R (R Z6470 u24 24) u88 88),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z2134,(R (R Z7679 u24 24) u88 88),Z2134,Z2134⟩,Z3205⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5461,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1380 91),Z6833,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2406,Z3331⟩,⟨⟨Z560,Z5694,Z560,Z560⟩,⟨Z1536,Z7026,Z1536,Z1536⟩,(R u37 Z2712 37),Z3649⟩,⟨⟨Z724,Z5854,Z724,Z724⟩,⟨Z1818,Z7257,Z1818,Z1818⟩,(R u121 Z2938 121),Z4981⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5237,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1095,Z6501,Z1095,Z1095⟩,⟨(R u108 Z2197 108),Z7745,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3258⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z5494,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u27 Z1400 27),Z6895,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2529 121),Z3386⟩,⟨⟨Z605,(R Z5737 u112 112),Z605,Z605⟩,⟨(R u27 Z1570 27),(R (R Z7109 u24 24) u88 88),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2792,Z3722⟩,⟨⟨Z765,Z5997,Z765,Z765⟩,⟨(R u108 Z1855 108),(R (R Z7338 u24 24) u88 88),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z2975 121),Z5084⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5372,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6622,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R u108 Z2270 108) u112 112),Z7790,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3275⟩,⟨⟨Z471,Z5574,Z471,Z471⟩,⟨Z1477,Z6924,Z1477,Z1477⟩,Z2632,Z3462⟩,⟨⟨Z650,(R Z5768 u112 112),Z650,Z650⟩,⟨(R (R Z1631 u16 16) u24 24),Z7143,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,Z2841,Z3813⟩,⟨⟨(R u82 Z911 82),Z6162,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u102 (R u101 Z1938 101) 102),Z7387,(R u102 (R u101 Z1938 101) 102),(R u102 (R u101 Z1938 101) 102)⟩,Z3052,Z5123⟩⟩,⟨⟨⟨Z161,Z5431,Z161,Z161⟩,⟨(R Z1331 u18 18),Z6761,(R Z1331 u18 18),(R Z1331 u18 18)⟩,Z2342,Z3299⟩,⟨⟨Z508,Z5621,Z508,Z508⟩,⟨Z1509,Z6992,Z1509,Z1509⟩,(R u52 Z2656 52),Z3602⟩,⟨⟨Z691,Z5787,Z691,Z691⟩,⟨(R Z1737 u38 38),Z7187,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2873,Z3879⟩,⟨⟨(R u82 Z933 82),Z6273,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z2016,(R (R Z7651 u24 24) u88 88),Z2016,Z2016⟩,Z3174,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5189,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z6476 u24 24) u88 88),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u108 Z2147 108),(R (R Z7686 u24 24) u88 88),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3210⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5469,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),Z6848,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3352⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z5710 u112 112),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1545,Z7043,Z1545,Z1545⟩,Z2753,Z3666⟩,⟨⟨Z744,Z5869,Z744,Z744⟩,⟨(R u52 Z1824 52),Z7267,(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2942 121),Z5010⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5264,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,Z6570,Z1115,Z1115⟩,⟨(R u108 Z2203 108),Z7758,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3263⟩,⟨⟨(R u1 Z411 1),Z5504,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1422 91),Z6901,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u52 Z2552 52),Z3417⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z5743,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1586 91),(R (R Z7115 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u102 Z2796 102),Z3746⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z6054 u24 24) u88 88),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u37 Z1879 37),Z7343,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2980 121),Z5091⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5379,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1254,Z6723,Z1254,Z1254⟩,⟨(R (R u108 Z2274 108) u112 112),Z7806,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3279⟩,⟨⟨Z481,(R Z5591 u112 112),Z481,Z481⟩,⟨Z1496,Z6931,Z1496,Z1496⟩,(R Z2642 u116 116),Z3524⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R Z5773 u112 112),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u80 Z1644 80),Z7158,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2856 u103 103) u117 117),Z3823⟩,⟨⟨(R u82 Z920 82),Z6197,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u102 Z1957 102),(R (R Z7635 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u108 Z3097 108),Z5128⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5436 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 Z1348 82),Z6773,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R Z2351 u38 38),Z3312⟩,⟨⟨(R u27 Z518 27),(R Z5637 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1513,Z6998,Z1513,Z1513⟩,(R u52 Z2660 52),Z3616⟩,⟨⟨(R u80 Z701 80),Z5813,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1765,(R (R Z7230 u24 24) u88 88),Z1765,Z1765⟩,Z2893,Z3891⟩,⟨⟨(R u27 Z954 27),(R (R Z6453 u24 24) u88 88),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7657 u24 24) u88 88),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3186,Z5153⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5207,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 Z1053 21),(R (R Z6486 u24 24) u88 88),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z2156 108),Z7703,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3239⟩,⟨⟨(R u72 Z334 72),(R Z5481 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1390 91),Z6860,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2437,Z3373⟩,⟨⟨(R u80 Z592 80),Z5716,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1550,(R (R Z7056 u24 24) u88 88),Z1550,Z1550⟩,Z2768,Z3690⟩,⟨⟨(R u80 Z752 80),Z5918,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1831,Z7282,Z1831,Z1831⟩,(R u57 Z2948 57),(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5276,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1140 82),Z6584,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2211,Z7770,Z2211,Z2211⟩,Z3267⟩,⟨⟨(R u65 Z443 65),Z5508,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1427 91),Z6909,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u82 Z2585 82),Z3437⟩,⟨⟨Z628,Z5750,Z628,Z628⟩,⟨(R u91 Z1596 91),Z7119,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2801 u117 117),Z3756⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z6068,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u37 Z1885 37),Z7361,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 (R u27 Z3003 27) 57),Z5098⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5404,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6736 u24 24) u88 88),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),Z7835,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3283⟩,⟨⟨Z492,(R Z5601 u112 112),Z492,Z492⟩,⟨Z1501,(R (R Z6974 u24 24) u88 88),Z1501,Z1501⟩,(R u52 Z2648 52),Z3568⟩,⟨⟨Z677,Z5778,Z677,Z677⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7172,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u52 Z2860 52),Z3841⟩,⟨⟨(R u82 Z924 82),Z6213,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u37 Z1962 37),(R (R Z7641 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3132 121),Z5135⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5443,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u82 Z1353 82),(R (R Z6820 u24 24) u88 88),(R u82 Z1353 82),(R u82 Z1353 82)⟩,Z2382,(R Z3316 u112 112)⟩,⟨⟨(R u91 Z544 91),Z5649,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1518,Z7007,Z1518,Z1518⟩,(R u52 Z2664 52),Z3633⟩,⟨⟨(R u80 Z708 80),(R Z5843 u112 112),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1789,(R (R Z7236 u24 24) u88 88),Z1789,Z1789⟩,(R (R Z2911 u88 88) u116 116),Z4539⟩,⟨⟨(R u91 Z971 91),(R (R Z6457 u24 24) u88 88),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u72 Z2056 72),(R (R Z7662 u24 24) u88 88),(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z3195,(R Z5165 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5215 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6491 u24 24) u88 88),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2168,Z7739,Z2168,Z2168⟩,Z3247⟩,⟨⟨(R u72 Z386 72),(R Z5490 u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1395 27),(R (R Z6889 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R Z2458 u16 16) u44 44),Z3380⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z5724,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1554 27),Z7062,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2778 u38 38),Z3696⟩,⟨⟨(R u80 Z757 80),(R (R Z5981 u24 24) u88 88),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1848,(R (R Z7333 u24 24) u88 88),Z1848,Z1848⟩,(R u57 Z2955 57),Z5072⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5319,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u21 Z1164 21),Z6596,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u108 Z2253 108),Z7782,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3271⟩,⟨⟨Z459,Z5548,Z459,Z459⟩,⟨Z1447,Z6916,Z1447,Z1447⟩,Z2594,Z3446⟩,⟨⟨(R Z642 u5 5),Z5757,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1606,Z7135,Z1606,Z1606⟩,Z2830,Z3789⟩,⟨⟨Z830,(R (R Z6124 u24 24) u88 88),Z830,Z830⟩,⟨(R u102 (R u101 Z1934 101) 102),Z7374,(R u102 (R u101 Z1934 101) 102),(R u102 (R u101 Z1934 101) 102)⟩,(R u121 (R u91 Z3029 91) 121),Z5116⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5412,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6752 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2333,Z3291⟩,⟨⟨Z501,(R Z5610 u112 112),Z501,Z501⟩,⟨Z1505,(R (R Z6980 u24 24) u88 88),Z1505,Z1505⟩,(R u52 Z2652 52),Z3577⟩,⟨⟨Z681,Z5783,Z681,Z681⟩,⟨Z1712,Z7179,Z1712,Z1712⟩,(R u52 Z2865 52),Z3864⟩,⟨⟨(R u82 Z929 82),Z6249,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1972 37),(R (R Z7646 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3158,Z5142⟩⟩,⟨⟨⟨Z247,Z5454,Z247,Z247⟩,⟨(R u27 Z1372 27),(R (R Z6826 u24 24) u88 88),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2392,Z3322⟩,⟨⟨(R u91 Z554 91),Z5668,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1527,Z7014,Z1527,Z1527⟩,(R u52 Z2670 52),Z3641⟩,⟨⟨(R u80 Z713 80),(R Z5850 u112 112),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R (R Z1813 u97 97) u103 103),Z7249,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2932 121),Z4911⟩,⟨⟨(R u91 Z980 91),(R (R Z6462 u24 24) u88 88),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2106 121),(R (R Z7673 u24 24) u88 88),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3199,(R Z5176 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5184,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z1009 52),(R (R Z6471 u24 24) u88 88),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z2135,(R (R Z7680 u24 24) u88 88),Z2135,Z2135⟩,Z3207⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z5462,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R u91 Z1381 91),Z6839,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2407,Z3337⟩,⟨⟨Z565,Z5702,Z565,Z565⟩,⟨Z1537,Z7029,Z1537,Z1537⟩,(R u37 Z2714 37),Z3661⟩,⟨⟨Z735,Z5857,Z735,Z735⟩,⟨Z1819,Z7263,Z1819,Z1819⟩,(R u121 Z2939 121),Z5002⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5243,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1103 21),Z6536,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z2198 108),Z7747,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3259⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z5496,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u27 Z1401 27),Z6898,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2537 u97 97) u117 117),Z3388⟩,⟨⟨(R u108 Z606 108),Z5739,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1572 27),(R (R Z7110 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u102 Z2793 102),Z3724⟩,⟨⟨Z768,Z5998,Z768,Z768⟩,⟨(R u108 Z1859 108),(R (R Z7340 u24 24) u88 88),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2976 121),Z5085⟩⟩,⟨⟨⟨Z88,Z5376,Z88,Z88⟩,⟨(R (R Z1197 u85 85) u88 88),Z6705,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7794,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3276⟩,⟨⟨Z472,Z5578,Z472,Z472⟩,⟨Z1489,Z6926,Z1489,Z1489⟩,Z2633,Z3463⟩,⟨⟨(R Z665 u69 69),(R Z5770 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1632 u16 16) u24 24),Z7144,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,Z2850,Z3816⟩,⟨⟨(R u82 Z913 82),Z6169,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u102 (R u101 Z1939 101) 102),Z7391,(R u102 (R u101 Z1939 101) 102),(R u102 (R u101 Z1939 101) 102)⟩,(R Z3075 u44 44),Z5124⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5432,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u82 Z1344 82),(R (R Z6767 u24 24) u88 88),(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2345,Z3301⟩,⟨⟨Z509,(R Z5625 u112 112),Z509,Z509⟩,⟨Z1510,Z6993,Z1510,Z1510⟩,(R u52 Z2657 52),Z3613⟩,⟨⟨(R u80 Z698 80),Z5788,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u102 Z1755 102),(R (R Z7227 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u52 Z2876 52),Z3880⟩,⟨⟨(R u82 Z934 82),(R (R Z6449 u24 24) u88 88),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z2019,(R (R Z7652 u24 24) u88 88),Z2019,Z2019⟩,Z3175,Z5148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5190,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 Z1043 21),(R (R Z6482 u24 24) u88 88),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨Z2150,(R (R Z7687 u24 24) u88 88),Z2150,Z2150⟩,Z3211⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5470,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1387 91),Z6854,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3353⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5713,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1547,Z7044,Z1547,Z1547⟩,Z2755,Z3668⟩,⟨⟨(R Z747 u16 16),Z5870,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1825,Z7271,Z1825,Z1825⟩,(R u121 Z2943 121),(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5266,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1121 u18 18) u24 24),Z6572,(R (R Z1121 u18 18) u24 24),(R (R Z1121 u18 18) u24 24)⟩,⟨(R u108 Z2205 108),Z7760,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3264⟩,⟨⟨(R u65 Z434 65),Z5505,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1423 91),(R (R Z6905 u24 24) u88 88),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u52 Z2553 52),Z3432⟩,⟨⟨Z618,Z5747,Z618,Z618⟩,⟨(R u91 Z1590 91),(R (R Z7116 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2797,Z3749⟩,⟨⟨(R u80 Z806 80),(R (R Z6055 u24 24) u88 88),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u37 Z1880 37),Z7347,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2981 121),Z5092⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5381,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6725,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R u108 Z2275 108) u112 112),Z7807,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3280⟩,⟨⟨Z484,Z5594,Z484,Z484⟩,⟨(R Z1498 u85 85),(R (R Z6971 u24 24) u88 88),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2644 u116 116),Z3525⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5774,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u80 Z1648 80),Z7160,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R Z2857 u103 103),Z3824⟩,⟨⟨(R u82 Z921 82),Z6200,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u37 Z1959 37),(R (R Z7637 u24 24) u88 88),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z3100 u116 116),(R Z5131 u112 112)⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5439,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u82 Z1350 82),Z6778,(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R Z2353 u38 38),(R Z3313 u112 112)⟩,⟨⟨(R u27 Z522 27),Z5639,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1514,Z7000,Z1514,Z1514⟩,(R u52 Z2661 52),Z3619⟩,⟨⟨Z702,Z5814,Z702,Z702⟩,⟨Z1786,(R (R Z7232 u24 24) u88 88),Z1786,Z1786⟩,Z2899,Z4107⟩,⟨⟨(R u91 Z964 91),(R (R Z6454 u24 24) u88 88),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7658 u24 24) u88 88),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3187,Z5154⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5209,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1055 21),(R (R Z6487 u24 24) u88 88),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u108 Z2157 108),Z7725,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3240⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5487,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1391 91),Z6869,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2438,Z3375⟩,⟨⟨Z593,(R Z5718 u112 112),Z593,Z593⟩,⟨Z1551,Z7058,Z1551,Z1551⟩,(R Z2774 u38 38),Z3691⟩,⟨⟨(R u80 Z753 80),Z5961,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u52 Z1834 52),Z7285,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z2949 57),(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5294 u112 112),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1145 u85 85) u88 88),Z6593,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2222,Z7771,Z2222,Z2222⟩,Z3268⟩,⟨⟨(R u65 Z447 65),Z5538,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1428 91),Z6911,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u82 Z2586 82),Z3439⟩,⟨⟨Z634,Z5751,Z634,Z634⟩,⟨(R u91 Z1597 91),Z7128,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2806,Z3758⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z6070,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7368,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),Z5099⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5405,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6737,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),Z7846,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3284⟩,⟨⟨Z495,Z5604,Z495,Z495⟩,⟨Z1502,(R (R Z6976 u24 24) u88 88),Z1502,Z1502⟩,(R u52 Z2649 52),Z3569⟩,⟨⟨Z678,Z5779,Z678,Z678⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7176 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2861,Z3854⟩,⟨⟨(R u82 Z925 82),Z6221,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u37 Z1969 37),(R (R Z7642 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3138 121),Z5136⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5444,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1356,(R (R Z6821 u24 24) u88 88),Z1356,Z1356⟩,Z2385,Z3317⟩,⟨⟨(R u91 Z546 91),(R Z5656 u112 112),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1519,Z7008,Z1519,Z1519⟩,(R u52 Z2665 52),Z3635⟩,⟨⟨(R u80 Z709 80),(R Z5847 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1791,(R (R Z7237 u24 24) u88 88),Z1791,Z1791⟩,(R u57 Z2918 57),(R Z4659 u112 112)⟩,⟨⟨(R u91 Z973 91),(R (R Z6458 u24 24) u88 88),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2086,(R (R Z7664 u24 24) u88 88),Z2086,Z2086⟩,Z3196,Z5171⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6492 u24 24) u88 88),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2170,Z7740,Z2170,Z2170⟩,Z3251⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5491 u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u27 Z1397 27),Z6891,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R Z2460 u16 16) u44 44),Z3382⟩,⟨⟨(R u80 Z602 80),(R Z5734 u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1558 27),Z7067,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2779 u38 38),Z3706⟩,⟨⟨(R u80 Z758 80),(R (R Z5982 u24 24) u88 88),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u108 Z1849 108),(R (R Z7334 u24 24) u88 88),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u57 Z2956 57),Z5078⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5320 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z6606,Z1193,Z1193⟩,⟨(R u108 Z2257 108),Z7785,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3272⟩,⟨⟨Z460,Z5550,Z460,Z460⟩,⟨(R u21 Z1455 21),(R (R Z6920 u24 24) u88 88),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u52 Z2597 52),Z3447⟩,⟨⟨(R Z643 u5 5),Z5759,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R Z1627 u16 16) u24 24),Z7136,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2831,Z3799⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z6130,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u102 (R u101 Z1935 101) 102),Z7375,(R u102 (R u101 Z1935 101) 102),(R u102 (R u101 Z1935 101) 102)⟩,(R u121 (R u91 Z3038 91) 121),Z5117⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5421,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1307,Z6753,Z1307,Z1307⟩,Z2335,Z3294⟩,⟨⟨Z504,Z5613,Z504,Z504⟩,⟨Z1506,(R (R Z6981 u24 24) u88 88),Z1506,Z1506⟩,(R u52 Z2653 52),Z3578⟩,⟨⟨Z688,Z5784,Z688,Z688⟩,⟨(R Z1733 u38 38),Z7180,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2867,Z3866⟩,⟨⟨(R u82 Z930 82),Z6257,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u37 Z1973 37),(R (R Z7647 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3166,Z5144⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5455,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1377 27),(R (R Z6827 u24 24) u88 88),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2401,Z3323⟩,⟨⟨(R u91 Z555 91),Z5670,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1530,Z7015,Z1530,Z1530⟩,(R u52 Z2672 52),Z3642⟩,⟨⟨Z714,(R Z5851 u112 112),Z714,Z714⟩,⟨(R (R Z1814 u97 97) u103 103),Z7251,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2933 121),(R Z4930 u112 112)⟩,⟨⟨(R u91 Z982 91),(R (R Z6463 u24 24) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7675 u24 24) u88 88),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3200,(R Z5177 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5187,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1018 82),(R (R Z6473 u24 24) u88 88),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u108 Z2144 108),(R (R Z7681 u24 24) u88 88),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3208⟩,⟨⟨Z300,Z5463,Z300,Z300⟩,⟨(R u91 Z1383 91),Z6840,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2427,Z3339⟩,⟨⟨Z567,Z5703,Z567,Z567⟩,⟨Z1538,Z7030,Z1538,Z1538⟩,(R u37 (R u21 Z2716 21) 37),Z3663⟩,⟨⟨Z739,Z5858,Z739,Z739⟩,⟨(R u52 Z1821 52),Z7264,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2940 121),(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5258,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1104 21),Z6538,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u108 Z2200 108),Z7754,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3260⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5500,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u27 Z1402 27),Z6899,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2541,Z3390⟩,⟨⟨(R u80 Z608 80),Z5741,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1580 91),(R (R Z7112 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2794,Z3742⟩,⟨⟨Z770,Z6009,Z770,Z770⟩,⟨(R Z1867 u116 116),(R (R Z7341 u24 24) u88 88),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2978 121),Z5089⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5377,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z6719 u24 24) u88 88),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R u108 Z2272 108) u112 112),Z7803,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3277⟩,⟨⟨Z475,Z5587,Z475,Z475⟩,⟨(R Z1494 u85 85),Z6927,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2639,Z3517⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5771 u112 112),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u80 Z1635 80),Z7146,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R (R Z2853 u103 103) u117 117),Z3817⟩,⟨⟨(R u82 Z914 82),(R (R Z6185 u24 24) u88 88),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u102 (R u101 Z1940 101) 102),(R (R Z7633 u24 24) u88 88),(R u102 (R u101 Z1940 101) 102),(R u102 (R u101 Z1940 101) 102)⟩,(R u108 Z3090 108),Z5125⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5433,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1345,Z6769,Z1345,Z1345⟩,Z2348,Z3303⟩,⟨⟨Z510,(R Z5634 u112 112),Z510,Z510⟩,⟨Z1511,Z6995,Z1511,Z1511⟩,(R u52 Z2658 52),Z3614⟩,⟨⟨(R u80 Z699 80),(R Z5799 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u102 Z1756 102),(R (R Z7228 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2887,Z3881⟩,⟨⟨(R u82 Z935 82),(R (R Z6450 u24 24) u88 88),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z2028,(R (R Z7654 u24 24) u88 88),Z2028,Z2028⟩,Z3178,(R Z5150 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5191,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),(R (R Z6484 u24 24) u88 88),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z2154 108),Z7688,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3219⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5472,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),Z6857,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R Z2433 u103 103) u112 112),Z3359⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5714,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1548,Z7047,Z1548,Z1548⟩,Z2758,Z3670⟩,⟨⟨(R Z749 u16 16),Z5871,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u52 Z1828 52),Z7278,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2945 121),Z5017⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5270 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1138 82),Z6580,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2207,Z7761,Z2207,Z2207⟩,Z3265⟩,⟨⟨(R u65 Z437 65),Z5506,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1424 91),Z6906,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u82 Z2574 82),Z3433⟩,⟨⟨Z621,Z5748,Z621,Z621⟩,⟨(R u91 Z1591 91),(R (R Z7117 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u102 Z2798 102),Z3750⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z6056 u24 24) u88 88),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u37 Z1882 37),Z7354,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2982 121),(R Z5095 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5399 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6726,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z7809,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3281⟩,⟨⟨Z488,Z5596,Z488,Z488⟩,⟨(R Z1499 u85 85),(R (R Z6972 u24 24) u88 88),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2645 u116 116),Z3531⟩,⟨⟨Z671,Z5775,Z671,Z671⟩,⟨(R u80 Z1651 80),Z7161,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R (R Z2858 u103 103) u117 117),Z3830⟩,⟨⟨(R u82 Z922 82),Z6201,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u37 Z1960 37),(R (R Z7638 u24 24) u88 88),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z3106 57),Z5132⟩⟩,⟨⟨⟨(R u72 Z174 72),Z5441,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u82 Z1351 82),(R (R Z6818 u24 24) u88 88),(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R Z2354 u38 38),(R Z3314 u112 112)⟩,⟨⟨(R u27 Z531 27),Z5647,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1515,Z7001,Z1515,Z1515⟩,(R u52 Z2662 52),Z3620⟩,⟨⟨Z703,Z5816,Z703,Z703⟩,⟨Z1787,(R (R Z7233 u24 24) u88 88),Z1787,Z1787⟩,(R (R Z2908 u88 88) u116 116),(R Z4163 u112 112)⟩,⟨⟨(R u91 Z967 91),(R (R Z6455 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7659 u24 24) u88 88),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3188,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5211,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1057 21),(R (R Z6489 u24 24) u88 88),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u108 Z2158 108),Z7733,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3245⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5488 u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u91 Z1393 91),Z6873,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2443,Z3376⟩,⟨⟨(R u108 Z595 108),Z5721,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1552,Z7059,Z1552,Z1552⟩,(R Z2776 u38 38),Z3692⟩,⟨⟨(R u80 Z754 80),Z5962,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u52 Z1837 52),Z7286,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z2950 57),Z5065⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5296 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z6594,Z1148,Z1148⟩,⟨(R u108 Z2251 108),Z7774,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3269⟩,⟨⟨(R u65 Z450 65),Z5545,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1429 91),Z6912,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u82 Z2587 82),Z3441⟩,⟨⟨(R Z639 u5 5),Z5752,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1598 91),Z7131,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2827,Z3763⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z6121 u24 24) u88 88),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u102 (R u101 Z1932 101) 102),Z7371,(R u102 (R u101 Z1932 101) 102),(R u102 (R u101 Z1932 101) 102)⟩,(R u57 (R u27 Z3014 27) 57),Z5100⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5408,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6738,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2329,Z3285⟩,⟨⟨Z497,Z5606,Z497,Z497⟩,⟨Z1503,(R (R Z6977 u24 24) u88 88),Z1503,Z1503⟩,(R u52 Z2650 52),Z3572⟩,⟨⟨Z679,Z5780,Z679,Z679⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7177,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2862,Z3859⟩,⟨⟨(R u82 Z926 82),(R (R Z6245 u24 24) u88 88),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R u37 Z1970 37),(R (R Z7643 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3144 121),Z5138⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5450,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u27 Z1363 27),(R (R Z6823 u24 24) u88 88),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2388,Z3319⟩,⟨⟨(R u91 Z548 91),Z5659,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1520,Z7010,Z1520,Z1520⟩,(R u52 Z2666 52),Z3637⟩,⟨⟨(R u80 Z710 80),(R Z5848 u112 112),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1799,Z7239,Z1799,Z1799⟩,(R u57 Z2929 57),Z4703⟩,⟨⟨(R u91 Z977 91),(R (R Z6459 u24 24) u88 88),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2093 121),(R (R Z7665 u24 24) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3197,(R Z5174 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6497,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2193 u44 44),Z7742,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3252⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5492 u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u27 Z1398 27),Z6892,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2488,Z3384⟩,⟨⟨(R u80 Z603 80),(R Z5735 u112 112),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1559 27),(R (R Z7107 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2790,Z3718⟩,⟨⟨(R u80 Z759 80),Z5985,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1851,(R (R Z7335 u24 24) u88 88),Z1851,Z1851⟩,(R u121 Z2973 121),Z5082⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5321,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1194,Z6610,Z1194,Z1194⟩,⟨(R u108 Z2263 108),Z7786,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3273⟩,⟨⟨Z463,(R Z5568 u112 112),Z463,Z463⟩,⟨Z1470,Z6921,Z1470,Z1470⟩,(R u52 Z2600 52),Z3449⟩,⟨⟨(R Z644 u5 5),Z5760,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1629 u16 16),Z7139,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2837,Z3810⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z6146,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u102 (R u101 Z1936 101) 102),Z7376,(R u102 (R u101 Z1936 101) 102),(R u102 (R u101 Z1936 101) 102)⟩,(R u121 (R u91 Z3040 91) 121),(R Z5120 u112 112)⟩⟩,⟨⟨⟨Z139,Z5426,Z139,Z139⟩,⟨(R Z1329 u18 18),Z6756,(R Z1329 u18 18),(R Z1329 u18 18)⟩,Z2336,Z3295⟩,⟨⟨Z506,Z5615,Z506,Z506⟩,⟨Z1507,Z6983,Z1507,Z1507⟩,(R u52 Z2654 52),Z3579⟩,⟨⟨Z689,Z5785,Z689,Z689⟩,⟨(R Z1734 u38 38),Z7182,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u52 Z2870 52),Z3868⟩,⟨⟨(R u82 Z931 82),Z6261,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u37 Z1974 37),(R (R Z7649 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3172,Z5145⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z5457 u112 112),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1378 91),(R (R Z6828 u24 24) u88 88),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2403,Z3326⟩,⟨⟨(R u91 Z557 91),Z5671,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1533,Z7022,Z1533,Z1533⟩,(R u37 Z2703 37),Z3644⟩,⟨⟨Z716,(R Z5852 u112 112),Z716,Z716⟩,⟨(R Z1815 u97 97),Z7254,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2934 121),Z4964⟩,⟨⟨Z985,(R (R Z6464 u24 24) u88 88),Z985,Z985⟩,⟨Z2117,(R (R Z7676 u24 24) u88 88),Z2117,Z2117⟩,Z3202,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27215 ok27215)
