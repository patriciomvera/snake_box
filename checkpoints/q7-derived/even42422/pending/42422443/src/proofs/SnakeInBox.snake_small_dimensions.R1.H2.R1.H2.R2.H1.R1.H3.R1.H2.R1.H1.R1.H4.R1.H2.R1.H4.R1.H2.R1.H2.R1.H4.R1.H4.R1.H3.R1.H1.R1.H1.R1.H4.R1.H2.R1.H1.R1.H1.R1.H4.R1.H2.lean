import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s30204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1008908580776837178) (lf 1433647) (lf 1433647)) (node (lf 184723389923400) (lf 1062947927746248716) (lf 184723389923400) (lf 184723389923400)) (node (lf 132507124990128) (lf 129755660517446) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1155085) (lf 878304192119652376) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 7379481341585722294300) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 990899682174271556) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8255266875) (lf 8117459201921619902512) (lf 8255266875) (lf 8255266875))) (node (node (lf 85231410240267290920763402) (lf 963877534721294388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228243487) (lf 1080987067146305576) (lf 4228243487) (lf 4228243487)) (node (lf 53332690051153) (lf 8191047997842755108872) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002361)) (node (node (lf 10625756950164884652056) (lf 1144037463741677664) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 98531217821735768226848834) (lf 9371972920119112007752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8120770601) (lf 7305793435686459179020) (lf 8120770601) (lf 8120770601)) (lf 3440941))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (node (lf 1564847) (lf 131955623592020) (lf 1564847) (lf 1564847)) (node (lf 1531287651155091538) (lf 16577511494) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056403) (lf 140753327095916) (lf 2056403) (lf 2056403))) (node (node (lf 113261375783046) (lf 900827138327379996) (lf 113261375783046) (lf 113261375783046)) (node (lf 8120705081) (lf 9371954881531346681884) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 999907980940656710) (lf 16846119067) (lf 16846119067)) (node (lf 14020102025499227619436) (lf 9445624786226239815748) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 981886983952621714) (lf 1135014320964337722) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35737953509409) (lf 1116994970222805036) (lf 35737953509409) (lf 35737953509409)) (node (lf 141302345490593) (lf 7305793433487435923464) (lf 141302345490593) (lf 141302345490593)) (lf 141303956250849)) (node (node (lf 123708011454617) (lf 1144052856904466556) (lf 123708011454617) (lf 123708011454617)) (node (lf 4899528713) (lf 1080989269927690336) (lf 4899528713) (lf 4899528713)) (node (lf 1958123) (lf 1071933684510752780) (lf 1958123) (lf 1958123)) (lf 3440955))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 132503030849705) (lf 131956697333860) (lf 132503030849705) (lf 132503030849705)) (node (lf 12618104422856248573974) (lf 17181335680) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114405) (lf 792721500716531744) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403111059) (lf 1035935127282958366) (lf 10403111059) (lf 10403111059)) (node (lf 1414197357364863026) (lf 8486367051903113101342) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 139103322218701) (lf 1112518865097424988) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980549853) (lf 1071965570347958342) (lf 16980549853) (lf 16980549853))) (node (node (lf 990879889489084556) (lf 1026930679290298440) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953460897) (lf 1144050653250650156) (lf 12953460897) (lf 12953460897)) (node (lf 7315693637) (lf 8707863076682223829000) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 1368103) (lf 1116978479159509020) (lf 1368103) (lf 1368103)) (node (lf 1794253) (lf 806221308240166920) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167116) (lf 10335420442) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162439))) (node (node (node (lf 92918464454791) (lf 107214867136570) (lf 92918464454791) (lf 92918464454791)) (node (lf 417827) (lf 8264852999531353325596) (lf 417827) (lf 417827)) (node (lf 16711868617) (lf 999887084515123232) (lf 16711868617) (lf 16711868617)) (node (lf 2023655) (lf 1062937480238071840) (lf 2023655) (lf 2023655))) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16980123829) (lf 131952669982760) (lf 16980123829) (lf 16980123829)) (node (lf 105784551419033653416149022) (lf 8781280757807751200776) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099734106302) (lf 1071986461069115472) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12819095707) (lf 1135023667417153620) (lf 12819095707) (lf 12819095707)) (node (lf 55531042054213) (lf 1080973874617188416) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 140746884644876) (lf 131407143526599) (lf 131407143526599)) (lf 3490073)) (node (node (lf 11879653543) (lf 131952670801960) (lf 11879653543) (lf 11879653543)) (node (lf 1695823) (lf 1153057303420731400) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 11811815472) (lf 132507192058031) (lf 132507192058031)) (lf 3424597)))) (node (node (node (node (lf 90119) (lf 3178861) (lf 90119) (lf 90119)) (node (lf 11142328850567662002214) (lf 1135009370343440442) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430150867) (lf 1112519959240359948) (lf 14430150867) (lf 14430150867)) (node (lf 958547) (lf 14898937936) (lf 958547) (lf 958547))) (node (node (lf 85771571798148) (lf 1008913529116033048) (lf 85771571798148) (lf 85771571798148)) (node (lf 1564823) (lf 9150422815860589019164) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 999906877402497092) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 999895880608383024) (lf 16980598971) (lf 16980598971))) (node (node (lf 85232590957989897410068490) (lf 131954483036212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575599) (lf 8486529186987256873000) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 7305631303900850290696) (lf 53332689952801) (lf 53332689952801)) (lf 141304358969585)) (node (node (lf 123705863954589) (lf 1135032463510175844) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023060679) (lf 1117024662405972040) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 8707745985290935238668) (lf 1925227) (lf 1925227)) (lf 3309873))) (node (node (node (lf 9463472261) (lf 3408249) (lf 9463472261) (lf 9463472261)) (node (lf 16040583343) (lf 1026938372449140822) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 2023504) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056518695862450) (lf 7305793443383040573466) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 1026927927893983260) (lf 10805715085) (lf 10805715085)) (node (lf 12953526453) (lf 1117024659453181980) (lf 12953526453) (lf 12953526453)) (node (lf 51133398294557) (lf 120952453726259) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025498824900700) (lf 1071964470836330564) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 51129237069837) (lf 963877535526600768) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568816) (lf 1135017065582231596) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821409) (lf 8781532959386884407304) (lf 17248821409) (lf 17248821409)) (lf 9482770506747171700960)) (node (node (lf 8265006124671624773784) (lf 131951597060120) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5436416009) (lf 1135039062526099552) (lf 5436416009) (lf 5436416009)) (node (lf 59930565189677) (lf 8781641047976964751372) (lf 59930565189677) (lf 59930565189677)) (lf 3350935))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (node (lf 106114751733905) (lf 1117019161089736806) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038151) (lf 84667764465690) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 8781442900588476366880) (lf 16980549845) (lf 16980549845))) (node (node (lf 1237015) (lf 1135014319085289502) (lf 1237015) (lf 1237015)) (node (lf 12819325083) (lf 8486457123895660675102) (lf 12819325083) (lf 12819325083)) (node (lf 8265136760400524181660) (lf 1112519964743286878) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726687) (lf 8781641079862801956934) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10551816850933027127318) (lf 131954818703432) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 141300197695649) (lf 1080980470479093806) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789637) (lf 9445795890026731372552) (lf 15369789637) (lf 15369789637)) (lf 3227913)) (node (node (lf 11745435815) (lf 86871082631198) (lf 11745435815) (lf 11745435815)) (node (lf 1925327) (lf 12013600776) (lf 1925327) (lf 1925327)) (node (lf 1135037413930598604) (lf 130852219371546) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 117660831580246) (lf 92919001391241) (lf 92919001391241)) (node (lf 1466515) (lf 6862945485923151052828) (lf 1466515) (lf 1466515)) (node (lf 16711950549) (lf 1112496871911751728) (lf 16711950549) (lf 16711950549)) (node (lf 8658034745) (lf 8781641058972081029152) (lf 8658034745) (lf 8658034745))) (node (node (lf 1261038684137005078) (lf 16106676268) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1135012671697354908) (lf 1080962877890134056) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 123710025195735) (lf 96766150443016) (lf 123710025195735) (lf 123710025195735)) (node (lf 2105473) (lf 8781650099156684619868) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104918) (lf 1035945575126450262) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565910645915652) (lf 1135039060378615872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108012517094375590) (lf 8781343810401557757964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244315)) (node (node (lf 11879653513) (lf 109960827043884) (lf 11879653513) (lf 11879653513)) (node (lf 6375989319) (lf 16577036300) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 130853695766576) (lf 140203773452463) (lf 140203773452463)) (lf 3408215)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342701) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040468655) (lf 1008916277358231624) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 12013748250) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 122060555403356) (lf 2056437) (lf 2056437))) (node (node (lf 112160656171140) (lf 1116999920173121560) (lf 112160656171140) (lf 112160656171140)) (node (lf 2023575) (lf 9150485866255372320796) (lf 2023575) (lf 2023575)) (node (lf 14967087323) (lf 1112519962998456388) (lf 14967087323) (lf 14967087323)) (node (lf 16846119099) (lf 8781641067768174051376) (lf 16846119099) (lf 16846119099))) (node (node (lf 120409073885339) (lf 878307492936286266) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 1117024660258488360) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313249) (lf 8707583853505326350344) (lf 70925010313249) (lf 70925010313249)) (lf 141304358904001)) (node (node (lf 123705863954577) (lf 1117019164512288870) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466154191170060422) (lf 1080987070099095636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255299691) (lf 8117459182130410602508) (lf 8255299691) (lf 8255299691)) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622121) (lf 1135024763506229334) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416773) (lf 14899634270) (lf 16443416773) (lf 16443416773)) (node (lf 8121131093) (lf 8781541976481743814682) (lf 8121131093) (lf 8121131093))) (node (node (lf 11879587985) (lf 1135014318951071772) (lf 11879587985) (lf 11879587985)) (node (lf 12953526441) (lf 756691601769955358) (lf 12953526441) (lf 12953526441)) (node (lf 68725987057693) (lf 135804584968272) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599005) (lf 8781641078763290329156) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506840682651) (lf 131954280783936) (lf 121506840682651) (lf 121506840682651)) (node (lf 11806492703664302850080) (lf 1117009263874179116) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15504023779) (lf 8191246156226359771144) (lf 15504023779) (lf 15504023779)) (lf 9482770504547611443392)) (node (node (lf 15369412777) (lf 837755302262030364) (lf 15369412777) (lf 15369412777)) (node (lf 13490495625) (lf 1135039062928752742) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 9445732841830971326476) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3522881))) (node (node (node (lf 13356032135) (lf 107212585435160) (lf 13356032135) (lf 13356032135)) (node (lf 864788446912512144) (lf 138554572406908) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 9076798001593970114710) (lf 1071955127940530202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 8707745996286051516448) (lf 16443416757) (lf 16443416757))) (node (node (lf 10671562903) (lf 900827139132686376) (lf 10671562903) (lf 10671562903)) (node (lf 16845889723) (lf 1080990365010149406) (lf 16845889723) (lf 16845889723)) (node (lf 9298167940976408625308) (lf 5903588682303826657288) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457138711704186634616894) (lf 8781713137456840015942) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10805829787) (lf 1144024264971190339) (lf 10805829787) (lf 10805829787)) (node (lf 581699) (lf 9371846808334429126708) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 96766418878476) (lf 16443547845) (lf 16443547845)) (lf 3195149)) (node (node (lf 15503581351) (lf 1008893187614048286) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398220994) (lf 882803942382665736) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826438324271) (lf 10738073632) (lf 69826438324271) (lf 69826438324271)) (lf 3178833))) (node (node (node (lf 6198790635083801870468) (lf 16107307019) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 516153) (lf 9150341751067296202780) (lf 516153) (lf 516153)) (node (lf 16711852185) (lf 1071955129416925232) (lf 16711852185) (lf 16711852185)) (node (lf 17249018041) (lf 9445732852826087604256) (lf 17249018041) (lf 17249018041))) (node (node (lf 10268893321) (lf 1008913530592428078) (lf 10268893321) (lf 10268893321)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 140202699579551) (lf 120955406614536) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 8781713150650979549278) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 35736342749209) (lf 1144031966183538774) (lf 35736342749209) (lf 35736342749209)) (node (lf 117111747289221) (lf 9371900862525073948744) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913040457) (lf 8117288045344570212364) (lf 6913040457) (lf 6913040457)) (lf 3440927)) (node (node (lf 1523886) (lf 125353990062124) (lf 1523886) (lf 1523886)) (node (lf 16040714439) (lf 891789700019830796) (lf 16040714439) (lf 16040714439)) (node (lf 9372026984762365821102) (lf 120959433146436) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 131404458762415) (lf 1135017066924834888) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995625029) (lf 12013928496) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 129757271130206) (lf 2023651) (lf 2023651))) (node (node (lf 13892968593) (lf 878294296783290396) (lf 13892968593) (lf 13892968593)) (node (lf 3825639449) (lf 8265105201110486532124) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 108863664291910) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607261) (lf 8117459212916736180292) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 837756402579759250) (lf 1008913531397734458) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325151) (lf 9372062974519473537064) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490653) (lf 7305703361494888349704) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751809)) (node (node (lf 123705863938193) (lf 138554572824700) (lf 123705863938193) (lf 123705863938193)) (node (lf 4899528773) (lf 1135039061720793172) (lf 4899528773) (lf 4899528773)) (node (lf 16846266603) (lf 9445624755439914237964) (lf 16846266603) (lf 16846266603)) (lf 3506487))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430824) (lf 131956428898400) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 52232641470535) (lf 15838666860) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566517) (lf 8781641055673546145818) (lf 8389566517) (lf 8389566517))) (node (node (lf 97317584773257) (lf 954870333990141982) (lf 97317584773257) (lf 97317584773257)) (node (lf 16711622825) (lf 1035914782559272990) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441861148) (lf 135805658841168) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249050861) (lf 8781713136357328388164) (lf 17249050861) (lf 17249050861))) (node (node (lf 10805813389) (lf 1144021520621748288) (lf 10805813389) (lf 10805813389)) (node (lf 106115691323553) (lf 136355548954668) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 8191345235418162102280) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 15302295720) (lf 1008892088102420508) (lf 15302295720) (lf 15302295720)) (node (lf 876635) (lf 1144052859924365436) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 87971265249306) (lf 139104127639781) (lf 139104127639781)) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 107212988088350) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1080969475564830864) (lf 1080973871932833816) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14430150809) (lf 1112497970349654048) (lf 14430150809) (lf 14430150809)) (node (lf 974951) (lf 8707755003485306273824) (lf 974951) (lf 974951))) (node (node (lf 14429642899) (lf 1035935127954047016) (lf 14429642899) (lf 14429642899)) (node (lf 12550840477) (lf 1135039058096914462) (lf 12550840477) (lf 12550840477)) (node (lf 69825498701855) (lf 630578719991365640) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887615) (lf 1062970465587003472) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12819112095) (lf 1026937276360065108) (lf 12819112095) (lf 12819112095)) (node (lf 1630403) (lf 1080987068354265146) (lf 1630403) (lf 1630403)) (node (lf 6913024071) (lf 120955675049996) (lf 6913024071) (lf 6913024071)) (lf 3326221)) (node (node (lf 26940786663433) (lf 1144001176435408926) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611405) (lf 135798813491208) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538449985582) (lf 130852622024736) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3293521))) (node (node (node (lf 7379454317793767399558) (lf 138551552508028) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1564857) (lf 131951864676380) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 1112497972765573188) (lf 16711753881) (lf 16711753881)) (node (lf 8389615723) (lf 8117450194722365145136) (lf 8389615723) (lf 8389615723))) (node (node (lf 12416393353) (lf 1135014320159031342) (lf 12416393353) (lf 12416393353)) (node (lf 8523358271) (lf 1080973873006575656) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 140746616209416) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590849)) (node (node (lf 53328528777241) (lf 131956428505155) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912811049) (lf 7305703363693911605260) (lf 6912811049) (lf 6912811049)) (lf 3277089)) (node (node (lf 15704998062) (lf 139647641436204) (lf 15704998062) (lf 15704998062)) (node (lf 1958095) (lf 990890333708189708) (lf 1958095) (lf 1958095)) (node (lf 141303419363505) (lf 140750642741316) (lf 141303419363505) (lf 141303419363505)) (lf 3162463))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 90117) (lf 90117)) (node (lf 61026184060967) (lf 1026922979286351930) (lf 61026184060967) (lf 61026184060967)) (node (lf 184724396580942) (lf 1112518859728715788) (lf 184724396580942) (lf 184724396580942)) (node (lf 140753663541424) (lf 130855172161606) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1206980094170578948) (lf 878307490654584856) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466535) (lf 1080959578549895196) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 1112510067393658948) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114833147) (lf 8191246178216592326704) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590831888008332066826) (lf 1008913530995081268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341871) (lf 9150593959243499175976) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329693) (lf 8707556831907562078216) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002353)) (node (node (lf 10625756967207516225564) (lf 1035953271707844708) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98530627489893313900199942) (lf 1080990367828721736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1621351947657871400) (lf 882782498147827724) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3440943))) (node (node (node (lf 872488965) (lf 3539315) (lf 872488965) (lf 872488965)) (node (lf 16040583343) (lf 1117009265485086804) (lf 16040583343) (lf 16040583343)) (node (lf 1531287650685304900) (lf 655411) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056371) (lf 140753461313646) (lf 2056371) (lf 2056371))) (node (node (lf 113261375897744) (lf 954870333855924252) (lf 113261375897744) (lf 113261375897744)) (node (lf 3825541145) (lf 1080989265364287516) (lf 3825541145) (lf 3825541145)) (node (lf 9224371956933029675162) (lf 1112519963132674118) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 990899676335702084) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 1144021520219095098) (lf 1286173) (lf 1286173)) (node (lf 70922862534705) (lf 1144016568389681196) (lf 70922862534705) (lf 70922862534705)) (node (lf 17248821469) (lf 882780299124572168) (lf 17248821469) (lf 17248821469)) (lf 141303956250817)) (node (node (lf 123708011454609) (lf 702645114417414168) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416069) (lf 1080990369439334496) (lf 5436416069) (lf 5436416069)) (node (lf 1925347) (lf 1152998479011381260) (lf 1925347) (lf 1925347)) (lf 3473723))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783057) (lf 1117018061578109028) (lf 106114751783057) (lf 106114751783057)) (node (lf 14967038163) (lf 17181892736) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 8117360113933724549152) (lf 16712114389) (lf 16712114389))) (node (node (lf 14161207443) (lf 131951999082526) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 8486403080700132130846) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218653) (lf 1112519964609069148) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980484317) (lf 1153030364848586822) (lf 16980484317) (lf 16980484317))) (node (node (lf 1302559) (lf 1035937878545055816) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 1080966176827719726) (lf 17248559281) (lf 17248559281)) (node (lf 7852564549) (lf 8781650052977196253192) (lf 7852564549) (lf 7852564549)) (lf 3383707)) (node (node (lf 3154452519) (lf 1134992877669023772) (lf 3154452519) (lf 3154452519)) (node (lf 1925325) (lf 630578722608611336) (lf 1925325) (lf 1925325)) (node (lf 1135039063399416036) (lf 120956614574106) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3211591))) (node (node (node (lf 92919001325703) (lf 107215269789760) (lf 92919001325703) (lf 92919001325703)) (node (lf 417811) (lf 9371657643955939688476) (lf 417811) (lf 417811)) (node (lf 14430052505) (lf 999897534305124384) (lf 14430052505) (lf 14430052505)) (node (lf 2023639) (lf 1071944679627030560) (lf 2023639) (lf 2023639))) (node (node (lf 1253401) (lf 109964249595948) (lf 1253401) (lf 1253401)) (node (lf 16980123805) (lf 1134999473395957800) (lf 16980123805) (lf 16980123805)) (node (lf 105785658228184424664121374) (lf 9445363544462503018504) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099733975230) (lf 1153051255569743952) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14966579355) (lf 1144030866671910996) (lf 14966579355) (lf 14966579355)) (node (lf 11953940565910847266882) (lf 9371846814931498893376) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 131407143297191) (lf 7305604284502109274124) (lf 131407143297191) (lf 131407143297191)) (lf 3522841)) (node (node (lf 11342766217) (lf 1116985076229275688) (lf 11342766217) (lf 11342766217)) (node (lf 5436465223) (lf 9395658764) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735727) (lf 120958090969136) (lf 140203907735727) (lf 140203907735727)) (lf 3490133)))) (node (node (node (node (lf 155655) (lf 3195245) (lf 155655) (lf 155655)) (node (lf 11879702695) (lf 1035933477075992640) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1153019920293822476) (lf 14698586323) (lf 14698586323)) (node (lf 1007699) (lf 15838576720) (lf 1007699) (lf 1007699))) (node (node (lf 918820095555379332) (lf 1026927927625547800) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 2023615) (lf 1080969474154692636) (lf 2023615) (lf 2023615)) (node (lf 6241869851) (lf 1112511166905303108) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 1062946276331094064) (lf 17114816747) (lf 17114816747))) (node (node (lf 87421711769747) (lf 1116999922052169780) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575583) (lf 9150611973642008690728) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329633) (lf 720650712538939400) (lf 70925010329633) (lf 70925010329633)) (lf 141304358969569)) (node (node (lf 88521357598865) (lf 1144039662764933220) (lf 88521357598865) (lf 88521357598865)) (node (lf 8486466157489772093634) (lf 1135039060915486792) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 8781532961585907662860) (lf 7449976939) (lf 7449976939)) (lf 3375413))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 1450033) (lf 1035945571703898198) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 14764703795) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 8117450182627737239578) (lf 2007157) (lf 2007157))) (node (node (lf 11879456909) (lf 1035935127148740636) (lf 11879456909) (lf 11879456909)) (node (lf 12416622761) (lf 1135039057962696732) (lf 12416622761) (lf 12416622761)) (node (lf 68725718605853) (lf 120958292295760) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224768237) (lf 1153029265336959044) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51129505521677) (lf 1008913531800387648) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 1144024264971190316) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564941984) (lf 9445615746041636225032) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482770506747171700928)) (node (node (lf 8265006124671624773776) (lf 756690508969213980) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13490512069) (lf 1144046261780856928) (lf 13490512069) (lf 13490512069)) (node (lf 68726792478765) (lf 9445723834631716569100) (lf 68726792478765) (lf 68726792478765)) (lf 3375425))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 1135033559599251558) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967038103) (lf 98416626106394) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 7305793446681575456800) (lf 16980549813) (lf 16980549813))) (node (node (lf 2080579607) (lf 1144021518340046878) (lf 2080579607) (lf 2080579607)) (node (lf 1532059) (lf 1080980469405351966) (lf 1532059) (lf 1532059)) (node (lf 9298167940976811344028) (lf 1153057309192093790) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726655) (lf 9445723866517553774662) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 86441664369572614550798358) (lf 1117002671837872200) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 141300197630113) (lf 1080987067548958766) (lf 141300197630113) (lf 141300197630113)) (node (lf 134706081079493) (lf 9445804897225986129928) (lf 134706081079493) (lf 134706081079493)) (lf 3260681)) (node (node (lf 11342766215) (lf 837756401773658142) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 9127780360) (lf 1794243) (lf 1794243)) (node (lf 1135039063399366860) (lf 96767761055776) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 123158389719136) (lf 110511187435657) (lf 110511187435657)) (node (lf 1387172460663054386) (lf 7379454319987958022172) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 15101239449) (lf 891811144321777712) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710259515448) (lf 9445723845626832846880) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1261038683667218440) (lf 136352529055788) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138551351525532) (lf 1080966176425066536) (lf 138551351525532) (lf 138551351525532)) (node (lf 140202833862871) (lf 107761266884616) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841401) (lf 9445732885811436437596) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1318945) (lf 131955758227542) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 1144046259633373248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 6493974566855176880140) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277083)) (node (node (lf 12416524425) (lf 116557896908844) (lf 12416524425) (lf 12416524425)) (node (lf 7449731143) (lf 882803942651101196) (lf 7449731143) (lf 7449731143)) (node (lf 140203773255855) (lf 140749300564016) (lf 140203773255855) (lf 140203773255855)) (lf 3424599)))) (node (node (node (node (lf 1106053) (lf 3162479) (lf 1106053) (lf 1106053)) (node (lf 11879702695) (lf 1035937875122503752) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 16577151002) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 129757136912476) (lf 2007267) (lf 2007267))) (node (node (lf 11745239175) (lf 1135014318682636312) (lf 11745239175) (lf 11745239175)) (node (lf 9076653869361316282518) (lf 9298059818845317169180) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14832853203) (lf 1153029268759904324) (lf 14832853203) (lf 14832853203)) (node (lf 9372081034554964132026) (lf 8781650074967428808752) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 102815008776339) (lf 900827140340645946) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1135039058768003112) (lf 17114325179) (lf 17114325179)) (node (lf 70925010214945) (lf 8781370829800298774536) (lf 70925010214945) (lf 70925010214945)) (lf 141304358772929)) (node (node (lf 123708011454623) (lf 1135033563021803622) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466157489704943750) (lf 1080989269122383956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355992209000642732130) (lf 8191246158425383026700) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3359031))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (node (lf 35737416605737) (lf 1144031962760986710) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206597) (lf 16577708126) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131061) (lf 9445624763136495632410) (lf 8121131061) (lf 8121131061))) (node (node (lf 88520417976457) (lf 1144021518205829148) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953526425) (lf 8486258965512056012830) (lf 12953526425) (lf 12953526425)) (node (lf 68725718556701) (lf 129754385449040) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 9445723865418042146884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361549) (lf 131954483134528) (lf 10537361549) (lf 10537361549)) (node (lf 12953575601) (lf 1144030862041055276) (lf 12953575601) (lf 12953575601)) (node (lf 15772459235) (lf 8707754990291166740488) (lf 15772459235) (lf 15772459235)) (lf 9482761497348356702400)) (node (node (lf 15369314437) (lf 864776900026302492) (lf 15369314437) (lf 15369314437)) (node (lf 110514207752328) (lf 1144046262183510118) (lf 110514207752328) (lf 110514207752328)) (node (lf 1639378441399517228) (lf 8781713105571002810380) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3547567))) (node (node (node (lf 1122313) (lf 85771570872331) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880040) (lf 139654084034686) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15101255893) (lf 1112519960179884058) (lf 15101255893) (lf 15101255893)) (node (lf 9298276040562678857908) (lf 8781532972581023940640) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893319) (lf 954870334661230632) (lf 10268893319) (lf 10268893319)) (node (lf 12953542837) (lf 9150620975343705309214) (lf 12953542837) (lf 12953542837)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (node (lf 141304358985967) (lf 9445795924111591833670) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 105014166282395) (lf 1144024269602144328) (lf 105014166282395) (lf 105014166282395)) (node (lf 680003) (lf 1080987067951611956) (lf 680003) (lf 680003)) (node (lf 1099008066820260036) (lf 107761535320076) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244301)) (node (node (lf 15503515783) (lf 1035914785378320414) (lf 15503515783) (lf 15503515783)) (node (lf 14832738501) (lf 1112496869227397128) (lf 14832738501) (lf 14832738501)) (node (lf 69826438291503) (lf 120957017227296) (lf 69826438291503) (lf 69826438291503)) (lf 3211601))) (node (node (node (lf 7379382255801213173892) (lf 16107307075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 516119) (lf 9297915703657241051164) (lf 516119) (lf 516119)) (node (lf 16711950537) (lf 1112519961656279088) (lf 16711950537) (lf 16711950537)) (node (lf 1153058410315284664) (lf 8781713116566119088160) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715631349897) (lf 1026927929101942830) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592315) (lf 9371810772940340330536) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 122054918258696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023808577) (lf 9445795937305731367006) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 53328528793625) (lf 1026943873429831776) (lf 53328528793625) (lf 53328528793625)) (node (lf 8412670172896167502018) (lf 1080981571735568456) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040425) (lf 8191075021639542636556) (lf 6913040425) (lf 6913040425)) (lf 3490079)) (node (node (lf 1917102) (lf 16107307052) (lf 1917102) (lf 1917102)) (node (lf 1695943) (lf 1112497969007476748) (lf 1695943) (lf 1695943)) (node (lf 9372022478413690945710) (lf 122058944790596) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3195229)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 1144024266179592264) (lf 16040468655) (lf 16040468655)) (node (lf 64327672045637) (lf 13154803780) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023635) (lf 130856782774366) (lf 2023635) (lf 2023635))) (node (node (lf 13892968607) (lf 878300893853155356) (lf 13892968607) (lf 13892968607)) (node (lf 8120639541) (lf 1080981568782778396) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 135802974240838) (lf 16846151899) (lf 16846151899)) (node (lf 68727732019293) (lf 8191246189211708604484) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 981871590655615122) (lf 1026927929907249210) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1581121) (lf 9372080988917983051816) (lf 1581121) (lf 1581121)) (node (lf 123710025212065) (lf 792708306576998408) (lf 123710025212065) (lf 123710025212065)) (lf 141304224686305)) (node (node (lf 123708011454621) (lf 139654084452478) (lf 123708011454621) (lf 123708011454621)) (node (lf 40136939708425) (lf 1144046260975550548) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941739) (lf 990868890010124300) (lf 1941739) (lf 1941739)) (lf 3522871))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 1369129474381414440) (lf 1117015862554853472) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 52232641372183) (lf 16577822828) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 9445723842328297963546) (lf 7852564565) (lf 7852564565))) (node (node (lf 792721505079361672) (lf 963877533244899358) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 16711622809) (lf 131951998894110) (lf 16711622809) (lf 16711622809)) (node (lf 12839492372788973043740) (lf 140749501890640) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050845) (lf 990900775847329862) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506840682637) (lf 954873085252239432) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197744801) (lf 138554572242988) (lf 141300197744801) (lf 141300197744801)) (node (lf 6778806341) (lf 8707854069482969071624) (lf 6778806341) (lf 6778806341)) (lf 3318163)) (node (node (lf 15302197380) (lf 1026906486611935260) (lf 15302197380) (lf 15302197380)) (node (lf 12175328519692063621130) (lf 135800021213210) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 96767358402586) (lf 139104396091621) (lf 139104396091621)) (lf 3260741))) (node (node (node (lf 9740205152083657170950) (lf 107213659177000) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1466419) (lf 9371846792941266337816) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 87966299349024) (lf 15101255881) (lf 15101255881)) (node (lf 974935) (lf 8781541979780278698016) (lf 974935) (lf 974935))) (node (node (lf 10671546503) (lf 131954482937896) (lf 10671546503) (lf 10671546503)) (node (lf 16980074677) (lf 1144046257351671838) (lf 16980074677) (lf 16980074677)) (node (lf 69825364451415) (lf 8117197971152999383048) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358756543) (lf 1071977664975962192) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 14966595743) (lf 1035944475614822484) (lf 14966595743) (lf 14966595743)) (node (lf 1728707) (lf 1080990366889197626) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 122055186694156) (lf 7449927751) (lf 7449927751)) (lf 3375385)) (node (node (lf 3825606697) (lf 92368640770088) (lf 3825606697) (lf 3825606697)) (node (lf 14832738445) (lf 1112510063367127048) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538181550126) (lf 140748226822176) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3342673))) (node (node (node (lf 7379454317793767399556) (lf 139651064135806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1515687) (lf 1116978477548273692) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 107764152664132) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615707) (lf 8191237171017337569328) (lf 8389615707) (lf 8389615707))) (node (node (lf 828750302635278472) (lf 878307492533633076) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228341807) (lf 9150485872852442087464) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 5903651732698609958920) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889394241)) (node (node (lf 53330676293661) (lf 131956429316192) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670172895966150788) (lf 8486529204579442917448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121000009) (lf 792710505600253964) (lf 8121000009) (lf 8121000009)) (lf 3326241)) (node (node (lf 59926672416781) (lf 131953476108340) (lf 59926672416781) (lf 59926672416781)) (node (lf 53331750412361) (lf 1112510063635562508) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347121) (lf 13288210502) (lf 141303419347121) (lf 141303419347121)) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3309929) (lf 155653) (lf 155653)) (node (lf 61027123601455) (lf 1035930178541109306) (lf 61027123601455) (lf 61027123601455)) (node (lf 184724396580936) (lf 1071933684510515212) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753663525040) (lf 140750776959046) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1206988890263601156) (lf 900827138058944536) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466519) (lf 9150368772665060474908) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 999906875724562483) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599019) (lf 8781541988576371720240) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957989897477251082) (lf 1026927929504596020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8523341855) (lf 9298167911833444024360) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051105) (lf 6493974564656153624584) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002337)) (node (node (lf 10625756967207516209176) (lf 131956697751652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 98531217785703672605851654) (lf 9150620998433449492552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843396739112) (lf 8117450174931155845132) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3457327))) (node (node (node (lf 4630585349) (lf 3252619) (lf 4630585349) (lf 4630585349)) (node (lf 1958063) (lf 1135023663994601556) (lf 1958063) (lf 1958063)) (node (lf 1531287651155091524) (lf 1466448) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1859795) (lf 8117360110635189665818) (lf 1859795) (lf 1859795))) (node (node (lf 113261375897734) (lf 963877533110681628) (lf 113261375897734) (lf 113261375897734)) (node (lf 8120639529) (lf 1080990364875931676) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1153030368271532102) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 999906875724660804) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 18143888236557) (lf 900827140743299136) (lf 18143888236557) (lf 18143888236557)) (node (lf 70922862469153) (lf 963880277192015916) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101304993) (lf 8117450172732132589576) (lf 15101304993) (lf 15101304993)) (lf 141303956119745)) (node (node (lf 7084274890716363292816) (lf 864774701003046936) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 44535120437257) (lf 9298194964217533874272) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056427) (lf 8191345237617185357836) (lf 2056427) (lf 2056427)) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607919) (lf 1135032460087623780) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134471) (lf 720660606197432346) (lf 14430134471) (lf 14430134471)) (node (lf 16712114357) (lf 8191147090228696973344) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 131954482855966) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462682) (lf 1080973872335487006) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 139103053717661) (lf 1153057309057876060) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 8191345269503022563398) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 34636831121435) (lf 131954817695755) (lf 34636831121435) (lf 34636831121435)) (node (lf 17248559265) (lf 8412616113201252728878) (lf 17248559265) (lf 17248559265)) (node (lf 130307497681093) (lf 9445732839631948070920) (lf 130307497681093) (lf 130307497681093)) (lf 3178761)) (node (node (lf 6912548903) (lf 1144000076923781148) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 1112466082901360648) (lf 1695939) (lf 1695939)) (node (lf 1080994218402152652) (lf 122056126218266) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3227975))) (node (node (node (lf 84122371432581) (lf 109964250185800) (lf 84122371432581) (lf 84122371432581)) (node (lf 1482931) (lf 756690502258327580) (lf 1482931) (lf 1482931)) (node (lf 16711868569) (lf 1112511164489383968) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 8191345248612301635616) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 126456924258348) (lf 18143619768329) (lf 18143619768329)) (node (lf 16980025501) (lf 1144006672784916520) (lf 16980025501) (lf 16980025501)) (node (lf 105785658228184424395685918) (lf 84671522357256) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445881518900173848766) (lf 1153052355081388112) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14966579351) (lf 1008923977362178134) (lf 14966579351) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 1080987068756918336) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720846534) (lf 8117261023746805940236) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3162395)) (node (node (lf 97318121824393) (lf 1134999474738790440) (lf 97318121824393) (lf 97318121824393)) (node (lf 6376005711) (lf 12013633548) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 122057602613296) (lf 131407411994799) (lf 131407411994799)) (lf 3539285)))) (node (node (node (node (lf 548871) (lf 3244397) (lf 548871) (lf 548871)) (node (lf 12819243183) (lf 131954281414720) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 1153057303689166860) (lf 14295916691) (lf 14295916691)) (node (lf 111830139851395718072385586) (lf 15972810832) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 112159850864772) (lf 1035935126880305176) (lf 112159850864772) (lf 112159850864772)) (node (lf 1368215) (lf 8486403079600620503068) (lf 1368215) (lf 1368215)) (node (lf 8255168603) (lf 1071964470836232243) (lf 8255168603) (lf 8255168603)) (node (lf 17114816731) (lf 1071953475720052784) (lf 17114816731) (lf 17114816731))) (node (node (lf 102815008792731) (lf 1135014320561684532) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114341567) (lf 1080990365681238056) (lf 17114341567) (lf 17114341567)) (node (lf 70925010313297) (lf 8117288043145546956808) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969537)) (node (node (lf 106113677910169) (lf 131956831207435) (lf 106113677910169) (lf 106113677910169)) (node (lf 7896134315035445444742) (lf 1144046260170244168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 9445615748240659480588) (lf 8255283307) (lf 8255283307)) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 26941189365801) (lf 131955757809750) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 14765416540) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 8191237158922709663770) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715081) (lf 131954482839580) (lf 10805715081) (lf 10805715081)) (node (lf 12416622745) (lf 1144046257217454108) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057749) (lf 135804450734160) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050875) (lf 8191345268403510935620) (lf 17249050875) (lf 17249050875))) (node (node (lf 1279072873855819802) (lf 1026927930309902400) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 11806492703664705503264) (lf 963886874261880876) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 6913040483) (lf 891787498379329544) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171569856)) (node (node (lf 8265006124671624741008) (lf 85771571003420) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 110514274869385) (lf 9150621013826612281444) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429613) (lf 8707863078881247084556) (lf 68726792429613) (lf 68726792429613)) (lf 3408193))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 132503030800529) (lf 1144040758854008934) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430036119) (lf 135800021450778) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 8117450185926272122912) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 107213658357800) (lf 5838675991) (lf 5838675991)) (node (lf 2056379) (lf 8486511167091189219358) (lf 2056379) (lf 2056379)) (node (lf 9298167940976811278492) (lf 76974940848136) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 69826438225983) (lf 8781650087062056714310) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10551960982613844549654) (lf 1135017070347386952) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 9445602264933327044768) (lf 1135039059170656302) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16443613413) (lf 84671790792716) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 15503532199) (lf 900806796556959774) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 16577003528) (lf 1925315) (lf 1925315)) (node (lf 1957999) (lf 107762877497376) (lf 1957999) (lf 1957999)) (lf 3244363))) (node (node (node (lf 110512261177481) (lf 125357412974692) (lf 110512261177481) (lf 110512261177481)) (node (lf 1515701) (lf 8486258964412544385052) (lf 1515701) (lf 1515701)) (node (lf 16711852233) (lf 1112497971423395888) (lf 16711852233) (lf 16711852233)) (node (lf 17249018101) (lf 8707863089876363362336) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330428900450345598984) (lf 878307492130979886) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138550948823196) (lf 8265006128515753967656) (lf 138550948823196) (lf 138550948823196)) (node (lf 140202833862815) (lf 108860778528776) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841377) (lf 8781713149551467921500) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 18144022470681) (lf 1117010368419266646) (lf 18144022470681) (lf 18144022470681)) (node (lf 125908377215173) (lf 1080980472223924296) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 7231844329804901122060) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490077)) (node (node (lf 101716705222793) (lf 117657408553004) (lf 101716705222793) (lf 101716705222793)) (node (lf 7449862223) (lf 1112496869495832588) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 108864805060676) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3490135)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 131403519221927) (lf 131954818285640) (lf 131403519221927) (lf 131403519221927)) (node (lf 8043744303020015894674) (lf 12013797408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 130856648556636) (lf 2007251) (lf 2007251))) (node (node (lf 11745353873) (lf 1144021517937393688) (lf 11745353873) (lf 11745353873)) (node (lf 4362543157) (lf 9371846795140289593372) (lf 4362543157) (lf 4362543157)) (node (lf 16846135515) (lf 1153057307447263300) (lf 16846135515) (lf 16846135515)) (node (lf 2072701) (lf 9445732861622180626480) (lf 2072701) (lf 2072701))) (node (node (lf 120407194820755) (lf 954870335869190202) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819226783) (lf 1144046258022760488) (lf 12819226783) (lf 12819226783)) (node (lf 12987084341976450695200) (lf 9445453616455050592264) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224751857)) (node (node (lf 106113677893785) (lf 1144040762276560998) (lf 106113677893785) (lf 106113677893785)) (node (lf 1646665) (lf 1080990368634028116) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707754992490189996044) (lf 16040960235) (lf 16040960235)) (lf 3408183))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1369121227842879528) (lf 1026943870007279712) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1098999269653364932) (lf 15838576691) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566565) (lf 999883785980477466) (lf 8389566565) (lf 8389566565))) (node (node (lf 97316510998665) (lf 878307491057238046) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711688377) (lf 1080956280149180446) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861204) (lf 135805524607056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17249050869) (lf 8781650085962545086532) (lf 17249050869) (lf 17249050869))) (node (node (lf 121506572230797) (lf 1116999922857476160) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575585) (lf 1117010363385823276) (lf 12953575585) (lf 12953575585)) (node (lf 15772475619) (lf 8781541966586139164680) (lf 15772475619) (lf 15772475619)) (lf 3162371)) (node (node (lf 15369412741) (lf 900805697045331996) (lf 15369412741) (lf 15369412741)) (node (lf 745551) (lf 1135043461646352504) (lf 745551) (lf 745551)) (node (lf 1639378441399468076) (lf 9445795892225754628108) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3178821))) (node (node (node (lf 40134926082057) (lf 85771571191836) (lf 40134926082057) (lf 40134926082057)) (node (lf 1080961229026295952) (lf 1135043455203901560) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430150857) (lf 882803943993278496) (lf 14430150857) (lf 14430150857)) (node (lf 991351) (lf 9445615759235775758368) (lf 991351) (lf 991351))) (node (node (lf 14429659287) (lf 1008913530189774888) (lf 14429659287) (lf 14429659287)) (node (lf 12953542813) (lf 9298194927933650157598) (lf 12953542813) (lf 12953542813)) (node (lf 69825498701911) (lf 7231754255613330292744) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985951) (lf 9445804931310846591046) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122606352326811) (lf 963886881576763476) (lf 122606352326811) (lf 122606352326811)) (node (lf 811075) (lf 9371846811632964010042) (lf 811075) (lf 811075)) (node (lf 1892455) (lf 108861046964236) (lf 1892455) (lf 1892455)) (lf 3260685)) (node (node (lf 1035923583082487942) (lf 1116979578671136798) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906480325) (lf 891811141637423112) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538450182222) (lf 122056528871456) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3244369))) (node (node (node (lf 7379454313395251101828) (lf 16107724944) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93696104730989123072213014) (lf 9371702679952213475356) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 891820483057057843) (lf 15101141145) (lf 15101141145)) (node (lf 2056315) (lf 7305793455477668479024) (lf 2056315) (lf 2056315))) (node (node (lf 10805780617) (lf 131954482987054) (lf 10805780617) (lf 10805780617)) (node (lf 4362592303) (lf 8412616109902717845544) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 129751499767816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023611969) (lf 9445804944504986124382) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 53330676293663) (lf 1035951072684589152) (lf 53330676293663) (lf 53330676293663)) (node (lf 7822338331541218279556) (lf 9371909869724328706120) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121016393) (lf 8781370831999322030092) (lf 8121016393) (lf 8121016393)) (lf 3178785)) (node (node (lf 15704998062) (lf 136349106503724) (lf 15704998062) (lf 15704998062)) (node (lf 16040845519) (lf 98415686582284) (lf 16040845519) (lf 16040845519)) (node (lf 141303419363565) (lf 129755526299716) (lf 141303419363565) (lf 141303419363565)) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (node (lf 1433767) (lf 1008922874427998292) (lf 1433767) (lf 1433767)) (node (lf 12544308438262509879364) (lf 16577495108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023603) (lf 140752387571806) (lf 2023603) (lf 2023603))) (node (node (lf 95668115996806) (lf 878304192388087836) (lf 95668115996806) (lf 95668115996806)) (node (lf 4362543145) (lf 9371909845535072895004) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 990900781685899334) (lf 14967070875) (lf 14967070875)) (node (lf 70926889492573) (lf 8707755023276515573828) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 981886983952629915) (lf 131954483085370) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738356162593) (lf 954865381221548076) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821471) (lf 8117360100739585015816) (lf 17248821471) (lf 17248821471)) (lf 141304224686273)) (node (node (lf 106113677861009) (lf 1135043458626453624) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436416071) (lf 1080987070233313366) (lf 5436416071) (lf 5436416071)) (node (lf 16040943843) (lf 999876089399083020) (lf 16040943843) (lf 16040943843)) (lf 3359035))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (node (lf 106114751783081) (lf 1135030261064368224) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248672278) (lf 15973376110) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 8781713113267584204826) (lf 7852433461) (lf 7852433461))) (node (node (lf 1204243) (lf 1008913529518686238) (lf 1204243) (lf 1204243)) (node (lf 9150449853405299277976) (lf 1116979577059901470) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441811996) (lf 140754065293392) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 999907975236288582) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832378013) (lf 963880284506996808) (lf 14832378013) (lf 14832378013)) (node (lf 12953526449) (lf 139654083887148) (lf 12953526449) (lf 12953526449)) (node (lf 59930162520133) (lf 8781641045777941495816) (lf 59930162520133) (lf 59930162520133)) (lf 3416479)) (node (node (lf 125356406538372) (lf 1035913685866692636) (lf 125356406538372) (lf 125356406538372)) (node (lf 1695949) (lf 16576544819) (lf 1695949) (lf 1695949)) (node (lf 132507057823949) (lf 107762474844186) (lf 132507057823949) (lf 132507057823949)) (lf 3293509))) (node (node (node (lf 9740205152083657170948) (lf 13087408172) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 434227) (lf 1080987066072563736) (lf 434227) (lf 434227)) (node (lf 16711950551) (lf 135800424103968) (lf 16711950551) (lf 16711950551)) (node (lf 2040055) (lf 990879885126402080) (lf 2040055) (lf 2040055))) (node (node (lf 14429708439) (lf 1116999921246863400) (lf 14429708439) (lf 14429708439)) (node (lf 16980074653) (lf 837761893560320040) (lf 16980074653) (lf 16980074653)) (node (lf 69825364418591) (lf 8190984947447971807240) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 1062971565098647632) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365609119) (lf 131955624009812) (lf 122608365609119) (lf 122608365609119)) (node (lf 1859779) (lf 1117024661466447930) (lf 1859779) (lf 1859779)) (node (lf 7449927719) (lf 129751768203276) (lf 7449927719) (lf 7449927719)) (lf 3408153)) (node (node (lf 3288670217) (lf 963862688898400296) (lf 3288670217) (lf 3288670217)) (node (lf 15906480269) (lf 1071955126732570632) (lf 15906480269) (lf 15906480269)) (node (lf 132507192090799) (lf 107763951239216) (lf 132507192090799) (lf 132507192090799)) (lf 3375445))) (node (node (node (lf 106507) (lf 878287699444989976) (lf 106507) (lf 106507)) (node (lf 1515671) (lf 1134992876326191132) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 135802840023108) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615675) (lf 8781532981377116962864) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 900827139937992756) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 9371846801737359360040) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 7231817306008113594376) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926620958785)) (node (node (lf 53330676293657) (lf 1117015865977405536) (lf 53330676293657) (lf 53330676293657)) (node (lf 1630279) (lf 1080989268317077576) (lf 1630279) (lf 1630279)) (node (lf 8120999977) (lf 8117360102938608271372) (lf 8120999977) (lf 8120999977)) (lf 3457321)) (node (node (lf 164933992316973) (lf 900822189719748666) (lf 164933992316973) (lf 164933992316973)) (node (lf 1513262256791076936) (lf 999897532962947084) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140753663541484) (lf 120959567364166) (lf 140753663541484) (lf 140753663541484)) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 548869) (lf 548869)) (node (lf 1360121175547961382) (lf 1116994971833925690) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 5839167571) (lf 1071955127001006092) (lf 5839167571) (lf 5839167571)) (node (lf 1007733) (lf 14764703824) (lf 1007733) (lf 1007733))) (node (node (lf 1206988891270258698) (lf 954870333587488792) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1564839) (lf 1080966175619760156) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 999906881429028932) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 990888681219424304) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 1035935128759353396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953575611) (lf 9371954888128416448552) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329681) (lf 7231844327605877866504) (lf 70925010329681) (lf 70925010329681)) (lf 141304359002305)) (node (node (lf 88521357631633) (lf 1117018065000661092) (lf 88521357631633) (lf 88521357631633)) (node (lf 127007486189767) (lf 9371981927318366765128) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843262521384) (lf 8191237151226128269324) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 1008923973939626070) (lf 16040452263) (lf 16040452263)) (node (lf 14832804051) (lf 974928) (lf 14832804051) (lf 14832804051)) (node (lf 1859763) (lf 8781442897289941483546) (lf 1859763) (lf 1859763))) (node (node (lf 9731940489) (lf 1008913529384468508) (lf 9731940489) (lf 9731940489)) (node (lf 8120639513) (lf 9150620974244193681436) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 1153057307581481030) (lf 68725718605909) (lf 68725718605909)) (node (lf 14020088513050675347548) (lf 1062957271447371844) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129505521691) (lf 954870336271843392) (lf 51129505521691) (lf 51129505521691)) (node (lf 11806208975238511067168) (lf 131954817695788) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 141302345474209) (lf 8191237149027105013768) (lf 141302345474209) (lf 141302345474209)) (lf 141303419248833)) (node (node (lf 8264866511433774596240) (lf 1008889889079164952) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 4899512329) (lf 1117024664016584800) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 8707854071681992327180) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 132503030849681) (lf 131956831551590) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134423) (lf 882803943590625306) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 8707655924293503942688) (lf 16980549861) (lf 16980549861))) (node (node (lf 945853788618670227) (lf 1116999920575774750) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564859) (lf 9371846796239801221150) (lf 1564859) (lf 1564859)) (node (lf 9298167940976811344076) (lf 1071978764487606323) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 8707854103567829532742) (lf 2089087) (lf 2089087))) (node (node (lf 52229017165851) (lf 131954817695811) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115288670369) (lf 9371846805035894243374) (lf 106115288670369) (lf 106115288670369)) (node (lf 15906676963) (lf 8781713103371979554824) (lf 15906676963) (lf 15906676963)) (lf 3211529)) (node (node (lf 6912598055) (lf 756691608480841758) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 9127223304) (lf 1794255) (lf 1794255)) (node (lf 1135039063399416012) (lf 129752707727386) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293511))) (node (node (node (lf 110511187370117) (lf 116561319952468) (lf 110511187370117) (lf 110511187370117)) (node (lf 1532083) (lf 6420223628153316507676) (lf 1532083) (lf 1532083)) (node (lf 15101239497) (lf 1112518861070893088) (lf 15101239497) (lf 15101239497)) (node (lf 8658034805) (lf 8707854082677108604960) (lf 8658034805) (lf 8658034805))) (node (node (lf 31338296188937) (lf 16106487819) (lf 31338296188937) (lf 31338296188937)) (node (lf 105565599989916) (lf 1080959579355201576) (lf 105565599989916) (lf 105565599989916)) (node (lf 105785658223678075989245982) (lf 87970057289736) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 9408965512754617893054) (lf 8707863122861712195676) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966841503) (lf 1026938375871692886) (lf 14966841503) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 1117024661869101120) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108016365720846502) (lf 8191048000041778364428) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195163)) (node (node (lf 12416589993) (lf 102264245534764) (lf 12416589993) (lf 12416589993)) (node (lf 7449747535) (lf 9396215820) (lf 7449747535) (lf 7449747535)) (node (lf 140203773485231) (lf 129754184122416) (lf 140203773485231) (lf 140203773485231)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3309933) (lf 548883) (lf 548883)) (node (lf 1450159) (lf 963880281084444744) (lf 1450159) (lf 1450159)) (node (lf 14698602707) (lf 10335182874) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 17180917840) (lf 2023669) (lf 2023669))) (node (node (lf 112160656195725) (lf 131954482806808) (lf 112160656195725) (lf 112160656195725)) (node (lf 2023591) (lf 1080973872201269276) (lf 2023591) (lf 2023591)) (node (lf 6376087579) (lf 1071964475467087940) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 8191345257408394657840) (lf 17114816699) (lf 17114816699))) (node (node (lf 120407194837147) (lf 1144021519816441908) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 9150620980841263448104) (lf 12819325103) (lf 12819325103)) (node (lf 53332555735073) (lf 8191075019440519381000) (lf 53332555735073) (lf 53332555735073)) (lf 141304358904033)) (node (node (lf 106113677910161) (lf 131956831969382) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960547) (lf 891789697402585100) (lf 7449960547) (lf 7449960547)) (lf 3506485))) (node (node (node (lf 1155205) (lf 3473785) (lf 1155205) (lf 1155205)) (node (lf 35737416622125) (lf 1117010364996714582) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443482325) (lf 16577691740) (lf 16443482325) (lf 16443482325)) (node (lf 8121131109) (lf 8781532969282489057306) (lf 8121131109) (lf 8121131109))) (node (node (lf 11879456905) (lf 1116999920441557020) (lf 11879456905) (lf 11879456905)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 53332555767837) (lf 122052099571763) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599021) (lf 8707854102468317904964) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805813403) (lf 1035935129564659776) (lf 10805813403) (lf 10805813403)) (node (lf 96718788228421268019740704) (lf 131955623100460) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7181475939) (lf 8117459179931387346952) (lf 7181475939) (lf 7181475939)) (lf 9482770506746634698944)) (node (node (lf 8265006124671490523280) (lf 810733704497758236) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13490512009) (lf 1117024664419237990) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399517284) (lf 8781650055176219508748) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3309953) (lf 13355901063) (lf 13355901063)) (node (lf 132504104607889) (lf 136355549151352) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 990876586591281178) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547829) (lf 8191237162221244547104) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838725143) (lf 878307491728326696) (lf 5838725143) (lf 5838725143)) (node (lf 16845856923) (lf 1080987066475216926) (lf 16845856923) (lf 16845856923)) (node (lf 9298154428528259072156) (lf 5682227753418909384712) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634747966) (lf 9445732873716808532038) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357615255) (lf 1144024264971190283) (lf 88521357615255) (lf 88521357615255)) (node (lf 565315) (lf 1080973873811882036) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 87970325725196) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 11745419399) (lf 963857191340261406) (lf 11745419399) (lf 11745419399)) (node (lf 1925339) (lf 1112477078017802248) (lf 1925339) (lf 1925339)) (node (lf 69826438324327) (lf 108862389141536) (lf 69826438324327) (lf 69826438324327)) (lf 3260747))) (node (node (node (lf 110512261243017) (lf 126456924602470) (lf 110512261243017) (lf 110512261243017)) (node (lf 2007221) (lf 1080956280014962716) (lf 2007221) (lf 2007221)) (node (lf 14295834777) (lf 135801497845808) (lf 14295834777) (lf 14295834777)) (node (lf 16712114361) (lf 8781650066171335786528) (lf 16712114361) (lf 16712114361))) (node (node (lf 10805780631) (lf 900827139535339566) (lf 10805780631) (lf 10805780631)) (node (lf 138551351476380) (lf 1080969474959999016) (lf 138551351476380) (lf 138551351476380)) (node (lf 122610245099679) (lf 9127460872) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023841345) (lf 9445795936206219739228) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 35736342749213) (lf 1135024766928781398) (lf 35736342749213) (lf 35736342749213)) (node (lf 125908377247941) (lf 9298113886230101524552) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121016421) (lf 720652911562194956) (lf 8121016421) (lf 8121016421)) (lf 3408159)) (node (node (lf 828759099802173576) (lf 123154966773804) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14966972615) (lf 891811141905858572) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 13153992772) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539287)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 12819243183) (lf 1117002668415320136) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 16577200160) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 140752253354076) (lf 2007219) (lf 2007219))) (node (node (lf 13892837521) (lf 878288799225069596) (lf 13892837521) (lf 13892837521)) (node (lf 3825639465) (lf 1080980469271134236) (lf 3825639465) (lf 3825639465)) (node (lf 14832853147) (lf 108857020432435) (lf 14832853147) (lf 14832853147)) (node (lf 70926889607277) (lf 891820483728162884) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 120409073901723) (lf 963877535123947578) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 9298275998224501112872) (lf 17114325167) (lf 17114325167)) (node (lf 15101321437) (lf 7231916385199915925512) (lf 15101321437) (lf 15101321437)) (lf 141304224751841)) (node (node (lf 106113677893777) (lf 136355549569144) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 1117024663211278420) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726115) (lf 8781541968785162420236) (lf 15906726115) (lf 15906726115)) (lf 3424567))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 1369129474381430828) (lf 1035951069262037088) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 15839158380) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 8191345245313766752282) (lf 8389566549) (lf 8389566549))) (node (node (lf 97317584773261) (lf 900827138461597726) (lf 97317584773261) (lf 97317584773261)) (node (lf 12416524441) (lf 954849988058644510) (lf 12416524441) (lf 12416524441)) (node (lf 12839366271999406669852) (lf 130853897093200) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 9445732872617296904260) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14832345243) (lf 1135014321366990912) (lf 14832345243) (lf 14832345243)) (node (lf 17248559295) (lf 131956428505132) (lf 17248559295) (lf 17248559295)) (node (lf 1053968771944571074) (lf 9445624753240890982408) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3227907)) (node (node (lf 12080971908) (lf 954848892573876252) (lf 12080971908) (lf 12080971908)) (node (lf 876623) (lf 1144050660901109880) (lf 876623) (lf 876623)) (node (lf 139104396091627) (lf 9445804899425009385484) (lf 139104396091627) (lf 139104396091627)) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 107212853870620) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1080969475564880016) (lf 9150395792063801491480) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711868629) (lf 891811143248035872) (lf 16711868629) (lf 16711868629)) (node (lf 1040503) (lf 891800692518862880) (lf 1040503) (lf 1040503))) (node (node (lf 10671546515) (lf 1026927928699289640) (lf 10671546515) (lf 10671546515)) (node (lf 16980123835) (lf 1117024659587399710) (lf 16980123835) (lf 16980123835)) (node (lf 53332690001951) (lf 7305541231908302716936) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 999920069864292432) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805829783) (lf 1008922877850550356) (lf 10805829783) (lf 10805829783)) (node (lf 1614019) (lf 1080980471284400186) (lf 1614019) (lf 1614019)) (node (lf 7449927779) (lf 9395896332) (lf 7449927779) (lf 7449927779)) (lf 3293453)) (node (node (lf 1384489) (lf 1134993977180651550) (lf 1384489) (lf 1384489)) (node (lf 13758931085) (lf 1112497968739041288) (lf 13758931085) (lf 13758931085)) (node (lf 13503516619794991923246) (lf 129753110380576) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3260753))) (node (node (node (lf 7379454317793297612932) (lf 136352529252472) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1515699) (lf 837755296490553372) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 891820490371940420) (lf 16711950489) (lf 16711950489)) (node (lf 8523849851) (lf 882802289357127728) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416458905) (lf 1116999921649516590) (lf 12416458905) (lf 12416458905)) (node (lf 4362592287) (lf 8486403086197690269736) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 130851011411976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590881) (lf 9445804952201567518828) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 35736342732825) (lf 131956428505099) (lf 35736342732825) (lf 35736342732825)) (node (lf 8412634141899923931268) (lf 1080987069293789256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8121016361) (lf 7231916387398939181068) (lf 8121016361) (lf 8121016361)) (lf 3211553)) (node (node (lf 1917114) (lf 138548129792044) (lf 1917114) (lf 1917114)) (node (lf 1827023) (lf 135799081926668) (lf 1827023) (lf 1827023)) (node (lf 132507192107185) (lf 130855037943876) (lf 132507192107185) (lf 132507192107185)) (lf 3342685)))) (node (node (node (node (lf 106662426886276) (lf 3424627) (lf 106662426886276) (lf 106662426886276)) (node (lf 16040452263) (lf 1026937272937513044) (lf 16040452263) (lf 16040452263)) (node (lf 1531274456545771588) (lf 13289021510) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2056419) (lf 130857722298476) (lf 2056419) (lf 2056419))) (node (node (lf 113260302041222) (lf 878307490923020316) (lf 113260302041222) (lf 113260302041222)) (node (lf 4362543129) (lf 1080987066340999196) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 1112510067527876678) (lf 14698569883) (lf 14698569883)) (node (lf 68727329366109) (lf 8781541999571487998020) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 981886983818403986) (lf 1116999922454822970) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 70922862583841) (lf 131953878057004) (lf 70922862583841) (lf 70922862583841)) (node (lf 15101321377) (lf 8781442887394336833544) (lf 15101321377) (lf 15101321377)) (lf 141304224555201)) (node (node (lf 123705863905425) (lf 1144050657881211000) (lf 123705863905425) (lf 123705863905425)) (node (lf 44535120453641) (lf 1080990368768245846) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846282987) (lf 1062926485121794060) (lf 16846282987) (lf 16846282987)) (lf 3391803))) (node (node (node (lf 4765048839) (lf 3441021) (lf 4765048839) (lf 4765048839)) (node (lf 97318524493969) (lf 1144037460319125600) (lf 97318524493969) (lf 97318524493969)) (node (lf 12618104419007622332438) (lf 16577839214) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980582645) (lf 7231916398394055458848) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570256915) (lf 1026927928028200990) (lf 5570256915) (lf 5570256915)) (node (lf 1531963) (lf 1144001175226777630) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 1112511168515915868) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980549869) (lf 1062958370958999622) (lf 16980549869) (lf 16980549869))) (node (node (lf 14832345229) (lf 1008916280780783688) (lf 14832345229) (lf 14832345229)) (node (lf 12953526433) (lf 1135043453861691436) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 9445723832432693313544) (lf 7852630117) (lf 7852630117)) (lf 3514795)) (node (node (lf 15302295684) (lf 131951865495580) (lf 15302295684) (lf 15302295684)) (node (lf 1679555) (lf 630578718045208584) (lf 1679555) (lf 1679555)) (node (lf 139104127590605) (lf 108861986488346) (lf 139104127590605) (lf 139104127590605)) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 107214061830190) (lf 84122371432583) (lf 84122371432583)) (node (lf 483379) (lf 7895918118056491204636) (lf 483379) (lf 483379)) (node (lf 15101255833) (lf 990879885126164512) (lf 15101255833) (lf 15101255833)) (node (lf 2089207) (lf 999887084515360800) (lf 2089207) (lf 2089207))) (node (node (lf 14429642887) (lf 1135014319756378152) (lf 14429642887) (lf 14429642887)) (node (lf 12953493661) (lf 954855485616783400) (lf 12953493661) (lf 12953493661)) (node (lf 105785658228184424664186958) (lf 8707493781512778776584) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106334) (lf 1071978764487606352) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671579287) (lf 1117009268907638868) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 1135039059975962682) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 130851279847436) (lf 6912794663) (lf 6912794663)) (lf 3424537)) (node (node (lf 10920724719606218145800) (lf 1008898685172187176) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1062970472097415308) (lf 1153019920025387016) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203907735783) (lf 108863462883376) (lf 140203907735783) (lf 140203907735783)) (lf 3391829))) (node (node (node (lf 221195) (lf 878294296514854936) (lf 221195) (lf 221195)) (node (lf 2023609) (lf 1144000075715149852) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 990899676335603763) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523833403) (lf 891809488611885104) (lf 8523833403) (lf 8523833403))) (node (node (lf 32437673631771) (lf 954870335466537012) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 1080980470076440616) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 8117261021547782684680) (lf 1843297) (lf 1843297)) (lf 14167680482238421467232)) (node (node (lf 10625612834976808796184) (lf 1135030264486920288) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 56630687899719) (lf 9150611991234194735176) (lf 56630687899719) (lf 56630687899719)) (node (lf 6778593321) (lf 8781442889593360089100) (lf 6778593321) (lf 6778593321)) (lf 3375405)) (node (node (lf 164933992292364) (lf 963872584503050298) (lf 164933992292364) (lf 164933992292364)) (node (lf 1513262256791076936) (lf 1112511163147206668) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1153054011731837104) (lf 122059079008326) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p30204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef41eb804d1de60e3c74a8db09de70efc1de8e711d2b0eac7a3438f809a13fc1df83bd101e3bd477983ab071e3f740588e950c0a3f560fd8b26901f0f041de8fd48f130b441f187890a1a38123c4c2d1190e0f8c1f283fb07ce0edc27f83c1077a3fc474e8e9b1d3e3a8474c851307b6392c6c0815b09f213d436e844b1fde027c05280b1015a080473a8d2103f6008c04287570ffa203c3c485b30df608da7f7cc7718f2004c01a80410096348414980f71fde39d4058834703593fbe01181fb010a1d5c3a887fd106e203c3a385b100b214e40eb8fee9fe7008c02c4fef84da06f27efc2cb02390b461688fdf1fde0f8c1f38ff10a1e3fcc7014ff5841e07ca7f9c3c1077a13fc36b84f902b6373a7f8c3d307c637f27f7cfdf07c637b23b5c8150ed53f7e16883e709fe3f7a7f6c02d00ed1ab635686b50c513f9602383ad1e812116422832a9fbf0f041df83bd089213cc36b804d1e8e0eac6fb4fdb83f60dc67f2808485a30f8c1f283e71fb63f7c168804d1bfd0b461688dfe8693086c0f942d189fe0efc1de83ab071a0e3c3318445089a0b441b884570862386c2b085631fd618a4369833b0d5a1cb219dc33b06920a4a7f5c3bf1fcf09a400f4fe59e2616ca168c4ff1c360efc1de83ab071a11342228663071e15842b18c3107860ef47f28fe70ce219b4149862905a23fa611185f085a30f0c1e0871505a21a4a7f3c48501ee0a4c19d87310bc23f3c7834fe58da61b6431482930cda03dc2424fdf87ca3f7c7f1c50f1ba93f7e1e98e109fbb02842f08a149e73008c0ee8f389fb308940524fd781c605f403b81d704753ade11280a0990f0f8c1f283fb07ce0f541ee83d91d6e321c7eb8eb51d5a3a6c6c3804d0bea143c50a8e4f044a3c1c0a881871c5a04a45474fd79d6e321c1ea83fb09fe0f0c1e083bd1fae3f742fa86d7142a13e404a85f09d6f0f641ea83e307ca13fc1e083bd191639547598e990a263f547264e5587c613fc1e083bd0a1a143c7508fd51ca9322e75b850d1d59321e1ec83d507c60f941f384ff07860ef47ec8fdf1d6a3ab474d8c8b190e01342fa850f1c9e089478380a10bde17c418c815703160e242b182930ce211fa7f0c7fd0f113f7e1ec83d507c613fc1e183c1077a3f5c7ee85f50dae13e42f683891d32056c2878e4a9fbb0f8c1f384491d3d3f667ec83d51fb70f946f94fd988aa3f5e1ec83d507ce13fc1e083bd09ea13cc36b8eb10a1e056c7294fd588923f4e0ad84f49f5b009c7d64fd187ba0242793c3d91e4d3f3e0ab815905253f3628784049f971ff440744fb80660de227bc4fb078e13da7e4c3c9079e13d27b7c65f06263dba371c65f0dc53f1e01683b106f13f1615c81ee9ad735ac0948e429f87146c2664fc18f6e1f4a7dfc3ff1f7b1d643d487da8e9320943a4480b906e202a7ddc30d0e220d32161c25f01fe0b0a7dcc25f058521163d58843908a210a7dbcf73065119ce32e82b90ce53ed6144834c9f673eac04247b7906e1eda7d8c80d06cd3ebe78a874e9f5b020c1b28fab8eb21ea43df4fa98ff220d43e847b18f621ecc420479d908a1e727d3c1291b7933ee0948cfa9f4b0aac0f74fa3839a15a27d0cdcd1aa61e360928dbc8e7b1cf43c6826a9f3f033c203843e9f3b197c27586e3051211427bdcf7b04d53e6e32e86729f3303d40394f6b8cba3daa7cbc44909e93e5621386289f27191c2dd86c49f230c2c1a647918cba0ae47b547418e821e427c7c65f0d061b7a7c6c83d0fbd3e2e40c80ea9eeb19847ba4f898e7a1e7c1604f87895e3e1607f8dc29f071ebc415c82d105520be07688198e7e20c23bec77d103220ba7c0cf7110513dfe3a087b08ebf20b43af4f7d8cba19047ba827b0ce50abe32e8645055e19ca7bdcf7701d1206e41e875c8e871d0c40d860c9ef31f9c3ad4f779ee21d727bac5310ad13dce3d68f71907a1e327b7c68f0dc51e4e3a1879304e93db602a8ceb073233b278bc2751e2e1d6a7b5c63f0ce53da60958db89ecf1a0c31443278f560c9a7b2c0f500ed3d8e1cb8bd49ec303841494f5f8ec2353c0938d588ec304a40928dd28e7f1cfc3b04f5d84ce197c34786289eb70bec7acc67d05811f9e42287e69eaf1a0c3704f558b3607ca7a9c49702353d465b38bb50dde2eda7a7c13b1e9b00c40454f4b8c9a154a7a4c2b703dd3d1e224838c9e8b3cbc2a088058f7a160c39dc73b10093d0e1ee8f03805e0232406c80d0f7320943dc44418cb611023c1c0311e05082610482750f0620b43cb4f4186b20e3a79fc03107ae02323c2c8190f093cf60e6856a9e77074429885669e73021479bc2351e6b1d4441b87869e67027c050807500e6037418a82b71e113c861d08f209e63077411a4f2f869e150401283668e7302143a987390f720d9a796c5410b613cae3aa8f29902a1fd2793c59b07a13c962ca83d09e471264314408580fa0212790c03b00b13c7e10780a085670acc1a64f1d887a18343f48f1b907a20723e0c8350f813c6613a878b1e2f21143c94f0b86321a0c7854f15906a1d92789c80f0ffa1d5a788c4ad0c6e1a8a787c2f30583097c1604f0d880e10f2785c65f09da1c143714f098cc207341494f0787f20292782c1b3003d3c0e1eb83769e03197c2f48eff83a215b277ec1cd0acd3bee14a826b84ba09aa77cc2950651295e14a829f14ad) (ReplayFast.packedGroup 6 0x3e62853c7c10f69044608881f6a14b1b5c27950a38526428606b80db003d427e3268434a13b1edc797509b87620dd284cc69d0b65425e83e8366a12b03d403c5093805e02227a6c3d71e9942460948086a11f147c27a508d87e6013410080a4a117122c08250758f4e213282ec5490aa218a2007cf150916003c081505b9e2a122c083800f801e1e5a821c55b070940ae01581e900e1408e3d382c09fd3008c0414fdd83f63a527d6c21b01453e7e1f8838c9f2f02c410d83f901453d1e1f9804d1d6d07b61f9804d014907960f281ed05253d161f9804d013d3c361f78f0c9e67011c1ac90749e1b12447cb43fb869e0fea77cc3f91fb9213e0208f32907b01f47d647a987c61ea241dc3e320b920de1f1905a8e730d3c39c4835874e3d12416c3f91fd1209632d8f9e90470fbc7a34365869e0d921b4c34f06d10d8e1a7836286cf0d3c1b3443d8cb610f2410c65b1e1919ae32a866a887f196c21f46d18cae1b42367c6570d9d0b1612f82c4821301fc084410180fe0402083c07f020d041603f810487030d441c0438586a20e12081c07f02050e0e1a88382903f0bcc77c408380fa020a043c07d010d20763d9902290370fe4815480187ee410a3d9c3e310351e9e3d987a68ec71ecc3b147cb905a1f2a3cac82d0f291f8641687e08f3320dc3cc47ed90021fb23f1c8010fc51db6400876c902720f440e4807907a20ea3cfc83d0f3d1ff63fe884e8023209400847c5904a1f123cbc8350f2d1cd641a87348ff320d440947cf906a1fe2306c8230c191f36410860c8f97207c3064593900e164a1ddc7cf07751f263e683ba8f331f2c1dd47978f920eea13ac79904e91e563cb82748e6f1e5413a40118e6e004239ac735002120361a783a70a820094406507b805a0dda7e3c3571f8d3e8e3308fa29eaf197c7ab44fb86ae13ea79dc6611e753cf63308f3c9e5f0e9c797439386b20e4a1c5c35907151b7e32f86de94af0a8452b46e78cbe1b9a370c65f0dc110561ad841486eb0d5c1ba46e58cbe1b92063c269018d15a633085689dff198477f456d8cc215b22b2c6610ac93bf63308efc8acf19842b3456b8cc215aa1c8c35907210e361ac838c8a6f0d7429b437386ae0dca1bdc35706f50de61ab837886ef0d5c1bb44518cc61142829c35720f51d961fc90528c3b18743b250898e2a1e423c1c3570f05421e058820f02a2028c842c3c903e5420e20b84c8a10302c478fc04d07e63c7a83fc3af00e541f63db8746a0f700cc1e984330aa20dea83cc525202141de1f883d0a0a3125482850758056007a808c3d3202141ce1f78f96a0e30ef41e384c89ea7084c0ea4339816205447a981ab0032030419c8347013a41be1098292902f1ff440b506d87a60d5c216837aa0d71b242ec4fd387ee124428d8fd29de70fe47795069805a0f4c1ab842d07620dd2833c68903ed418e0219062a0cb00ac0f481ba8f5301f43d45063808a0a4a830c58b0bb120361b3880d0b61417e1cb802720be10023d4c02320c11d363d4874ca0c3417c82d4f4f87a63d3a82fc7d30ea2020a82ec39d0801416e1cf840080f7141c201407980f2004c03d505986ae0f4c216803306e9415e2d08348a0ab00ec7f94f1b84ea183478d8794a0a7012c11380a082bf057c1495051892618a2811d02307d20fac76f479b84ea1ecc3cd4767906e1d9a827c293009608740525043893a058c821504d83ba016a825c7470ea320dc3a850498ea220dc3a39044a08f0d5c0198376a013008c8045045804640d240ac92b12721bc449a47f58fea20543dd50438236410600c809e9e6b1a34371423b804607740428f3504750e3e011838e962f2c5c58286f1163540fe29c81bca07b08841494fe98db23fa281dc2251e0d40e628884b8a06f1024314503583ba3c8240ec81d0c191dce4008772a06340c43144739804e150439c5033896e3ec63f987d280bb105c267405b80ba000402d4f2d9e5a15047d847eb905a1faa818c35d0b460f42817c5a50b4618a2816c041014e0282815c2252015401636b90049f8712447e15029808200a40538074a04f148c266477b8f521dea2cfc3d10b3b167c2ce8628a04b0ea4804502390363b041f68ebc90370f9c1f28ecc8fbf206c3ef5021803a0f4280fc49d023940760178090a0370d7431450198a0612e280bc33b0359405600a811e9e6308047985013805e06da3acc7a90eb1404621684c8a01f056c6ff500d844a3bd23bcc8150ef11fce41b87f2a01716842f8500983ba016209dc0a90276004c04f50078b420f42802c51d09f1400e24884f8a003028c7ffc0a51ffb010405d4ffb844a3fe62d081f29fef0104053809e9fe30ea42024fef808202b404f4fd58046321a77ac5a103f104ee1ed80a90276022a74ac023010939567f087d8990f0edc1b8480f8cc6197c27e48058cc6197c279478982ce0c5c05247658506189c2b343fb900a0d9a1c7c0830e9e1d4441a88370eca1d1c081800b00b10b46168880f0f1201341df83bd1d290b4640783d307ae0e3c3c482d1190e0f941fd83e71dd63b9c6d28ee90a2601341d58e651dea18147ea8e8e901f1e241f28e550a26203c6f94fd9827a06ba77ac3bd01623bce10d80a0901f13fc4078dcc9cab0b446fc4c8b82b63f621c7c78905a2321c1f283fb07ce1294286850f071e3954645438f877e)) (q (ReplayFast.packedGroup 6 0x109287cc29b0cd5013e02790f8a4b70f5c1ba525980d20adc92a9257851a07ba92ac069056e03ea929c3e3242d45f63a4917ca4a312441f784f2a49f00c41bd524d80721e4a925c3e5247d49262038420a0ef0d6483b452d8a5a3c6a923c1252341491602683f30719490e4dd857d13554086810811ea4830eac1b9523f874a0ffa91ec3d306f548ee013808324731d443e992378746100291aca11143a0d8451a52338c6219aa918c4ed245f0c64372522d87b604fc048522b8caa0a9c0658794a4534174913c03306f50ba6133826505d1487609e82eaa1f7135c87d5097804a425c90e5225a0c6007a911c3ab20b148861b3921f9f820ffa90ec3a5004a015a90dc027010948661d183a917a1480609e920085d304f41a286bb05d1485e3a892158fa61002909c54124230e8c1b34b85854e2e12907c53907463eaa906c6630cba11fa83ed07d1e413eae0138faaa417036400f5209844a0f3c0f9520781ae007a902c807108d480e2179050a4031aec26551ff8e8218328fec4d5104147ee42187fea3f30c541888ef4a3ef1f4c41d51f5874647ce1cc8dfaa3e30e746f651efa3da47bc69183991a5947be1d383a11d2d47b61d1839d075234828f5cfc1080147a62fa917aa3cf15dc5524b5b8aee2d6a8f2c79d1071478e0138fb306c947861f18400a3bf0f3c1e391dd8cc2197c2f651db879e07da8ecc54116f9475e00a801301c1474e20b91d2a3ab162c1f38796a3a710142d883950a720de28e8c143086e13928e7c1fb0b6547360268822a39704a42458102a3931d448d14f2b9e5612da8e3c48907ca1e62268c4570719132e26583c109a147161ee91c39e76166c2e285c923831ae430151bf824a07ec0434117879e045c0fc51bd804e45528ddc07300ea07248885119805244628dcc34104ad46de24e815509e946d601683ad109d46ce2cd81f6a36314a41a281aea35f3ef420151ad872e45228d5c3c323530b2c0fb51a780760e0a8d2cfc106c9468e09491a1804e020a8cfc2cb023d44661ee9118a33b0fe481645cb855e06da2e1c5c30786172a8cdc5e1233307442b3475d819a0a64074875b0eba1f9c7b8843d0c1209aa8cbc0cb02e603b2342c6850d0e0f428cac3030d9d464e114815901451c1634187050d89464633f8fb8a31f18dc25986a2a31b01341f980a0a31719dc36751898c6e0a7c13551878e060c5c2f18f56970b18c440cc0e9103219aa5bfc6ef05f20caa5bdc5df0dc92bee17b832a95ef032c0744af596f62bec57b856f15e92dee5bf857d0aee2dea5bfcb850ae62dfa8c2c3e507fa3ea426f518385ee460637c82a10cd645fe7c1832aa2fb1f54200517b8b2a171a8bcc6830dc540662449018a2ef0fd41e851758bee45ce1fc85eea2e30f9c20047c986a21f228b7c50107f945b601d90430f821f4441b516b825645048a4516986321b9a8a2c5232289459e34a84c6a2cb0f248b1cfc909e60c6437051618162056c0d6433982620ce28afc491227d45761e784c8a2b7109c21790e8a2b3455c7de9148a2af008c8aac12b0105454e07b80ef052542961fa90a4a2a304a424584b687770eec79484b4802300443a9514f87ee056c04f514d82b606aa8a5c7970fa1452628783fe8f93410c2c587c8a28f1d343ed5137a26e0e128a2c6b7098d450e87385c48f8b1f143ea51419f7a020a89fc3f709e944f67de8084a277122c3cc50b782b642da89cc0b11f2e086c7e7834703ce094289bc5731e41167e1ac859e9e5b0d3c79642fb87ba0232104c2fb041144d63a68058a267059404f5131878607ca88fc49b223d1f263e287c8a25f11341c6512d9fee0c54816459f87e2167a895c3cd03ed44a61d7884ea24b44941b2484f87e6011c7a0884f0719449e0238359075e208a892c7f5215d448e10780ab0141448634783130dc11516250849f0a8a152c3144fad81563eb23a2c7450f82410a88fc5a507a1447621683ab06e9446e1eb901ca23302d404651178a2e131a88ac3d90b89444e2c585b0a22303e40788292a21f1534874510d89223c9a885c3ed0f2d41be04f906f01414426468857d1295089e11382290525441e2488517099140f610e903ca0df0c5483750af8a0a42ba882c2010141440e3d3860ca203051c2478102a1ff148c26350fd8092012c14950bf87aa42fa0b0c0330782128424f905d06f5057e0b0815e8f9b1f8c3e650fb880e10f42108f8d0fd1436e1ac90daa1f3014414950f78886105285fc54f217d43d601385411f573eac04150f387ba4072878c15b07ee3fba877c0ad07f21d947e78feea1db02b40208eb787f23ada875c3eb0ab60e02815c0f520553eae7d58366a1d316642cb8628a1c30f6487050e78b32165c85950e58f321fea871c35707aa0f42870c5c50b921adc30150df83ae0162823c3d5208d437623881aea1b7165483b50478a9e411a86cce9520963fca86bc151014943561128f54a1a700cc2a7906ca1a30f7401480b30119433e019854f06f5433639987310d061b9a865c0a1030e0292864c3130d1e1b9a863c03b0736410e1f59042a18b14c42b350c3877a0f242e250c1813e012414950bf8b2a17dc2e250bd83d242ee07a8070a17302f40835049a092020a85bc3f709f142d61078f54a16710a42188628a163122c08350af891212da856c7bf21571d6404150a9872a) (ReplayFast.packedGroup 6 0x1eb2088c3cf0221416e03f905a801f01fc00745eb9f1e17aa968c63d25dd1ec637c87b0a35b0f8c8d65097874a425a57bc29915ed460e3169182a2db0ea48b6415d8a4205728bac21b22e94a4e0159292a5730be497040b7816e4a5293ec2ff25a118ce319927ca403149c900519185fe46428c9c3f9232543de24c90f69f5b0fe47d6478987ee1e2292dc3db2571493e018925a8e6b0f5c92742618b4614da02ec3c90b8d0046013834f04c6098439a80110f6a048c02e83689777096c5dd928ea66f18a413781bea66b0e8c999d32f08014b361ec92cca6630e64821532f9f820d9a996c3ef06b24432995c53903754ca62cd86c30b914c9e1d183671f8245c2992c3a322e14c8e24484e09f5316248d445d1891214042e892851f52138a990c64f0aa5208e1ac88229f5f04a48d18faf263f098c12f90b08023098c13080270022468277ec5311df94c76248851b099149be2478108a10749bc84191a0907b0d3c41e51178922445a98dc15526350836163820d03e14c6e24e812f02354c669558fbd25814c5e02080ad1f314c562ad8a46a62741d427144bf897e0f428b7c3e522dd44562cd9114a62311247e9530f891212e280dc35b20354c360fd8738a26b077489a8f2ea617001c0068058a6130ea450a504b809a4712822c023208a412c931530786a212241f48796a60b13b4371530387421f22980c50908094bfe24484baa5fb02c493650cf87aa433a97dc02d075a0dd288ec3d3223944d689a87bea217122488552f98742410a97bc3ef07ea159283ac2ff0cfe0b0483a86cea5eb0d64028801e86df0dbc2a983d9086917ae3728f6f061a0baa2f3c5e70bd60f42979c67d0d454bc626b925ea5df12bc92452ed854e48ca975c62d0cd54ba63ce8f58a5cf36ec0948d50a5cb18e413547b1854218b433e832b0f621a8287cc63321f14b8e18b86e4a5c31bbc96fc6770da11eb633b82f90f163dc43a088430f5a2104368832b0a0a1a8a96ec66b0d464b6e4038828a5b307043ca51818c5a460296bc6ad0e594b5694785c4a5a71aec26652d18cfe1b428bdc5f722f54b3e29c8faaa59b1b0c2e3486b90d6007a965ca39148211cc2b78a4ea3770c548dd52c98d8e10dc279415d8db6057427c52c78c8219ca962c57b14754b0e15b8292a3ef1d448fb52c18256021a8cec22523394afe015826d03d606da95ec02901664a5295dc235053a08da95cc13f20394ade24b919ea56b1b043144fdf892e04dc7ef52b3852640f416381f0a49b00dc92652b1809a007a957c44d0ac60a4a956c3a908014aae2878402a1730afc85c52a9839207ba8a3c03b073e451a953c3f3009a3d141c68143086e13828a3d147106d4a960a18102a51b16842f95251809a1f6494688170772175284ac44924a102e605c9094a547086c055918ca5430f0c0fb4fb19f6212e294fc3cd003d452e8a583fca39b0d648e651398eca44e294ec01303754a6e0238f40a53328ec2c089dea52f14c42b25147a28e016282ac401228e3fca790c39f106e451c82a474580760e843a28f209e6f3cdc0434fd986823f620a7c0c1029e046a94ac139011140161fa9004a527078c0db52918b3646a2947c54d0a8e18a2946c3f30fb21f4440b87cf09c6137c0a18437014a0e4c10085550bb54a2e0cc81891e894a26052819101414a1e0ad8449014a0e4c27b82010aaa1b1c2ed52858a024a0e1f2840285a310041688404a5030d141a08602a4ff0f9c1f28eb4a4fb0a6c135527b84be0bf43cd527987f201342b08f40a26f00943e987d10faa1edc3e08749226e0d9a93bc3e7080549d616581f4a04312841679020a3d70e8c8f59212a4e702ac1079273011a004c84280a0a4e7083c89841038916049c081509b80520f5c84d5271a05a44b48dd526f804e0d92933cfcf035949961ec83cf0b6e133a212c4251c19498e0fd8084a107048c841512383f6321a855c2b103dd41260959048a013027c0d6804900960cea406cf1923111fde25c90ab0fed10961f083b507ca0f8c2128e0306b201348918de9101a498c6af81fb1c3e166c0fb82bf059637248e28df7221a38548d181290e9e1d4c78a8749224e208c0839265072a002c804526387c6380c02683e5084a49bc93183e31c0601341f2842507c21124933480d87c6380c02683e5084a2034937d1c51bed49b60ad8f44a38b0d641d58822901b0f8c70183e5084a11244068d5f238a029c1f18e03009a0f84933c3930aaa49941d28025224637a40ee83fb0a7200bc7d2c1bb037e07347d251c587c20f9421283e31c060134891880d1abe02844f9844907264714300512387c20f8c701804d24ce448c6af526b9f5e020a933c3e31c0601341f2842507c20ed4840820f1bb2028405281f1015e050c0b182bf24ca3724011812501063ebc08251e38d72170a795c33d03ce0962406c80d24c633da711cf2b010d20361f18e03009a0d641f28425004602143a887d310460e541d58df7101a478c70f841724ce37642028fcd0a2638547119269892245161ec9144a4cf0f8c701804d07ca10941f0815b1e8a029405882011e7237a2931c3e31c060f948938424901b0edc406926524c60f9c1f191271c05498e70683eb24c5499667783e719ed498e8938dfa884b38241f38e1a883f1094304841ea4c30a64074525f819e208292ec4ad0c6e))) (q (q (ReplayFast.packedGroup 6 0x387c8b68e0106b20fcc7d28e19202a007c9b28dc6a767049c8804fa588923e941c9520780fe481a9d8c5011a1d4ebe02693aa8f9b101c3e69248a75333d47fd93a9275b45c42128400a7530d7c9d483e107ce0f9469a8d4326ef01349bb93ab88920e4a9d4d1eb00061f4c92d834f2752162c67b53a98f3233c4245901519c94e9e29c93a2a74b075c9d1c02f03754e4607c939119a600946ae93a3273a35fa9d1d39101f2334c6ae80bb044a46346bc802527430f8c8f553919ff64e446ba80f919a24e7c6ae5397804a47aa9c8cbd9272235747fd9397273f00949cec3e723d54e6e2038f1aa72f4e5c02683f327324c046d7883588920e4c0ee855510694e6684e87d2a72f365c1f193958076042a9c9c07f192d4e4607c8ccca26f09b40df410ba26e20da07cc0f92722186c1488029014e0104849808d077a0efc7fb801f0216031a9c8cbe901f14a361fc865f0cc20596112928c81f303e40b2536ba0024daa0b2c1651aad481e24591d482cb03e40b250859f9616d207cd207210a0104053802901f203c41109392a40f0104053802900e207ac0f1908504424e4404683bd077e481c7fb5085a10a40b29c9c21d27234e34149538f8182007a741c3e307ca3a0a747c50f1d1d4e367f5808ca71745c49808ef09da30f9c1f18ed09cab100472a8234a713293c2bb8a46a70f1d9c081536b80e244449b1c2650c2e189c2a981bca25b010481d500183d6078c149416582ca3572602c0d1052505960b28d4e894f02841e283c907ee007c0fc809d01af035c9b54165a25a2f640b28d5507c620ec8f587d100021f0482182251abd05960b29085200105968968bd9094e14240b283e3107647ac3e880010f82410c33dcffb1abd0596015804106be2fbc0b28d92894f15048968bd9069e10143e987d110161edc3e0921306c600040018d5507c6410c1c183850cb6101c2ac93630b5e1e6431b867b094e49243ee87431ff630129b1c58903e505960f98ffb257e0f340b2801ea25b4d8c89683f3014e44cc81683591ed24afc81e512d87e63fdc89680a71e66424c06b810b02d14d8e9b18d5ca52713c4396508d828642320b2c04102ce0594149903d03c60754949935ca6df08a40f6411387e63ccc11281ed01ae044a9b1cbd926c60ebc1f980411e820d7c300854125262df29b1c35900560ebc1f98041071a1134893936e97b34d8c9c3935327122f641cd8c9aa7130e941cb8bd6a6a70fcc9a95387a6c61984331839500820e449c2c3a30732326a820c3f702c64104090536787464d9a25bc48b096d4e0e100918ca6c74d8c1d18c24a7030e6464c537f89fa117c27c43db87b604d480e44b7824e12da9bec3250a16060a9bdd1d50fa14aae955800f0fa14de616581f0a6e7051c24784e0a02b0b2c09991ab23b6405404853698f3e1cda630c07f18c14d8e9b183bd07e60e8c9b38d2d014e00a40465363872a0d7c9b4804d1e820e8c9b9936326ef00bc7fd8fa50a623bf49bac5530c9e06da9b9c3a3072a49c46ab5371859605a29b7c01f0227089477a9001022647e40b452938a6243142a9864f25254db60f681f126d70c440898168a6d30e541d1936724e234b61cc83a71a594d9e1cc8d8ea4e30104053802924e14d960a380bd02054d8e1d38cd8a6c3480c26486c120a1480e266920309953da6020802b1fcd370e3b08f691b854d7e0da801ea6bb00540dd535b84ca06fa86fc03521be4a72899c04922654d6632f866302b613f29abc359076621929aac3c1079e171a837c0b1009a3d140ab906ea6a71984331804d07254d3e0a8811ca4cb0f642e192650b914d06058821702b20272680c48b091234028c9c3e707ca3ba269ac3e707c634d2665c5010a1a351212bc5010a1a332a06dc0b1043649ac8c9859507f217dc2f880db04ae188c1a586e2a27b44f420053358b361712997c3e707c6396a93ac4ed09e211fa908c5010a1a39c2907ce690a0239ba8d3c66107253f0e09590ae80bb0ef402e4faf87ce0ff271ac3eb234d331e1f18caf807644da654d32f2601325e1f28c61891e1e5a62dc1e72681313e25c8c498916122471a4105891e051c0824c458b36083c93a4c0f84d2099c08f4bbd87ce10925ddc5090a263baa12dc39723c104060f580708023308c008934f0a72009c60783d90d8604f47e1933507ce0f947fd8cc6802331141ec934f0a72096c03e86c317762ef462d854d0a8e414400880352522312409281011f56051c1ca8399195e208c64b4bbb8a72009c94892110746009c04181230a721b0c1ec83670f721f5420284ff099a124c24884951776049420083e518c131169a79291188a313c9078ca91f5e3122908c7530f7248429a8c1bf05b61722941c50925054d3e9948c0ea69b3f042024c0fa52230ac7d78c0ea6530f64994534b87820f3c2e45349872a208a9a3c7d325094d1628483e5235d4d0e8d78082a4d70fdc0ad80a284c7005c0db410184c6097c013812524d604029a0c26d037145d61de83c90b9143067e790c081b7086c1fc859522ea3bcc2f8825504ae028c06d831905623c22882c0352209317e33180dd052531166228faf18bd313e0958125189d4cfe1ec86c3027a3f0a835c3ed20d54cf62ad86c917654cee3648a52a673009c41d8397265d4bbe1b38fc122dd4b867de92aa8ba30edc2e847ad8dda) (ReplayFast.packedGroup 6 0x1ce60fd87389873015c0fd84e70e7347cc39c448d8b2212343cb4c3583a215aa40cce0b09cf0e8c27347698da247ec28a474787ce2062273c05709ce1d1c6f38ffb1d0a1da41f383e51d2631ac0ad851f0892389c8af8e91025243d23a3c0570e8e139c04080bb1bce3fec7428f450ed20f9c1f28e491d26058c713812521e91da602b84e7226a379a273c057261a139a3a5c13d0995139e3a5874700ae31b42738ffb0eae1d4440b87d32656134c3b444e79ff6139c8b8932b02b6147c224915f17b23bb48d18e3c89cf3fec67a81dd07e601340b5807d069e1f643e887d51fc2205c3a48ff309ce1da22ecc5a503e5139e1f2803700b61f3c61c8e1f186a31c41008239053e03a43ad924d0d9a0bdc2ed85d90aaa0ee41c9843709cd31c60f993790b12325c6e34769809a2ef470f87691c3131b63a38ffb1da233d49ca8e0098d705445ec484f85520a4a3a5c0570e8e3fec3a58081017646343008cf5109e1d443e993ac909f009c0418e1f22e21f643ea8fe10e92213c071904c909f08044d481dd047205dc6eb474b80ae020405d835f0c020ecc50a47478082213c05680f50e8e1d2c1f983af1e8201e475b8efd0c0247623a5c747202e213c07a80ad0082015c013802b00e2075c0f190ed0c0215ac635874b18e631b42ad854107f531ae6388f69029e31aa3a5c0f5008202b4079802b00e2078c8788e831f9e3fbc1e4802724261ee43ea83fd09fe1d2a80bc057261a1d1e42780ad202e0ebc8c682250e8d405e02b884f21da3b4407a80ad0082009c796802b01e601c430081e31e7a21d42008a471ed21f4c3a887b701060d9c0918539259615bc27f8a4f034e19747e7484f80ae405c94391271bce044c1f983af00820e34226935306b200ac7b4884f004e180494a939d1c914a5694a87d308024c041f38e92a50f015c9869017224e4a1c1f983af00820e342269310a65745c42008ef187ca3bc2988c3591ed200ac427805726a601040138601003e4c4473993270a724db40dd81eb20794c4694a87d327154a5601580270ea21edc04183670a7206ec800806914b205dc0b68b6106162b12943c057202e044e89380810225405e02b90171bce3fec742c027224a4e747425135804e47aa892c0272741405e02b930d1c023fec7688057202e44d48925239a6564ce2892c0570c024ce429c8949008200ac9ad81bb003e078c0f58f3d224a2e0a89ac0571ff63b4480b8601267214e4020802b26b606ec03681e303d63cf443a8a47003e449689280c118764aca892c55b1c79405e03e901720bd427691c8084a0fb494c0425017824a375a7c4c02f25293cb601593168f770fb463040599f96444a02bc059005e015c3dd805899170fdc0ad80a4989f1ed47974bd9a3520b2c09783cf0239016602c8d56906b009479781dd20f920662c585d6900710dc0a193228fe314a480b405980ae01643dec02f0f7702a494a47778cc6197c27b47478c0228520a7c55b131d01661d180591aa10406286840481cf08940f6405981ce00946ae8059006a44d202cc05701ce053c6ae80250eee0f841f383e307ca01646d78d9708924d9202cc3e5076e05ac84e87470fa6200c20281010a1a0094797854103ba1ef42c3805900b63f2c15380370b5e1a7c40c4101820236923bbc0e7272e35723b4c3f30a3e4a1a0a7c0e700ae35749cb83e707c60f947fd8daf2622365a080c3f71915039e0738ccc81e700ac079810081cf039c0a741a58ab6357a0a7c05701ea357408183e517d22f9402080ad005601c40f581e3069e3f3c8778fef078e0f243a584ff07fa1f440a7812f0ed1053e1a781a5066a0a4c0a787699ab235349038d5e8e97069c0d6853d85aa07da0ecc65d0905039e0738d5c820743c46ad40e78082015c05680f5005601c40f1852521e20d7c09e81a7035e05640ab8151068a1814081854103b2141c4bd8ba11ed23c14073861b018d07660158c0d18164daa081c02b17fe2ff49b540f98bb613741c040e7805602b4020852501ea069c038815902ae400202bcbd901f220d49cc8de100ae3742072c58b1e5902fe34a84ca80af33bc9bb8e0b274a496c704802501fa051c02b87470e961fcc3b387b70ef2381c081836506ce14140938c4f1846309c05f841b0a7a04140c1869b0c1a0c748114057a4b638240a380fd004a381c28281271846309c892841b0832015c07380e503b2016400580390ed2040a0ecc0251c12049c89284190836309c6118505028e03f40eb81d90ed204149d383670f761de47948183189e0c7434d87759f121cda3b4c7691e2a1ee43ba87f106ce060c627853d063a1a6c78d4057824e015c0c0800b270e1dda9bbd377274b40546e0537799de382c92d835f069e381c79787b526ee122c03f8dfb274a162c1f58796a74b3fec7064f1d8836106478e537787ee4dda9ccc8351aad4e4618686e4906b03e45ec93911ff62ef49da8835272e33a2907c7d31f993e960a3848f09c5396e1f291ea906b4ed47d293a91cb601341f9939922e2101492d8ffb106a483a9ccd3a927324ed272dd3a5106e45c47fd8e5aa74b373c01287d30f6e0d9c29c93a4a76b375c7d2cffb275a3e949cc93a8a74b4e948a353658a8207741c9855507f53e969d48ffb24b63e948b88fcd1dd93e9601287d30f6e0d9c29c87d50e921d9c01790df1c26)) (q (ReplayFast.packedGroup 6 0x4f1602093c4a7ab18e497952e184e20b02955c497181d3a1609392aa801b002400691d4984f0e9405c4c23a2161d3a3cbcc271e891e360ab80af184633b461181570f1a1e5c6aa83e725c23a142c593d51bf94b869709156a7ab308460f8491085a145c80881231fd21d5c7e590429d0b008c6ff8e27205636fa611c78d009a471461187970f1a02bc1d58cf30a124a0c74284891f87488c6784e85809a0fcc7a085551d0a10dc1f387d90fa2205c3e78747211a1382611c04d0f1a47146114c27848e07b2611c7970f1a01341f983e707563a147a084370aaa308c6ad850925061f643e888170f9e1d1c10081ed02864c8c82c8d589847488c61192770fa61d447f4902b1b85308e28785091c211e5e3c681571bf6355c02691c500fa308c61380af19de0d7c2c58e0907da4f54703939522ae12243a787550f2e3ca41aa83531f86206431b869b0e861f7421153d58066055c88e8dfaa7a7133422984ce8a6b14d42b353a58c9e18a23c6c0af274a1e3467580af192e33323c6d3a527a6354c1d491710fa61d447f4902b0f194f4e9cf93a5815e33bc6ab8def270f0e9c05c535b80462112998d2070fa1459e3ac8086a2c742d469d50c79e7a4a5c0dd4d2d824a38aa3e3d3a50f8d16be8e387d322dd055e93981570b5e355a5a2c0c5270d16be0ab933102ae0df405785af1a5a02e470590c70f861d449e88dd1272a46822d7c02302ae2d146148def184a0f4c82990d320da4be470585390a921f0c2c590510ea2202c2d780830d2a048c21684cea0db00cc8364b4582ae374470392f9168a455a89fc3c90a2e110c8b14157815e055c8b344bd893a058c89f4157897a0e5c057916d26b642d40ab535ba2da0e5c9ad53cf8bf64f3a9e8c6c324c94d6e05780b9216a344225ec0af097a459e8b68ccca0870f4c8298033247a14e42a485af20a2459a25ec0af27a245b467584bd073a055e1f591e10fa61f643e88751102e1f0467a855b2086162c2eb80010402055a25ec0330a9e433c82383d526b6105c2168395214a47845e68cf10fa6439c28787f30b921a5425e53d1815e45b467353a187b24e829e7c6b70b854be601d92f8a21b0fdc8865331815e33ba981c03b07d64c0a853c03b2662429c79740af83d2314c05753cda1d24daa057c02b008202bc10784a6a62f00b41d89316a79749cc6cb53c9872a4a9a9e3d2731ae94f161ab802d1fcd389e7139282a787144c20153c18fa645c29dfc39d07ce4ef689e8001277747843e29042987730ec61b8292a7730e8c1cc8ebea2670fdc89953b78a1e14046b953b587ce0f946d753a98a4a2eaa932c0270ea21edc041836706ca048c932510787b2441a9d3c141135947ae29186b70e5d46b68f591aca74b205c2ea53a18d8638f295ac6b125692eee2878bbaa733144476b53958256381a67dccfb0256049467f538b97122e0c2bb8af8a70f109c20a538183ce0784149537b86ce0d94932c539082e499212ac25303460952665cccb1a72141c69f47638ec603a29bbc3cf099d4db612081f2a69b4d341b3536b8d860f642e453658d2a0baa9a0c2bf05d533ee67d8d0c84331b0c9324215842a0862995c265036d4ade1fb8163013d086610c8292a3d73ef48de50f5826e4ada852c12b19e1213e132884e8173325c87a80b9024a3704815c20f26f102e605c8dd0a017147485242118422402a64bd057004e15048f5932708492d163e0874e8c1f083c0f641e590861b420abc083024a4de467240b986be02c45a28395041e46348158041268202740ab8c9701ea02e40f286630c1e186c32e84810906149421a502b8162083c8c68b4519930e8c6964c9787464e02628c3a7073234da5a2c0b1168a01048154b45a0ae009c5a2820f0a820d9c3da807d069e02c493581f318a6421c1e4858903c2079c10681f10142099c02490c118a232e464b8cc8968b02c4107918d06be0ecc93585a7004e07cc629820d03e20f242d181d703c2079c13390c92182183c2a9854107f62d142e98b80a62302c493582170a3e056c3bb914f00960fdc8a990c1068e4582987c747102e1f648b852cb8b123fd2957c0b1252b083c9354c538162314a943c50707f9314e1a0820f04a131466288c530525493615781bca10b42143ab405980b21d5a909c2db03ed47ee54586f91551082e0f0820b04a147ce9bd9170a3b314943a551a586820962866c65d0cbe1cc2841c3f10e661cbc33886d9009e0e349578f408e8b08043a250398d2a1cca80bc15517b13fbe8d284009f2b45a40d44f1b8ea21edc8414edd898e3b462178f949d0b01341c64e8382561a7481c4e3d892e04dc2664e27824a4502422c3e722792066282930e89cf4aec422823681cb010405680f321dd015e2738de11032015c01392630ea61ee427380e51e5e33ba659c33b219931ce1a2812f035130e61798f1a976702ec7a34745827a07cc1e184cc822707743a240e5822603945cfc3af1e5903965cf811309ce015c5d981fb004e3cb41ca80e51c192ece8768112973f139c75f811321e23b7465a8cb301ea02b402090ed0c023b842ad802b01e601c479e81e3131e3f3c04e8ad1207a088400f80d9173e137426b8bb3174614a4372411380ae139c0898e0b004e498c3ab8fcb03f615048898e0c8227015c0898c3898e30d7400f4c3998722062636c3991d81) (ReplayFast.packedGroup 6 0x15dc5464bad86ae2c3e2dd855296170e347ba477d8cbe0c3442741df854a077c3be866a954f0c2433081d1109d16f69c58baf0af22c421efca9114e215e4553436b8b7a0dac1ef4b09855a03ea57acfc701f52a8603580fa94c7298c4cb4a9d8dd62c1a54ccaf5153215c42bf857b161d2a6654c85750af22c2a54ccb090b022eb2531c57d11b5298625984b112ad129e02584a6943b12cc2588a1c94bf297c5308a9909ba2a82530c4d909ae2a7252fca6114be135453153f58096084c04e53f3a7e226e425689b6a7e3270c51284af14794fbe025809ca7db118c7a084508397072c00f53eb814e46d283fc04701ea41fa891d1232379331e6639300a5870fe4020876500e601d461680d325854bae03782b7048207ba4d7c9c1135e26ec317866a935f27044d781b1135626fc4e085810aee26d44de853127d60db47a585bb25d6270a9f5c9c1246626da4d7d0f9135d4fa634586dea7cf0f6424886b724d2133420b812310794f9682e92290c524f8e32881be9e4b0fe479253e180b2021a8aec3c322b94f7e2cd81f4a7bb122c03f93028947189430f84a2a7b70f8c9ed51d58a1e3fc23fdd1d50ff5303e3ce8c0ea7b701f482f4079885e445a022c07900ea0114888422984523c1a62fc64d086a18947a546a98cfa1a848f28fb88d4b072462f43318d4a181c35442ab84ca0aac149432d8e023e3a138c33104e20cb27dfc7091ff93eb63798b109ea33efc7a88fad16d54f66026918d27af322c05d5129805a0eb402380769f7f1b1c7df4c3d853e30f27a9c7ad225107860f08f52a423143c9084c01a6a630023d8c2f30f61310615a8c40987718f461d4c0f85fe303a5a2c493168946d69e291b4a3c717ec8f1535987ee4d621c7c07f071d49461f692508f930fac3e453d18d160f429c6c15101623d12802c49d02c6401295dc58b07da175a958c087095641ba90cc027072e41f2907c3b1208d473e0538f3ea38b17748dfc0a71e851fd61b387f50971451e1d59046a2471d4490750ad8156015a84cc7510fa64c92128c34b04a141be2c591cea09b0e9c82650278bc23cea657c39b195d3ff62f183170dc13f5600a801900e93f367d68f509f7f3d447df8fad8de63eb27dfc6eb16d13eb637c8bb898bf0c5462f4f63804e42b41b441af867e06ba2f2c5e503a214d27a7c0a91e9d3be635b90269d074d542664ca187ea17cc2f786d70c0932760588156991f4f443e94c6382c613e262bc1fb25821d5c3aa8fcb1e5242641dc8e8298ab04a47f44c4782664072620c7231f3530f60b88afa98770a641354c3780ba17c2069c0d101a6027a618c5970a6d134623684d0821700ec1f183a5021530b60508315013d303e33f82c0981700ac0dd82ab2002418c9c74c0187e641ba208c1290105036620880d9018d2fae29192d297ab099c0f84bd1809a0fcc7a042d1827243ca134c49d04ce09a4168474b8d861d2a3d6c26906b24ac2098c13125551776057805689df188c142c283050209dc1428c3a85a30554090413584ce09a40a8812f0231043e3118c37026a08ac3118057021e4f147b4835918ee47dc08781350456188c02b93c51ed20f2c62a8beb03f6021c8df8123181e311a087c13517d607ec08787d30ea23a545e4410f981604d411580bb17d607ec3118057180245c420291e108020b4427f83e5021e2f4462b8bd519423f347ea8c9d0d2a124421684c6821f0f841db81fb05020a141ac804d231a3d147f382010042021489187571f963f842d892bb046e08d431a8c2d18621eb41c98c3d0bba0f442778c6302d2118c0be817b021e268a61ec573148d1eb613285e10bd227ec3d68a529863013477c8f409803302c09a822b01762fac0fd862300ae0e546008359009a46341f98f411fce08042aa8021010a1d5c40b8747183e30b60198c8e980320ec1d48bd497a304d4115862300ae2f448f08c7697d704d460586230456015c5f593c504560a0c13b82650066300260fc26720191eb63d6826a982b0fe47838ffd0145302e60580290082029c9c64c1184ce44aa605c02f026a08ac603c28304ee0994600c1ef036d2fe60ee914697cb0d5c0188fe697bb143c93b4adb80460ea489e47fb8fa249da311c267236504d660a8c19026a188c3fd8adb009a47146184adb97ca0ea456d8bdc97cb307c9ef8be507c602bc8ac8c31185a0f4c21685170922445c26481231f7e1aec2898c408ff7188c3fd8c1897a32fe45e8839f18ed2fe61d28f6297df170c34a84b88ff71fec60d90b5186e02e45f247fb815e4862311d273183104d660c8281050a134c09a8169187a1fec140828509a605a405782691822188c56d8bdd1f5a0d640268021003d2b6e13393dc8c47051c133934517f22fbc269862305023d143cb81ed0436090c3738c070f1a300456d91eb18152b6e3648adaa68b04949a28fe89f5b389c5e04bdd815e2f740ab8bd48ff702bc5e482850502134c0b487fb187b02ac7d68f45187a055c60f47fb815e14241f293d90fa61fec9808395073e4f5c0a38c10a7b31d449ed8be4826b30640578135185a4f648b787d30ea24f6c9398be4a7bf02bc5e44bef97de055c60393dd84363bd29edd15717914f6605793d8a7af4c8c21b9245183d04d605792ab024604d49eb93d987522f229ebc50907ca3efe5e48be51f7e3fa2820c49d2081)))) (q (q (q (ReplayFast.packedGroup 6 0xabc3748161152e2a7c5568aab150e2a6c33b8f1109aa285a0b0c15f02c2073a3b8c30d0e1a0d321a1c063055a06c423c847108ee119453580fb00ce017c19982df05c2132c3278c410cba0b4c13289cf248a151c02e9355055e0cdc386884f09e60d0c04a8227023a20740af8a5f1ab646843a887d3246e38221a1c1d50aca165461b433386860aba0e7c9e31aa505860da865d04ca0d5c1ba816126be0abc1e180c50e1a1a4c82e415f9b8628cc6ac4067836a06c432e82d300ea073c0f840658d1a3c8a031c06708e2019c156806306820ccc07d8a2503d211bc54c406380ce506c16f82d305c20ab403289ed00c603ec235846f08b205ac0c6834502bd1aa606784d70ee1057e0af86a9147a28244eb8a310f3f135c07f82fd019e1dc60a587710ede1fac3cf843d0c160b0a354c4b1146a4b14508415f937626b44e189c1137216b437b8e2080c727b416f806700ca424c328942128360b4c17082ad04ca28943be80f508d611bc94e8063081a031c21a80fd20f60f0408e830b02be0d3437489e9137626b44e189c10c5e16b435449e998064fc44f485ad096228d2031c063005650744358857096221e2512c02b283d27b6032942128360b7c6f18e1313da07ec8498d5893db019c23789e893d71bdc4f7476187820ef4185830d09f9023e1d2934c80cf0b7c03282ad011e03ec04494210ec2356403282df05c227ac03382ad011e019407d82df01122bd4521876105c250b44f6822b148a28946a94a458b5a1a745229409172612cc5514a45866e35824f6c2ad00ce1d84032808f01f60b7c04489ed1aa128ce6a781271a99023e03282df05c2068450e8345066a06340d080650ec2019ca1082df05a60ab4132808f17f613ec0f881f7044e0f241e785a50dc213e45194a4380ca1d84a10941b1486068416f82d305c22914047d2a1011d291650e8da6948701943b0941b05be0ab407d8d5d011300a40444a29954e07c250fd2db25e5285e17f920494074bcc8c786771645278e6f8812b1b99273e2ee80ba8ec31d84032c19d055a49540324761855a273c0d080fb05c20b7c3b089eb139e06844f18067283627b450189b5137615ec4e04a038256372c0fd8dd693d727dc4d684b313d51f86185830901391d864e781a113c6508416f82d305c2285c4dd8a43143e280c522862d0cfa117c3b08a29058a1e843f09248942f0b84169806713c627a4a10941b1612285c5118a5506c216b471b4b0980ce278c4f4857b05c228642d68b08939f278c03389e905be0b8450e89ce93db07a494e49cf80ce5084a0d8cbf18ce0de44f69065139d319e169941b2842019c65f8c6713c60b7c1708015023213ec4f68e2b0686504ca0a8eb29c6f3abc950837298cf32fc4f180672842506c16982e1055a06346338af51d5d319e63385ad27e1319e51a8a43143e280c6338a44997f278c03382d305c248d45128b090b5a290c50f8a0318cf1bdc316867d25e620fc41c882b0f3a4b849194b09a842506c7094aa18cfa0b0c8f292f293c70ab44f180fb14d70d1415749ed9d5e07ec73c49e380ce00ac4f180690375278e32e8265253a0abc19b900080cf11e403380af139f0d045844067855a019c0ce8aa080cf118c23a942105be0b8450e89e30efa019c0c6833509ee273c65f884e80cf0b84169847508c60b7c50e89e30efa27b4a17942128360ab4033808901f601bc9ae8a6b109e0c2c19b84f7139e04649218e3694d733040fd8bfa93db27b44fb89e713de50ac63389f91072135453549e3a8620b7ca10847505c206341a28f8901ea0b4ca1a83c7023a278c0e493eea86f0fbc1d95435831a502aa19c05301f550bea17943180ce0ab407d806f0375019e156806701f550be23a942105be0b840ce8a1d1bc550b616f82e1143950ae37b86ed1681319e4fb89e713ea18b49794c03980604ac63354298796007a512ca25148a0d8450c5427861602bc1a65421a842509617082df08d64ddca11c2d303ed2a6642786611531508616f82e105a6476c95084cca83f078c0dd541d8056018c00f541b85a646ca902d2050da14fce06c80c7081a11ea94ec02b253a01d29cad415282534b66968e4c80cb03ec03281ba99ff4e546e849e3a486278c50eca1d27e5278e67f8e3b1c4a07744f289e30dee277a921d413282a490ca0cce1702523582a0ad415282e03fc4dc86f71385505e50486f7140150564e886f713ad504e4e08a0701fe2752a08c9b90dee2702354c9c31362271417f86a8a81f39946d281251c6d50361df83cd0b91502e025809ea8130684393834c8ed319dc26c83050ed10b0e17e82c2a80f20fc415866aa80b136418292de915322a400f54039142007aa00c9b70c62270204ec04101394ffe3188637155d29ae421927c93e30a9491943df94d60f7a4f4c9e913ea15ec4f853f1948a29542bd8a189c8314142808e40975f39342848ea2946736946d58d851b36273c2838463246928760918a1d27e127661de83c109f1273e5d78a3313b213544e74a3389ae136451953fd831a4fee1858168839f0c240e7884ea7f32aac3758aaca7ef1bdc555538b82ae34229bbc3c326ed497e26e925e95232a543758a90975f28fc51384dd13a12c3632e865f0e512a361ab85528b7b16f49c585750b022c32536caa923ce29ba535ca6b0aea16045364a6b94d6) (ReplayFast.packedGroup 6 0xcdc4e0858113550cde19b8a01140e28244ff89cb282e12c426b94191c76407c7754337866e271c2c089d4866f03fc17e83370d524a6219bc9dd0b0228ba103c9fd141e28444e6879f136902d617e86a8808b03d4044805f00c60b7c16982e1016a081c020804503621ba4327801d077e0f2c5f587e1023e057c3d188a3115e22c444e889927fe27c42568a1e808b010403181b50362081c044805f0c9e0b7c16982e1003e011430c861b018e0cdc237836f1c7a2fa46178661182e04ac1ef43378c32198c23d83b12366154a08aca1d1361011616f82e101120ab403181b50082007c4d683af08c601ac05a8337109e0b4c02f82070362193c1328765252e0d0c4dd809b022a12f40638045082613cc3888a6c822b11bc26583b100d61ba49fe80c5022a28741b589b1936e26ac4e19401138226c497992db13e10dae0e785dd21d20f441b5938913c126ee17082d305be018c02f8089016a0cdc10389ad075e01ac4278765252e06d40d8826528160f1c08e8045135627042bb89bc935b0b4c16f806300be022402081b50362193c13289ad0a6607da4d6d3f3018a01d431484a1023a02540f847619c8a3904721420785be00a404883c3284502d605a820686d3009c7d98368840f0ab43b0404582be132c2378045040e2fa205ac2ad01691f861ad8357077e133421a47a3914e4d7a05ac2d301691e5654f93f715511e160da864f04ca4d7c94f942906651d8605787e106990d0e132884f20c60752199c6932035022603181b10111081e6098125182d0226a1282d323b60ab416f81a10666117c03181b501f60224103815f05a611d408f8fd5016b20e40f84089811202d49168091069a1d84295422da6ee4b32103c05f05be0ab40d08333040e1e9c1a1420785be081c533822d08ea2a02116c2df00be160454242078f2a0ccc02f82df05a60b841568207135627042c084751369081e0d08475135a0d34178830d1392081c1168a7114d229d44dd90750b9a180a103cdeb13762abc5448a711eb6070c3d18785040d26ee4dd8a730dd629d24ddc9bb0b022a424e4caa914de4fe41168dea935b11d412789ac9377160454949ad955229bc2c08a8e8f2b0ccc235805f05be0b4c17082ad0f2a26b44dd824f14f126ee0d08a6514ee29f453d834d061a29fc3758c0f104e27a241cc30904860d323d3c309048a0d323cac05f05c21e545718b3f0b0211d4594479580be280c3ca8b390f4e117c59a47a780be0ab419982d3164219f441c81a113760c2c3d3834c93772d0455e82c30f421fac92f483983423eec3d3c24f13e91e5650181a105a60ab43ca8b1f15ba1e9c5918fbb049e279a3d3c46b05c21bac33b8a168f2b280c31b84b305a60ab433e879515c21e9c57286eb13da463c41c879d108626ea3d3c1a11f76093c4ed47958cfa097c32a863709660a944e482fd05861e843d3884125e61bac2c089e30efa117c0e08795019e11d459249e388ea2caa4e4c33308d60b8415689c9144a27e24e4c33303420ab418689e3069a2aec12789c893f3068459e8abf06160d3412789f8944b19f43758a17942e463a501c333034211ac02f82d305c22b7c5988b1d054a19f45148b330dd628945019191024e376a501ca030f4128a623582d3163a097c02f8b310caa0ccc156877d08be278c0e08b2d156e0bf416180cf26d1289623582d3163a017c598862d05c24bcc50bc83f140720ac4f449ed95ba2a8455849e38342509c07d433393c60ccc38987270dd211ac02f82d305c2280c4f688270f3a210c51284b31772285c5af4a2597362d5c33f919124fa0b0c07e84d327fa2b2a501cbb509662e5a4f6c9e306661c4c39383370dd211ac16982e1055a09944f68a03154e28942598b9508ea15d45b64a258e4e2ec423a85751715280e51284b316262d345dc8b5f1e12280c5d84a2595fe2d245cd8b571e122e54501c5d320e927b6170846b0dd227a615284750cd618c4316858116dd278e3898727066e1ba402f82df05a60b841568265150e2aa45558aad0c5a303c41389e3150641d42e98aa51e1227b453749e385be1c9c02f8aa900c62a9c8f381b114dd0cce1698a290666278c393805f05be29b21a1caa714d90cce374834313d2280c31b83330cfa4bcc41f883910561e7442182c30e261c9c374805f144a2b5c4dd8bb6944b1ba44f6433393d2280c31b834306661c9c19b86e90342017c16982ad144a1984553884f038203ec0298a3303be2d72519c22d168528965ad8b5c94071c9c16982e116be1c9c3748a030f3a210c50b82e10e261c9c5dc4a1785c219fc161919124fa03f426993fd15b1280e4f483430e4e1ba402f82e1104e27c45da49ed854a19aa4f4c72708d60b845cc872708d60b4c5ab83430e4e11ac02f8b970dd20a94316940725e50d0e4f1872708d60d0c57f49e38362018a1a1c2d305c20d0a4ddd19124fa03f426993fc86871c4c39386e90a3a2bac1a180fd01fe4ff455a4343962a464433f87a71082463c58943338e261c9c37481a108d60b7c16982e10a460ccc53c8b2f02be03f458f8b3b167a0d0c8f29190868718dc5014333855a068423a8063036240a407d41619a5a3612033c30d0dc5017e03182df05a606d402f92a10121017e1568a6b00c611e4238847708ca03ec033805f06661dc43278c4105be0b8426582d30686)) (q (ReplayFast.packedGroup 6 0xc4402f8b62862319145a880c914b60a643218b710cda09743208b810c7e2e3c3ae91890f161e3c3a087e70fc611f422e8b79095a1bec35140c98c862dc40648ac70c7e2e3c23b8b79095a11945ba862b150e43ea064c66d0cde19145a8864316e218ac064831116c60c2c0c6834d04d60a5c50d43118c862dc4064864516a218ac77d40c981a211945ba84070c7e2e3c23b8b79095a19bc3208b810c8a2d4431586170cba1e2c3c787410f3a1f8c42092d1083a2a5418880c9168e29144da8b870ae62bf2188c66d0c8a2d4431f8b8f06160c445b18b55150a4f52064c66d0c822e0431f8b8f01922d8c54285410661032616a8a7e80bf03245a3864516a209743208b81171e18dc52d829904d61e2c3c787410fce1cfc3f1884100be11f422e8b79095a497430585410d4d11f652d8637082e253c4a88b7508fa196c20380cd104210fc92484ff0a5e0fa424490e509c5017e3f3864516a20a6412e861314ce22645c38b7908ba2dd432d882500be0df40e085688ebb0abc5a88a8702e22a245b8846908ae2de45ba84d70eb92a2615789ad16a12a1e06580cf14b611945ba40c9855e2d4432e8309056a26f430b86130c8619045b88a8715fa08f40e4834d0526454c0b580c9135a296a543cb810ae62e348cd8b86950b0aec23b8f6b16f21bec5c74a81819a26b253fcf5b16a929f69388140887b0bd4194416f819e135c37e816f05421ebc41587eb0879286e57e8249143529ee96385c294ef19046204609a42e021a21ec43d0c1219aa52aca5514d529d632189bc94e7196c13a87ed0881052e07f814a94e343f40524a6b85324b9252fc0ff14bd299e32c8a6694d318444de4a67838e017a159c19d0565299641590f894bf032c0a54a55a5d21e2a522c66103a20a4a521c5ed03a217c251fd11f206128f66388568947703449fe41d98cc6076251ad0571467435402b49b5839226d2518c4950d0a133a517cba717521be45b24a29885a4762512c52725a515861d785612535288e2ef872c943f46bc93141afa182454c0d74a1d8d920fb43e3c55b0f8e4be250cd20326c2109c95a4a178b364b321c5c6630cc20e2a508c6f7095a4f52116c6c30459283e24f928e94130f341df89fd0b8d281e993800113d1280e16c81f6940327f4a0649ff889e18a2359c6ab0d66406a4fec6af0d7e406a4fcc21d1ea927de1ee859b0b9243cc4fac2dd236527c6099911a93db0a1c13c81ee8feb171c2e286950a721fd23b9c0d527d9052e17e8fb9029619e63b987a48c1b0bd48c0452f8c6a19e4297860c93d71404244914a93d30e749dd49e7815a46d24f2c59b07ba0f424f1c67d05851696019905d266d09b60fd826d1bad113e2d282cd03ed09b6136854f1b9a37442cd81f3004e188c29c83a3264e4ce41b387b90faa48dc1f083e513c6277c4f290d5009a3cec737844f0725279686a932e93c74d4c62c49dfa3660b3494749c1881e4a3a136d3290b36020411581f323664a446e1814104da06e40df802b13be1ae416b89e3230e422404080bb138a26cc4e086f31bb5278e040822b017626fa4efc1c921560bba136c08126524a440a089dd1b7246cc2cd81f3061e370c311822b04da0b6c169940d13be02ec4d98233255226aa4efd1b3057e00ac6e691a10e9e3c546e990b1182e02f491245198a324f9a4eec59b07aa46cc2a7803326a1276e616816880a301442b18f4087fb40cc1fe49d787464c324ead1bb013d274690f8f2e811700bc04549cd84ba0bdc78c92e4898312c435144bf898212fa4e5c2a70c5a4b720b7c2a102de2bea4e4c2a10c6205c457b89c79eee09aa4ddc6fd137526f615a8f9a93770a840bd917f246526de18a90a2936b0c5460249b1880e108a4d6cc3b1eee4982305c6070c161082076c0cd01d9212e26e830524be4b7c3f6884a81bf037c9054899819605cc930484f819a03aa3d1c0cd080e10fc3cfcf7901d51a8e31b826b0f1e1d043f188410842182c351477da7d23e3c2e34765875245c2354c0ab1e05189e09f86c31d05186e3e283808c3330642dac20f17a913c6141827703de4d8a120c6230482307c30043438c4e185c13281b7037200cc2a942418c46189c30b826704ca0d0c2a9824103710d0e133834287bf008c1b8436f87ee146c0ad900286d70ea49ad436987562f421a1c0332656090612081f0866f008c089405980b23a52162d1b300ad081e43d81158de621da07dc575130d02fe2ee93c518f502d609c8f4c81131d5c1b48fcb082e02fc2da406389e20c6406e86e30c42114202fc30101961e4a022c2ad008a017c0ce80fa80bf011415680fb1f120634a10808900be018c05a845908c606c41a282df05a60b8408a8207272a0b8416982df06820d140d88115040e0cdc50e82c517b23592162ca1d058a2f6471242c583f60b1452a8a190b022792162c2c50dee277c2c08a10858b281c511867d058a18dc8f286a6866f27dc4f589f4840f287419b40b580c606c41a2818d02d65084044805f05be0b4c1708207143a045405a8337a8322f6471d40b5866e28f452a8a311412275ca0a80b4866f0cdc51d89df140227445138655054a1baca0a825f05fa19f40678a3f1f721df496c87a0866f1bdc5038a2f282602d44ea4115822a50444e1420780c606c41a2818d02d65084044805f05be0b4c170846f040e) (ReplayFast.packedGroup 6 0xcb606682a71f1619aa15ec27d1f6909561e9842d248106d62488357086610ac51f41b38a264d320cfd2c70b95023e01283a525dd019635c81b30a9e06d46fc854f1bde067c2a7808f072a188c36180650fa608540808eac80cb16ec2df854f005e1b0c0478d5300ca00ac2dc87510fe637cc2838bab057a1b246418d251d623fa436b825508290af604786c30056153c2dc85bf0d2a40643648415183a37dc36b82558d5e283a0dac19f011e0e54361802f004214e41b387b90faa06d46b08d570202369410ac3e5250d06d6047853900421b0c0cf81b5042a381c70785031c1108561ca83670f721f5410a810122de387210ace170a0e38420dac08f072a14e431185b91f5606d409482152352370210ac08f072a14e401083670f721f5499383ff020245bc21283f51c3906d604783950a72008436183670f721f542028e068367023c1ca86c3036a00ac0d980170042151c2a785b90b7e16ec29c84ff033e188c1968661076614ac1c3838908ea11cc1e88685090e4a3c24f821504aa0d9c3df87b90eb21f5415e85bd0bce04a47038e11249633c22f3cdc119ca492c6e245bd84aa023c1ca853900421b0c01783670f721f540d9802b036a16ec2a7819f0c460cb41d9852b08ea11cc2a38389042a179c6b081011aad0af604783950d8600842dc85bf0b7646843fa85e684ab00bc01585bf0b72153c361808f0c460cb41d98017070e1a141e88661251e127c24384ff00421a5427485bd0fee37c210ac66104aa46941a0919903220af48eb82148b7b153c0178d5289d3354c20acfa71be10d2e0958c16865b023c361802b005e008400980150a9e14e41d9846708b60e4c1e383f1082a0d2c27486af251e0cb46178129182513a62dc91a88697023c23981b30b7627d4536419f811e00ac009854f0c4625441d983ef2755023e0d980170026151c2dc85bf0b760d2c04786b9033e09dc1418f6b0b7a4bdc7ba83d109d20e320cfc6af0b7606cc1a5808f0dba005494789510b7a11a487b408f91320d2c27f86c300ca06d401580210a9e16ec29c86e710460ea450a8687011e067a343c5bb03660d2c29c854f004200bc01586e710460ea450a85a709de1c7c38b85bd0d0e094c29480ba8d0f151c8cc81d10d0e3dd20cfc52b02d606440d1819f1bf22d3c5c68ac516c2296447b86f3171123de234845d16da2dcc06789ac904733ac1d188f68dcf0d2c27f86c3005600842a785390dce34e469283e507464882373c6c30a9e37c41a584ff004214e4047434b913200ac2a785a709de1b9c34391ed07ea0d2c0108539104633ac47bc3670f721f548b78cf29047169c44c84ef0dce0fd41a5854f0b76208c1d48df30a022dda36ec6610db91a1e2dc85bf0b7641dc8ef868690470ea42d384ef07ea008429c83670f721f548b788371bfe30cc34343f580ca16e42dd895107e91b9e44c834b0042004c2a785bb0a721b9c1d488f71bee0d9c3dc87d5075245bc41d8e1b1046380a47bc3a922da4c9c5bb85011be6208c6f646e7913200ac010854f0a7233dc9938cea869722643618065036a00ac0d980210026151c2a786470b7614e447b89c110460d2c69293271a790d2e1d489b523322ddc1d4919315f207749998ead1cf21b9c5d7825306963aca4dac5bd07222ddc1888457136a2db431e8b4e938314e48f6929713823b249938e9893832e0c2ad8e1491ef169c44c84ef0d86019401580210a8e153c2dc85bb0a7223dc33086870ad207447aa48f78bda0f841f891ed266637c2343c5b90b7e23dc83b8687251d22662a78def005600842a385b90a7233bc1d383670f6a1f0444c8e0d25f237ec0f9919917a122666128065002e004c2dc85bf0b760fe41e88a430bda226458543f587ea17b24dacb4f164e2be45c68b61052e08cc37a82f91f6e09aa4a8c661002e151c2dc85bf25ee0f443428499251d253e24d928e8dcf141c5bb447b8cba11ea36ec65d0b791b6699d8e9e865b2fdc5f6932718110196311832d0056005c2a3854f0b7216fc32380650d723dbc8d945e7805600bc6d58cdb0bce35f236bd0770765019632f8065286e0f42196c6230b7e1b5c341865f0366151c2dc86470b760cb494746d78d06151c2dc85bf0c8e1b6436e86d70c46253a36cc5b90b7e06cc2a386470b761b642de87011ed609e47ab46d98cbe005c30e92f700ca0f42196c68312a20cb47c786e70db216f24a8c8f70d721a0c4a7828704f215a47b585bc91ef004c1f8838d081e436a2f3c6af0b7216ec96681b303ba2b840da802f0a8e16fc323862315f2179c1718aef045e23dc5738317129d179e574801714de179c57782d7137a2bac58886330f161e744a88b15061a253e4a7917892a319fc8c886f105863d7c58081931569253e00b865f0dc201948bb45e795c20c6c11782e715ce0c3c47b86e10bce45e424c8f5c91ef2c547d686f508e62c0244cc6630d0e2702303c6070da11b6614386d90acd1f7e15b89b484e7135442187e725be09cc8fe47938562092c7dd475d8dd619dc8c7443d9ee610f2353c6410aa51a8e47c86f911ed010e021938e8cdf12741fb8c6286130c2c18480a28c17032c17b87928a5f101c42787df0845138e31686f70cd508f6184823d069911f614c86391ef50c4638c89bc80bf017c6208b8c81930334930405f8c862dc431f866d0192))) (q (q (ReplayFast.packedGroup 6 0x15f4411865f13f923ae2ef8564904716ec12b88230de62a24354482386ba0d644ca8fa311c11aa61ae8359104624ba334c5bb0482260c33089fc8ccf15fc2c089868a5f0f341ac835d03d6053c06486a90a5e15942f081f28a5f095c1ab83591322264c33486670b021bdc4a1897508ea0ecc233845b111a014c4ad852f12d11aa6064814f03d61aa412b88eb132220d44c988d90dd61bdc158899512ea3eec0d1886e91d70d741ac88eb0ac9241e1ae835913063e8c46b48eb86ba0d647d185df11ba237c37588e081930d7400b8359055e03247d18f7d037903260a78017019216ec3c881ba819307ac4c9814f0d520f341df80c9125e29dc2e440c9855e241c31c825706ae0a5437d897508ee2234135878f1bba1cfc19280c908ba25a20a7c257029e07ac354835d06b2263c7d18569050609ec14388eb14c6299c499834d13fa10cc0d1887483d707ac54cc14f0b4e2a4427789fc95230f341df85c6829f0f341e291dd029d277e4ef8996950f15cc46d4a67932e0c6c2d3825706b6199437985b9130a266c32f868309de4a3a0f5c257002e09040f58a67281a06fc3c8864b15222a54543856f0de6262c54bc65f0d06406a543c1eb14ce50343c88a86952b24d4549c56f12592a460f5940d1513005c17081be950f03ec53f8876943715bc43b40fb943603ec4a04a1b8ae2286a542c93b0ae22562533c1eb002e06ea0f5c6a903d6180a47bc5770af2252a0f5c1eb1ea9172e25688a683d707ac13185cb0b76095c2f1941b10ba15dc4ce88f7133d07ae53392c70b76155412b83cd078a2a142f981eb10f621e4375887683d7095c1ab835914fe29b48f7857503d626744cf86ef0dda24d44be81a304792a162f18f5494ff0d5c1ac806d076529b64a5894d0dd6254a533c6a90c0523b61ab835918f2156c64846a38d4623b252dc35706b239f42ad8e7490bb217446f48ab9156216a2e5c0170b9528d623c8070943715bc4a5414f86b20d742b2835718f2053c648419f802e067a507d2c7036d27d64cb898f13bf15dc46d48eb879a0efc7b58f9b0c821702472c2770c2e3e6a354c257079a0d5c1e286a911ca32442fb91dc91cb0d5c1ac8c790cbe1974330855b13222654379892f0682055a41ac8351325233647588e50aee23324ead11100e127064a589518aee250a354c3cd077e1aa412089fd0b920d6c4ef48f78dde24d242ec8cf0df2237241ac9910df224ba3dfc3b323de1d36492894b0df22532354c22b0c3228222dec99b132e1bcc49945b99332265c37c8932886725ec4cc86f7132d10ae4cd86ef13310fd602a889284af16e412b86a907ea338c4a8810b1b450fd61ac825718a210cc6f585bd0c0a095c1208027085625441ad874d281a0fd44fe8bf919791d36013853906ce1efc3a6903517c2277a2dec257086637ac013835918a225441e683bf0b7a17142e3853906ce1efc3a6903517c22f7c4fe45bd84ae10cc6f5842b12a2352419b8ffb1ded10ce21985bd06b2095c6288948886716f41ac825718a210ac4a8835d086617dc2b289430ab63b940858d4a88673b8c0858d488857095c1ac8433085616e462880b88b7b0d5c1ac8257076510ae219905706ae1aa46c682570b4e0d64215443392a2095c35483571bd610cc6c6883519c510ce6f5825706ae10cc69588f71fb910ce12b835918a24c346f5425786b210cc6538ca506b6095c2de8ed284af095c1ac84330d5236640578deb06ae3a842d381fb139e2172219c2571bb61aa46b083571bf2383c8d68397004e01f41f18257021e0f2c1df835d06b63fbc82f84170246385c6218432936b005c00d801d10d525461ac8e0491ef0d5c1ac8ea10ea21f4c41d8eaa915715dc43b4899802e006c1e2809513a920be1e583c526fd208e7d188ce901f0e8c75046a98d52383a3fac2dd03ed1d6650181b68daf15cc4a146a98dae1aa46f546e785b206da354c3bf0d511b5e2dc86d70456181412b810f002e0d6417d8c43140214e470283e3072e4ccc01280a719f11b5e12b810f0dae310c50446d78456015c2dc4687877e005c048449f8456015a12bc49f01520d6424f85b904ae368c6cc80ad0216338a219d2b5099d095e2dc849f04ae02c451a843284af127c05885b9093e0d6412b921b0ea21f4c0568a3518a245c490c8ed484af16e402b8deb079a07dc34381fb09de113c1ad928f0a7207cc2dc8027093e0f2c1e28359015a28d404a8c510c064b344078cc504ae4d32343c3cd077e005c9a845bf80462fe224fc3570b7e3aac3439357093e37ac00b801b217916fe24f8deb002e006c85e85be8d0f0d5c1ac868718a23a841cf8d2a8d0f005c00d90a8893f005c00d849f0bce3e6400b801b2176014c0b5806f08e6116c233885110ee21a443392ed054e033441745e786ae0d64343449f86ae0d6424f85e70d0f47bc9ab45e7803608ac43a82410c0a180c7a180f3181a43ba2dcc3571bf1127e1ab8359093e16e47558c931d4232541ce80e526ad16e62df85b910e916fe1ab835918a24d5a2dcc22b0c0a090424f85b9197a0d6c2dec9df140116e600b801d003621ac1ac83a30b72329c07245b9804e01f41f18fef20be105c257874b1c2d127e115860310e910ce301835906ba1594761814f1dc910ae6cc8ce31b6e429c6da43f597c228046a443898c8e154a1c3c55b1155) (ReplayFast.packedGroup 6 0x25d412e829512ae071c1b0893f08f22224066880c8857095c0e7852f15450c9e16082570df60c9c55181cf11e222f4215852f8a5e067c4b9452f91aa23ac2b9897488570bd412b86fb01920d741ac92c7055e19cc7d189731206190c4ba825d052a255c32c81c706c224fc23c860b11110c9e16080c906ba0d6419384730a5e067ca06846908560abc7d184770e0a16b49dc88ef116e250c47e88850cb2071c14a80cb13991c164ac88f3117e260c482888b05ea19640e3825d052a182e8c480cb1e3110ae19382c1033e11cc064801700360d6423b82af08d201dc2158cc912a6234447586d68857256445f888b120a05c456343278582095c1ae835b085623d4462846908ba0bd44ae896b0cb61c144c292c70c82236c23b8f5d053a070c118888f123a05c412f860b064d1c1606483610df311cc4a4452f858211cc064846911c614bc96386f910ce0d8443646f9849a5034302452f88e6005c00d852f06ae0d648f74679917e0d8445c456d86ba0d6453342c184ae1be418d88a083831a3c7fe8aca829b05342ef85e3106a071c351414d8382095c1ae83590ada20d40e386a325c6134c0a6867905811a5e18c93048a5f11dc03b44c9930a0d844ae40c9913a03221a4caa3127224dc376892a85db1fd449941eb91ca2a5a0e7c9990df625ea064caf70192095c00e870502460f2c0e7811f03d6132455840c98692007438281230796073c08f82ed0192095c1ae8357126a14bc2dc89371bea23ac34b869d0dee20d44958b1d116a0c6427686e30c22154c54a452f85da24d41a48afd152e191c496857d0ade1aa21a4c01d0e0a048c1e581cf023e0d5c26484e905da0d2449a825712721bac56b893689932c2438243498992095a0e7c257039e0d24264caf715110d2612b82ed039e24d449989390dd624dc34482db15ae3e4c3df4313940620520e7c2ed04ae0d741ad8f5d1ede0c4c0e781eb126a14bc49b41cf8e0a048c1e583bf06ae005c00e864909920244274931b039d0c4e1ad835d1eba1c1409183bf06ae005c55e83130d822baa189c3cd0d1e0c4c370834905da032412b86050b712c76488812307960efc1ab80ff058638ac3d284cf0eda04b40b68b0b88d6220a55ec3cb003a047c55e811a95132a2437c86f313412c26091868695ff197c341824120352bf6120893295ef2b5c3828123077e0d5c00b8aeb0e0a048c57ac3cb003a467a575c09109d12b5e1ae835706b6307456b4ae99ffa07ca573c05307652b961ae835726411a9e1ae83570d4d2b8e1ae8357002e1a9c0dd4a0f802e283c0df4ae1848e07ca56fc97b0dfa265a501ca0313021bcc4be4a038dfa1bd44cf47f593361bd44bd47bf925a0d7400b8359037a3e8c2b7892e8eb30f343fa47058e0a1d641e682ed0f7e1fd449b47bf913a095c064869505da16e449a86eb127223ac497857710ba1efc302489d86ae03241ae86a7055e005c0df47598e0a22741e680170eb20f3400b8adf258e280c0df4adf84ae1be434a82ed11430f342dc88a1151122761e6889d0fea1c1244ec89d04ae267437989a105da16e4546c3cd11411efe1ab835903d21efa454c35d06ae005c9ba81ba914307cc1e68ffd0d1e07da44ec017033e0abc0df489b86ba2a32382c2ed0192095c44f8adf114222bc38286fb0dea22c4459863f0d061b12382c70511362284457865d04ca1914227901a8e0b229c45088af15be0bb444f80c906ae0d6c14a88a9116218fc21a86c50e0a228c34488b30c7a09ac44e8c0f0f1522a656f80c904ae0d5c6fa869d1be1228656f82ed113e032412b80170036007437c86fd0de622c445388b3115a1c1478586831f26192432588971152228c44d89c910fa11d42bd88a095bf0bb444f825706ba0d6c56f8ae3115e1bcc45988ad0cbe2b82571c2ed113e2b7c1ae835b0cba22b4570c24125692b7e12b83cb077e133445884cf0df211a44574add932e266c375899895b31bc44cb4ad798364ad2411c3cd10452b2e1e681f2958f032c4d64abf916222bc37b88a6957b13b47b74ab186ae13a42928fa085db0bb455883cd048a07ca475c35d06b223aa558c0c90c0a0bb2455c8ab10dd0bb61768874955f19044de453d849e1812176c3cd0a7a0bb219ec8df129a15fc4c442ed955e03241e583bf06ae005c0488ab105da093c19e8249156e298c4de8f6b0c86133c0e74a6394c6261255bc35d06ae005c9ba42ed955e0f341768ab7157620e40f94abb86ba0d6413d82b10ad227d255bc0c90c090bb615782b51ed60bb4183834c956b095c1e681f303ee20e42f182d7056a2aa2558cab1049e22b2558c0c90c0a22b2557c341032e063c0d180c904ae2abc45688a70bfe0f340f981f70bc60b5c45986ed11612abe1df8017012200741e5811b06ae13a41df83cb079a208c2664aa995522abc4c086eb12fd2abe37886f713412aa64ce899f0dda25f252fc8bd114e246452f8888954f0d741ac85e11dfd0fd61fa894c95472a8c4d086f512fd2a8e37d86ef130107ae0f5899d0dfa25fa550cf5d03ed2a264cf86ef1339280612b8937126a1bac37b8939246224aa411c2d703ed19a646d82b1126514be37b892a83d71be437d897c829f1a4c9478a00819307ac0a780c90a5e16ec334882294cf250c7d188d090470d7400b835913223e8c0dd4669829e14bc12081eb0cd2)) (q (ReplayFast.packedGroup 6 0x67c49680c91106052c4938361124a118454089288297067c496864308da19cc492857f119d032e507806384ae04b4065814d00c61bdc074814b1369053612781a30865032e096825700c61bdc07481cf06ba0d5c2dc89391256032c50086970bbe17dc30888350aa62a4a065c1cf00c6095c37b892b019603a40e7814d127104b612b80630dee03a40e7814f127224ac096814d8a3e3dba096c25700c61bdc0e7814f125604b40c88862825b073c0a7825700c61bdc49580cb82d6032c0cc88628197073c45a89110cfa095c37b892b113e0b0c07f87a10f4a1db409684b3124e2c2c17e825f01d2073c49c82570b72032c0a6922a829f095c03186f702d603a400b801b003a053c091814b155210cc435830d031e0acc45e88890382246412f867d05fa278c52f87a109a648ac9c88b7b0bc625d40e388f08297095c37b814f02d6064c0d181a110ea216443d885102960704430414b81960c3443a825f0cfa0bf4161814b0f42134c915939116f6178c43781c710bd053e0a7819b0346215a0a7c01700360074453819710d5018e0e783cd126a508c0e7893512160ccc031814f14d622420c6c64d0b91053e12b843312fa073c49a80e9133e0f2c1df801d031a0654463811b115e133425881c11f0a247a031c257039e24d4074899f066610cc1e6878b0f3a018c448818d032a231c45789e3123e1a3c574406381d2267c1ac814f01960334463806312d9053e485816b08f903a60e782570d8e0a645548add01d21bac49a814f06160cce0d188768617095c375830b22560c1c00b82a9869a0ac40db414f8532073c12b80e90dd624d43638add15520f34154814f0f4e0b4c0fc430b849e21da0a7c2570dd605ac0c981a10336231c44888af0196053c169891e829f19dc16180ff02961e9426e876d12da04b4259845312bd03a612b82990d8e2aa40e78937133a053c1a4847511260a9c185816b0326066c46488b1019603a4169875b12421e7433f82c28617073c49b814f05be095c14c86c715ba073c49b814f05521e9c554834906660f2c1df801b078a133c295845b09fa0c2c1a6824f01410d261998961039e24dc0a7825705321b1c064801b003a29b41b089890692011414883f585a61e121a4c017003600740d882d311be01dc3c283f517990cce14c81cf126e095c3638add0666093c43c43338d8e095c14c8add0482073c49b814f0ca20ccc55482a906920d32199c3cd07960a2c18383328693068c43c414f8532267412b86c706ba0d641a48fa313262aa40a7896108ce15d45364349829e258414c82570d8e2aa4064801700360d642338a6d08d601dc664414f921a053c1a48993053226742bb88de829f073c49b825705321b1c56e824115520f341e5835b0562092c2978605069a0a2c183814e8a5f05ac0c981a111922b1c44943498532073c49b82570d8e2b74554835d06b215a443c828704f6093c160c1a306990a6636382c105320bde132852e8533095c17b834908d22574064835912121174239847712d6252444784c905324b1c7be88db131e14b602a837f0f450d264cc86ed12f50bde363825707960efc1e2834905ee11e4239846d112611844bf82af12c2131c4b784f3121a13540668299104238443f785110ec50bde0cf834905ee25321a4c19f04820b0436382570dda0d244b9852f08ee067c482847308d2256444582991282032422e89670a5a241c1bf83a70f4514b61ab801700360d640eb80771ed90d2633b82570dda195c06486350a5a11e4239846d11121184157895712ca0d24481452d84ae1bb4160852d0cf21b5c53a89568daf11a41ae83590afe234c7d1857112b519e649f8469127514b633b82570dda195c06483610a5a24fa297c65d079a0f2c322901b05a61a4a296c0c906c218d423b82af08ba221447e893d0693101c19ec25d0a7647fc61d42c18d8e073c0648257069211a44938295833e11cc49683611249073e06482570636073c36386ef06922a242398469033e25344b083611311073e16081cf133a095c18d82950e9a0cf42c0885c838b16e40e281c3106a2a9c351433d933a095c3a6835d06b23e8c193c57510690a5616081cf133a095c18d85b9134223ac41a857710ba29fc43c41cf833e0b04064825713120a5419381ce852b0b044c480c9052a25fc193c473129a0d842348960852b0b044d088eb13261964157890d04ba0a5417b894d064e19cc23084790c2225bc4498fbf019a05f447c926105ea071c78b4327931215cc46f42f7931203241ca836112c2190c339833c8583095c37d82c1064e0bdc55181cf1ffa1844339852e85ef0c9c16080c908d2067c36b8473154e182c22e83170bc63ff491886e50c2219d434784d308ee19cc296867905ee1c14469895b110e255437c89148e0b0d8446b89831116259c48d86f9853a0714066837f04be29ca296c8d112762504442893d1226250c14e81c50c6e033432d840704be0bcc29646d7833e032426486f888570abc484432785820324193842b08d21c1436b8473033e182a36bc0c9246211cc0cf87bf129223444a085df0dad1efe26485df0f7e0d8446b857913051efe542895a8e0b032496384730c161a5c30886728c17254c4c5836112c510ae12b86fb01920d741ac8aa311e2018c17a89650cb610ac96382af0ce63e8c4b989030c86) (q (ReplayFast.packedGroup 6 0x12cc48b82d5114912ce3f392f104e6232c49188b3021a28ea258c06f002e006c2f3807100ea11bc43344a7930e15dc4c1447d9cfe156c746439b873611f2246c8dd0ade235a23ec3971a350a6614c887688570f3400b801b078a00741ac8a43147a17b214cc06f05311086484899712ba0a6c3198f8124650d261ae835b04ca4e9219ec99712d60cb4447430b932e263c2b7898480df21d40378878855309f492b42a786b60d6406e8450831b0a9c3354179854e0a7c49a41318c7218b4485406f80be1ba400b801b003a06343638179026201bc0b585290e5a11b4230886b10ce21a426a84ad04e61ffc28a406f826201bc0bc818d0d8e017c1e583bf002e006c1e2801d05521cb4435830b08da1184263886710d213cc25684d51cc90aa6098806f10a20d5c1ac83b300a6017c374872108b621dc43481d58c5a0cb2098c18d06ba0d647d182410d8e0f341ab801700360f141ac886f10ca179c03981d505521f7c2f9885f0ba604c419cce9f073a3aa2154c86f0d8e0d5c1ad801b078a0d6442c882f0ee621a41bf84dd1d360e8c75e41d58cba07520bcc05f06ba0d647d1872302f20aa2199c0fb120e250c2bd899082f3017c39387230562063433b86e906ba0d647d1824106ae005c00d801d076601bc029886f10ee21ac42882a709c6209c41888430e7e086c193885910be1a9443484d501da49f40bc886105aa215a193c5d3232901be1ab835900dd0c2e00b801b003a0c9a037c06f07650aa6437886503ab15d443b418d831a21ec1e2801b013e0284120865f1132179a0c6c2a906160f1400d80a1013e017c0ea887b0e121c3c2f1830108fe18040c691b2864f218c435817d10a10c46188892912da1ec448b431181da220c44087b1112106361e683bf06ba0d6c0c68f5c8617017c388887a8603073c1ad835901ba114428e9292839f073c02f893681d3017c07489a08587184437042a9855221d41e6936c85530aa443b82998bce005c00d8298855321e402f88750cca0d741ac85f90aca22aa14cca3500e90a5e26b89708327124c0c94295879e45920e0c711038109ce376827284eb04f4512425d87ba1722125c21d094d091618d8fcc847b009c1b3421b8dda5012104c3f10ac1078615a877083ab072497541c78a2e3c320e2c04b03c1068631f831080a30fc4028405f8d2a017a0cdc2651815065686690828327188489f416d87ce4f0a0a7c16b0f19052e1f6848c82630e8c63640ff82620ce2031c05f039e24dc07489a104561864031899881970d741ac8fa280cf017c43c4063861a197c1ab801b06b2093c122824b0bbe075403191ef07662532031c0170036275202fc25700be019c2198aa90196018c1e680ff156a44840fb40ff84ae017c03380170036007443b86f710d5019e03380cb00c603a400b80ff029644ac18382d30551052e127887a81ff2a34033c14b0196018c074801b1336116c0a7865512d6064c115806712120b4c16f891d115a2af412f8475111e0a9c06680ff118a48c42e68ef30436092447a88db0386082207fc16d01fe36e2033c14b00ce11d44474067829e052c12b80e91336116c4b581930cbe0324115861901962824316865506ba0d5c0668a6b0f161e3c3f387e308ce257420388210842134c34c8067067a18442a989848327032c074805f13360c340318abb0699053e565805f0196053c1218876829f017c06580e913360c34031834d06b20d7478089910562277a0a5c05f0296265c0a58949029e160446d414f8196018c0e78949029e0f3411e81f2829f1604334414b80be032c03180e904ae0d741ac814b0f263e8c4cf8a6d0aea26520a5c05f029623ac0a788dd11a215d446c414f91d6270447585810af226420a5c05f01d2095c4cf8a6d0b02238202fc0cb00c603a406482b5029611a402f819f08e6182c7dd824f0299017e0a58473029611a406580e901920d640a782f700be182c4b1890f258e3df422e847711c226544b88895052e14b20a7c0630196052c15a87710cba03241158619141211a40a786a70299053e03180cb056a052c00d83c5107202945348696829b21b4432836110cd052e0658a75029605344a48063019603a44cd83cb077e131c0a78a0f0c820f2c1ae835b003a3d7416f811f0d0e057c456414f899203220a6c47908da052c215814b12f618e44ae888f095a29ac3c787e308c249244b5414b81960ad406580630f4e2b2a065c0e9039e24e40658933033e23ac496892f0ae2073c0658257032624ac0a6814f07960efc492846d124e131c256814b0a26381a0c9c0cb039e11a449382950191032e0e7893504ae018c0748939029e23ec31c85b905361bdc4958193032a032c3a6419588b614ac49484a508ce249c13592490fc61e3a0c9c1cf04ae24d437b892b029e23ec31c80e91272134c27584ed125222d406781930e9a066c41081948337073c49a829b0e7a1fa20cac467124d064e0e7893504ba0a6c0c98911019e195412b81950fde49ec0e285750d51065606780c9073211020c9c0cf039e24d432a82570b7203a449c835d06b61a3c7ae91211ffa177c35188350602071c13a87ed0ade2084496864d124d053e15781cf04ae03a449c85b9126a23ac41a8a95036215dc42e40cb91d60c9a031c063055e032a0a6c19f125a0324238892706c211e4492414b91f6) (ReplayFast.packedGroup 6 0x90451e89f483d718fc38081ea86530f2c1e286d509e50c9e32e83cd077e005c00d801d0b8e06dc38482d90f090be632e89fc85670f341df83c52042057a152c067049a17ec55b419d82663f4208ac0670a521cb40ce8197022901161ac91f500890a8e1e69066852f06844cb4277803600741fa8262838709dc14081c284e7191c2644271916622bc379889e848f13044cd42438a5e1cc412b40fb86ba0d6433380fb0666241c7d1857b11b9086e10d8981052e232a10dc21b117a135445d421b89b213744b241e585aa02420d0c35d06b216042ba88db1f46263a08ac48501ab0f2c32687e081a3191c54b4045822a24fc02289251292034406a894b0dfa0a8412b81a10e0625340f282710f5e20ac27141e5924a019c1e68175116e02540f941a1924a24fc06a894b0dfa095c15080170036007439681a102f6500c17282dd11fa15844898f83103d06864a982f9127e252c37e8257054209041ae835b065e068433186ac83431eac42187af1056252c49e84d50c0e19aa06ac925031603544a9418b8482062a068c9490482011408a814d01a2062e38484b3039d034608a804512920534492893f12961bf415082570e0625340b784e310663dfc0f280d115f622da068c115008a24944a4814d02de0344033818b03410796033816b02ea22dc06881a1a4aa234411988e282df24fc4a589250dfa095c381894d110a05f403391830c1a091a0a6c241124a24fc1ae835712a61bd417c825701aa252c39682a1029a2214242817d0c920cac3d781d910561acc0c6862f0aa625020a6c93f12a61bd412b806707960d7400b835b00360f1400e814d127612c422c940309e624f40bd84d502de22dc356818b18c9053615082f90dea005c00d801d246626ec413940305ba303c48940d58dea095c38a894d01aa21347bf8847100e19dc788893b03422dfc0be814c83430a7c0a6c4711109035695c821b09a6135445b82a71279011608a8067008a03540a6830d0e0e0acc4a48241152e192431f8484829b011408a893f12a6252438e82570de206844a540d580ce090c5654045929a017c0228711129101164a6805f022a0114468814d01aa250a0a6c14d129a017c1398953127e24f426a894d0cee017c374894b0e520a9455384e311de209c18181e4829b25344a9867700be1ba449f814d128609cc4a58729054a2a9c27188ef104e0c0c42186d10436134c15388b684e71c8c14c414d929a017c06ac8f70e462522022c94d12a619dc02f86e9022a24fc0eb82b112920904391856d129618b40a68045104e210c193821b11de1a9445b4045a1f2063447e888501aa01120a6c94b00be1ba449e814d109220ac87c80fb036223f20a6c67700be1ba40338327029a091e4778095116d045608a894883871864115834c829b0c1426e92de822b09cc46881c312960a9408a86e90e4e1c6c3878925129a254c17c862d0cd620cc7bf910912820534194411584e6070c4a5805f129a04544a588d10afa25020e1c8d100ce09041ae801706b6006c32e872108ee117402f888500ee24f44a682a3019a196c31f8a970c52254c33a86891226097c17f8361124a117c12388ef03864da4787445f80be253432e824113fa18121b0c067077e005c12781a301760b8c048427384e6252c390908900be2532139c1d70ada1994103805f129a045407d420783ae15b403386e90e4e1c6c3878925129a254c150862d0cee19ac413883310863dfc95c832711de025445b84dd127a117c61e8884829b04544a6805f0e4e249411888ef154e2542098c5a71e9504560338241077e1c6c32385bb04ae2a5c4a986f3124a093c0d182e3203a273a033c4c504e604c408a886710ea09040338649152e13b4262820704ad04c62348130822b105c26280c90a5a09cc1b08477022a05321b0c52d04e615a422e8515022a105c27684c50192095c436860b06c21bcc4a54515898a09cc033835b06b21a0c7ce411589da131412b811510ea019c32385148ad314b420b84c504e604c4240452d84e611cc23a80670ad214b4323886c8a5b13b443a84c504ae019c1ae83570a5a1bcc58789868a5b21d41208067152e14b44c5456986ba0d5c00b801b06b20ecc0388fa3143621ba296c87500ce13261ae8bac898b09cc033871b10e909ce2648863002e006c00e886b098a019c29686fd04e5131612b80670d7613122b0c4b121f219ac31888fe8a5f2b7c49944c5898a1d6403344ed8992218a262c4c5048221d2262c01d002e006c43584ed0a5a095c264886310ae019c1ae835b0d5a2a5c32e887b10ee0be44dd84c510cd14b6264886300ce1bd443a851595fe21ea276c4c910c6019c35a863f04ae1bf443b44eb9252135449c44c99046019a262c35706b610d2260cad912f512ce31f8a96896319241ab835b098a10d2231c35d06b627d453186610532191c7b3429986ba0d64215856484e718fc43b41318192067c239814c80eb266c2e9898e80df0a3c14186b280cf01bc42d887500de179c00b801b00e201d423a847900ce04c439688eb115504c603780170036179c038807508c603c423c847510f2019c37488750e22011409884b105320f2c1e284f3054a19ac41388290f3a201c26084b3120209cc48744c187960f1427989651302212c45e8a3b01fa46443ae8919021a229a259c4c11422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd7400b801b034203ec08f91ef1c96265c07a864300ee406c7d180e9131e3d2c2b8898481f70d640228357023631dc048835d08d203ec3268f4b01d2406a08fc359008a0d5c08d81a118ee02440648e97132e190c22b901b06523a6c284897a82370e7406a40e9808a03241e683bf0d56171a068c04501a2032206ac357008a37ba068c6d308550246022835706b231e44a4839d18f9018e3e2838480bf2614543898e808b03441e6804506ae0d641d983bf00be02bc2e4805680bf017c02280d100ce29fc1e683bf0b8e2ada02fc04501a2017c0e782e500c62adc2fa854d01aa0e5400b81b701a2017c0e783cd06ba0d6c04880d100be073c29c801b003a13fc38782d90f0a30fc6148359269a00044f48c2081232a843964063808a019c1ab8359076601ac02982e501a2017c0e780d5072a018c1e583bf21fe005c074852908b6024434381b702360acc1a4834b17d1046e068805f039e1ba445193ff114a22bc196887c8123034402f81cf00c601141ca80d5054a019c1ab8359076601ac074852909fe005c12083cb077e43fc08d80911ab1046e29c80670102009c7d589cf269a0acc2a68cad203503a600e80d100be073c1e583bf21fe14e439681bd035203a408d868702be3eac1e5801d0236057c08f8d7081ab01141ca80d100be073c03183cb077e43fc29c83c506b219b444d846108e603540c585f509e6207409681bd21e6356401393331c0d04b6068805f039e19b4022889b00ce29fc19340d581a2017c0e7866d1522226a031c35706ba3d2c2d3864d01a2017c0e786e900ce0d6c1ac804508de29fc1d9846708da1154029872d0e660cac32f88eb1eba406c33a8435094a018c06a88811396247a06ac0d100be073c3748331107e20ac3af80d5025a25f449a817d112104b6068805f039e1ba4316818d0cd60a8444140d5862205e444887b11105018e068824880bf034400b8063025a0114172805f036e0b7c06a405f80be011417293a280bf095c02f817300ce03441df8345049e0f341214173808a098c0b9806301a20f341df835d06ae171c7a5426388da018a12bc06301a2095c4ce846d0089095e0688063008a0b9446f825704c615f44c4426386ae0d6c84f4257879604b406883bf099a0b7c02281c185ca098a096c06308ce0112074c47f24ea0a9a031c12d01d20344031871300be07044cc41e1839217ba0dec25712c222c4257897e80c703a409681bd00c61c3438886e903c205ca12bca610b96228a0f0cae50841018e18680d104ae070421981e1137a018c16141c18a7a019a0dec12d01a20d141a0805f0c0a2662096c0e901a20a8c0de8067032e0f2c00e818f02360efc0d184c705460f342e385c90e22070453b8257025a2afc4b0892112fe3e1c46442a380ce0f341df824f0b8d06f602282e501d2078406881bd0e2223ac02f824991be26742bb8992837b034454840e981a2019c07481bd0e4a1c9c0228a7f048f0a644fa41bd808a019c1ab8359037a079603583b2837b03440cf80d1079606f490680e90e520b9412083cd03ca406c34982d304c5079603380d101d20efc0de8729049e0f3400b81e50c9e0b7c04882438b92273a0f2c0d1037a03a4394865300ce093c0f2854d139d07960f2912a837b0344074866d01a203a4108872300ce01b417b80171522226c0de41e5877e005c0f2423f8b8e1a9c0df419f868a03a20b9c35d06b20c2c7d18a62823f225c123817310f903ae1ae83570711034600b80d101d6047c11f825706260bb4844819f249908fe08f80eb047e433412185a709de1aca121c0eb01a2047c11f8249048509c6253857d0ae6264211fc273047e011208fc2e3023d0926124849f0c3109261518248848f229c44481771255047e123811f008a019c1df80170122273c0578210848f011412382e5002e16ec0dd4247848e188c17c424781d6034412386b904ad047e022806706ae0d6405683b281d7011423980eb003a09c4022801705c2034417385bd04ae0efc0488265072a0f2c1ae835b05b61aec356811f047e14e4294815f1f562fa211fc067002e08fa173c0170c9613240dd82e594fe019a138c2e501d508fe53f81ba83d724d411988dc81d70d5c022835907660114033806d00a607ac23a80d108e6119c22d832b05c603ac47d890f04e2242a075c23f105220c47b8873f01d509c637982570e36118a075c27102f203ac61d80cd12a909c63198890847f08fc31e827102f2271c1734271912a22441388882847f257c11f90f885cf0b9c49a888312520a6c42742e794ae0b9c427889504e22242173c97112da09c637990f884230d5c1ac83b283d7084434481eb05cd08460f5821105cd08fe4b1895f0de6249a108c27104ae084435c8056842309c412b871b04ce0924068806706ba0f141ac8211159608fc77f89f484e3099c12481eb01a2019c1e685bd15c20344133824903d616f41388af5077e005c048832f13fa1b0c6098be9025230ba197c6e90c09092632e863f203507ae1e5801d03d60b5c08f41eb877e005c03381a30e3e02440e18045072a0f340f589fd0d8609fc14582c1049e2fa40af92cf0b8907ae03381a3077e005c04889cf0492098a0d4c35b06b211fc0d480dd24ea1142068c3cd01a2461c0f940d1808a019c53f81eb06560344531432b802e006c00e83590506) (ReplayFast.packedGroup 6 0x2420b9d3b71ae105be1eb91430e6905365a2842d24521ac426741318f06119c39a412d82961f3208fc26d20f9046e7fd8dcf007627a46ec40d1890a034424141018ea21f4c3b240fb815e4e2c68940ed825e0b2c9a740eb815a0272074c26d24350356250859e81a3193481b40cb8fa6475205ac0a9016903261d1810080eb015c73d406f873639fc1d28d1880d745040b64069802e074c00f4067802e3cd49e886e280c70f4c1fb81b480bf0f8c031883a808b35ac6dc401d94461cca00dc3ad2489005e1ac801706ae0efc1e583cd008a0324034806b0cba0074315801b04820b9423987150e12406c349846d098e019c35385f5218e01bc0db401b803a18ac02f85a71136006a033c01d00ce262431d896080cf007431b863512b1017e00e862b00d619740348045019213bc80d805f130a226c355846d133218dc4ae405f803a01ac034863b08da257200ec06b008a032400e805f0e321c54499405f803a01ac02280c9079a0efc00b805f00ce1c3417b823e80cf007449b805f00d61974034804501920f2c1df835d06ae0d6c1ac846d08e619b423084c7124e24ac3978929080e12b47ae865b083a3a646408c7f12221f7480d867d0e8603442ac8565125d017e0358069008a03241e583bf06ae0f1423987230e1224ac49b846d08c2131c49384eb09e612b4756401d80d2007414e829f05ca01ac034847910fd0076065806b0cba01a402280c9079a0f2c1df835d06ae0d6400e82650c8a406c02f84730e121a4c23684c700ce37d42fa856500df0b6480e82cf037a035427483871d31019e035806905ca169c571405f803a0994035865d0c8a406c33a831b00d20114064835d06b611cc230872f065203447ae806900d611b4239846100be196c1ae83590aca0f2c1df84c7008a0d5c0338eb11d3e323475a8439087601bc2808ea880df25d448c855f0ab230e2033c06900d611b4239846100be196c1ae83590aca0f2c1df84c708f201141ab898f0ab6155c2ae8c751d363a6403389191112255c17980cd2735019e022835706b2140474b405f86ba0d642b283cb077e131c022835712de25544b28969095a3a642ad8eb0803701a40338a7f0036017a00ec1c100d1006e035865d008a03241ae8017003600741ac8299147a159414186d301d101ae0348075019601bc02280c901d61cac22d835706b201ac1df83cd023617046088661252e1b4c80d862b08ea0ecc02986e9067903ae08f806a80eb01ac065806f008a032439988eb0e5901ae065806f00ea01a402280c90dd2019c1ab83591322264c497862d054203ac4ba83b30cd6014c0358831111a1cfc0be919701da2304180896881d701d44c8806f125e0a8402280c90dd2032c4c9862d00d2116c4b4866b10523e344d8846712b5032e075811a80df046c02280c906b203ec38e806f025a032c7ba8a62825b011406480fb0e3a01d44c740fb8236011406483cd077e03ec38885c681f701a4033835706b2079407d811b00ea01a402280c90dd20d741ab83590766014c23384550e5217d42b28991132622340ea896881f7046c03a8069008a03241e683bf06ba0d6407d85c105ca17d42b2827111b103ee07d804500d20324033806d025a1c9c123412d823601d402280c907960efc1ab83590e52131c2fa819f1be237bc94b8dcd0a1e25d208fcaa71595046e03482e5115104561a2873281f70844034407580ea155403482e51199035602283571bed01d603a855500d209c4172848c80eb011406483cd077e03540eb807501f604542e391e9054a296c0f583cd077e171c02280c90e2247a44768276822b03540eb827313bd03ee2bb80d481d7011435c80c881ab01a402280c90dd2019c1ab835900ea035412082e504e617d41d988df11ba23b4035862d10fe063441488070b4e011406486e906b64a3c33a86a081ab011454c407580d2019c53f8ab680d301d402280c901aa01a407587230e420532075c07506ba0d640758fa303ae0ccc13980eb00ea03544a580450192081c06a894b01d6075c03a835d06b23e8c1998357036223f414d894d0c5a01a44a9867700ce093402280c90dd204543358829100e49643508131090901a606a807506ba0d640758fa300ce09340eb804501921ba438887090e1e1c0c4928333129605bc4a682a100d23d2431688e30362072447e88ef04d608bc21e40d586ae0d6402291f101a903ae06a80fb01d60e741ab804506b237b2075c075008a0324374835911a2252c47b857d1286250455388eb252e23bc4a985cd0bea0c0c0758ae5129a23f48c58a65109103ee03a804501921c8c0c58721029a011406480750e421c8c0c587150cba035412083cd07960efc1ab801700360f141ac91ef073a01dc33680f508e2119480d90ff09e61a4c74c8e9b037a086c0868a7c81d319b480d4091a02a36e203ac949052e047c0488949008a032403383cd07960d5c00b801b003a0d6432e866d0ce211dc22e870b0e2e406c8f7829908561a4c03b80e900ea072404a830f1ec10246048811b023e03ec02280c9025a19b480d8173079a0f2c166869282e70114064812d0cda0f341ae835b154104b614b8948823f2524022835706b231dc1ce8c7a8237198c23d40fb86b60114064835d0d5901d603a88f481d301141ab8359067102464a4804506b20d5c08d8c770122)) (q (ReplayFast.packedGroup 6 0x2b402080f3005603d43b4807113a6078c7e741a5873a06741f18ce121a633742ad8cd51fa64c9421b861a8013017c1ce837d0086002405780ad069606942ad8348834b134c1ec84a50b4e010c5238a130c061ba429386b7146e292c0818a4d09aa1da451589d301ba1154228849321fd040e86487110e12281450587b114910026252839d033a0d445e18bbf19c2434c66a932513d21f4c3e8800100121edc3e0814b264e0d94875863b0a761f3202fc37d0086067402f8103073a169c277819d07c62f146708cdd0ab60fdc0ad917113d21f643e88035102e1f04645914f21d6080464e84370bb6175c363858909ee13f429083c10932126c30192d480bf0e742d384ef06fa010c0ce805f005602bc02080ad01e60d2c0d28da917f6156c98a860301ea4c5c29480711b0a28dc0f193251f9e1f444e987c109ae43aa0d2c37d00860d2c05780ad008200ac1ce8501034a180c51c8a47142a119c07a847308b6288403889a9149e28b42b7843b148226b40d889fa834b14041be834b015a067429481a5146d0d2e01590c680bf0e740ce83e306fa338466d855b0a0212248b7805f0fa61f643e8800b0ece205c3e090eb1eaa46cc1008c35057e176c36484dd19c604242948ccf02a22b32034c0691479081610286cd0bb50d260ce8d5e867b43c46c34339833a354a130cfc704c242ca199c37d0b9a156c3008b831e7a2be2181c0af19c10bf61818d8a831720ec3e887c10fb2205c1ce83e30ab6162c4f490eb0baa136c006410790761f4c3b38751073a0f8c1a881290916093c2088001000a017c8e581070ab21a0417e818a84530c641144331816245320e7c397039d0cbe8e39346865b1a543f984b481df03dc077904e8657143c185c12b26850c0e8348ce085b70b6c66e42f78442056407542db849e405c66742a790360a9c81d42d987c60e7c01182c383f644f2159c6c322f506761ce819d07b60c2a0cec2d9073a0c0c159805305ee0e7418182c305b200bc195819d05b50ace1ce830305b20acc195832d01563d0a196cd3b02163aba159c39d060613bc16c832b065a3d0c1598c8302f10cb6195839d06060b6416d432b873a0caa181c32d015e0cb416c905706050cb62d3805705b237c4195c9f105850b661ce901505b104860628120865312242808fb125090c9e4f48d1e862745b46f441af8a4a06ba188c0571bb90c2e92d82c38616473c161430b85b23fec181ccf122da3852161c2d9058637c217cc50f00850b6616c82c305f2473c6de42f986a20be441d87d30fe60df41a883e30606010c28784b7082e493c127858907ae00bc88d8f0303ee01b4373430381663cfa17cc0a71e8637d40cf82f885b30b64672916d1ff6372216cc83b0fa61d9c3f982c307c60d441be824f0b120c0c1eb80b50086143c25b8127082e1cd40f9901d03ee3cfc15f82d92162404c04980bd023d0c0e675916d06033fec6fb42f9a33a37da161c2c30216471467842c3a4e647141be82f900860f8c8a487d30f6e0c044f4800106ce14e4657850f06a233941618056860347141be82f900860f8c8a48caf1ff633da17dc5a700ad0be617c80b7805e02da17cc2d100ad0bde709911919e10bce82b8eb08567042c2d384ef17b60aca176c49b02350b9e898901c85cb080460a42e18b4246a216dc0571d5d005e01592bf26f2005c81e429b85363622169c63110523e3421142cd804a32a2163c0af1a790b0e3f990f30246093c245858909721a5412e42b382f23d0a153c1430d8e1392152c3f903c90a8e96485d4853b14e4994429b9b66055c02b40798d7a01e214cc11b032643a214bc6c3245a04fc010937a84ef35a46d7835107c6143c20187d309121f6c3bd87d10f9e1d9c0939207028e04149be931284e7177475c42718cb2196c1c0426b82ae351a132c3dd2669098e8818f5884b700a405392c284af1644127c07f2275010e0218dce81f7009c84e404381f6010a048c20126f2370a021cffb0121005e00b8042849b005c518424b802e28fa124c017097d091e00b90a08487005c4db40df802e037a11fc01713c9072e00b81ca8437005c7924211802e44320cdc0170335081e00b8f6883cb005c80341d5802e3f9a0d4c0170d09068600b8f26823f005c782411b802e0f4200fc017003d02460ea81e51c92162c08d80910352068408f85a700fa0f8c1a890690762390c300839d0ab628540cf89eb170636e47228c3502c60fdc7ff41e583aa068408d81a9023e169c1d8860104da0e74593411f9a0a344c1ce89e90002047a0eac1a10352046c0f281d483d704a46dc41e58762411c6eb41d587c634446828d1304da411c1ca93bc80c7018c82141d3858e08840fa41cf8d8606f20e0d2111cd506f693287d304b506d6061928e835337340d081a901f7415c08d80fa8353009c1cb811f1b9506860488d4e833f4cc48b8418d889e41720c5d0230b250246939809103163cfa048c091233a024408d8a331a0d062e08d80a719cd02460488f3f0316169c02b8dcc831702440c5803105f6092c72c8e730c0215ac98a418b831646fc2ee8e508317024408d8f431a21024608d80a71a26062c68890ad1a0e046c05380311a1202449168d0c81230d4441d80910fa1062e08d80a7179e043c0bcc017005e3d548d989f70132024c4f2801f0d22104c9474091a40e) (ReplayFast.packedGroup 6 0x36c1cb803f001202e401e916281b7042c0048397007e02e401e8cf500120e5c01f8149007a04a4672837d235a010c058815101b60ecc9fa856b1426156c01e8cf682930df400491ad00860e5c05c822b0c3200f48d087510fa645bc0a493111a81052600491a1072e1d443e9916f06fa46b4021803d0436036c9888d42807f00f4004803f029206f667582d91bb9052617d803f807e05240048415252237d20a4c03f0292042c01e8cf08293002401e8129021633d49488ce4807f00fc00487a9020f00f467540718f52002201ec0af007a0524038800906fa41a41d88de302563cb4021403d807a4c5c038403d829201c4004803d03f60df40219069277e3fec0834149829247dc004808300023fec4f48de8829300f41f18009073a01a2096cfa105c237da038c0711bba01c41ce803d07c60024161800123c21f443e083850ab60c02038c03d224a0022034c1fb0c1100f6057806920d200f41ce80710b9a1804015837d0ab604b48638b8300da073c6fa4069807a01c42e68601005600241be821b03d201a4021412d8b9a0df48639314807b02bc907803d00e213bc015812d183a27a401a8f5526524afc227801f036a40f2096c5cd00120e5c01381bd0d6e180c9938539222900fe9ed8008807b483c1198071001201f41f1835106fa0e744f49171006a00043e987d10f6e1f0487582710536010c01e8df1185602b48a78fef047a384431d853b025900f6004829b007a4a4420a403d801204a41f1839d22e21f443e0827121d61f6439d88171fc21f4c3db89e9000244f401e803f0ab601f41a880111fde08f40ef84a9083214ec3cc85911e3a204c3a1876f0efe07f410281490e6e17440ed82390542161214dc16b04e74a446e1423380e2086e004839d13d245c4000914083d304ac709407180e207a470f905700e107a690790571bee07a40e7410782563852038c21b00e241a4038920f0012384c08385a12352371a10dc071241e387a0e7c02b24720022038c1cf1bea073c03884ef1bee16549b5854d0a8e0f6460e90510435073e03880570327073c004407189de0df4038804321da09cc6fb802b001202b402090bb01e6078c0c98cc31f9e4ce404f85390337430c8e09174832700249ed9339025214e47aa8221005606fc61f819b1b9101c60388ffb04e501c686a8df7001246b470a4009833a3fec038800902d6055c6af4071853608cc0ce8ffb0b4e01c40c983d3001205ac1be9069085a02ec151429b9ff606746bf82330b4e01c40c983d306be1294004816b20d210b482c82fd0176489c3008395106e288429c81dd0fb2107c4f0873b0fca06c42c387410c6627ea119c1931ff601c4004816b033a0a6c0ab823285370a6c03883d31ff600240b5819d06fa41a421680bb219e0a8e91386010ab64a5c523429b80e23fec0ce8233a1a636ca0c9c193033a08cc14d8d87033a3fec0c58d8a8537169c7fd800902d606741f182e484670ce47fd819d001205ac0c983970536055c1198cc71b5d0a6e7fd819d001205ac14d82a305da01c47fd800902d6043c0ce83030d6e4dac9a585990b2e45145f48ed08607180c88a42ed8a72281a151cffb0691064e0388517032606741ce807109223fec004883b0fb21f4440b87c10b4e05ac1f183f70546362c172d3970466015a151c55b0b160a8c8754193833a3fec038800902d6043c28b849105360fdc1ec8079100a046c874819305b7109c93442cf8a4628e2146c493251d03e6947936a80e301c40ce916d0cf501c6004816b073a06741f180f900e2336c8a483f70fa61d9c7fd8ce113d2055c01a800b01764adc04f92a5199d01c60ce8d590012143c0578ffb059e1774300839d033a357c6a9828d00e10b3e004816b073a0f8c8a487d30ece06746af89e923664a4400582bf1a9a057c85840f981f206746ad423785ca08da07ccffb01f1040e020802b225a040c00f42778cae196c8c2410381ae403207cc0090a120e74202800902d6043c0ce80f9031630246d4830319c235fc00b827681f300240b580f90a5600240b5819d0466040a07cc00902d6067407c823382ae0c0a0efc54308360d8a07cc19d0dd20e74004816b07c60df408182cf05363d548d98d5f040230d42ad89e901f200d401f82db0056007c06b89d315722b44561806d0e361c9c390846715662b545608ad3159218dc11981de85b702ec1d98a12859f06740d28cdf1b660a361d881a50c020e741be855b13d200d41998b8303ae4a5c7f6846b1f8d06968238467219d040e081819d001214241ce816b07c60df414d8f55040230d46af855b01f228dc04a8acc81f31f443e087d9102e156c07c4103833a0024284839d13ba180466f807187622dda004cffb033a00246af4063825e0b3c08e400980120df402181030c0201c41be916d00c600ac034c041015a4c5461a85650ad601a40758625051a0544063406380ae06745e08bc519be335441d858b03161f4c66e880b0a36018a038c071020702bc64e819d13d245b401a8cdf229e062c66e4071833a015c0818d8922da062c19e807082074c5c8b68071833a0f8c1a88cdb19be0e748b8858b03160b6c3e9405f8b320bb2004c009033a45b46af40098b4e13bc1be8043033a017c2528009034a43c405780ad069636bc5ff93150ab6180c37485270d6e28dc5258103149a))) (q (q (ReplayFast.packedGroup 6 0x2e74191825f0406196c0678774807b0ffc12c85070d92102c1ed86c90a0e2eac20783ed05a22eac0008a5319ae34bc0c88027268604a401e440f87c649da205cbab07da014c1d2923f171a0f8c1d943ff8dd243541ff83d90efa0ffc1a0c34104b10ffe37490d5062a096428386c91756000452980a903220664556927707c6360474c812917b238a21f1d2510aaa09c20dac0ad03690f6e0568a5281d703ac16890b51aa10d0628383fe836b1b949718159013903ae12c85070d921ba486a80eb07b20f8a075c0eb04b2169c27790d5068206d41a7807d0dd233a401580ad1e5a3d4c6f183951bbe431c2d7933d0b124b8c0f941b58dd202bc05891b9036a4b8c3309353267a2f5a1a0c0270a0e0fb436486e921aa0e9410a933326861f4c3ec87d50a72048c3db88170ffa1d242e190c321be17ac34a8bab251208041ed40eb84b2141c2d384ef07da1b2437490d50682102c0578c69015a0104079802b0dd23d4c85d8f3d1cea078c99e8fcf25c603aa205cd1717a606d21a0c0232686048c2f58a530162377212cc3f5142e435428383e51bee09641688d5e84b3009c63583d0836b02c48dc821704260d0412c8f2b2702430402490c300ba047c35781b4880b2eac9c88b6487ff1b249d443f5a1aa38321f1c77d27510f6e37f85db0aea15bc1b34315a1924b8c9ef42b385660c5437e86f5176d0c561598b6b0de22d9a08ec12f023906de5b08b890de62e32032c59b24261afc3c8831500ca06da1e8d343079b38540948dc887971b9436f82790c223e6a1a5c34b208d0f1622e847307190d76221835c81c3030c8a980e0877f0d946fe439d9472293c3788a52859b0e94166439b87d61f1a0bcc62302f10d761fb835c84df1534137439787b23be2072c20701c909c61f9827080f30f6403c43898a8e30c21c3c03327c90e161d389d0870743546504381a1aa43821b2cd55025236fa1b0c27f051e07ba1aec15b211d0d6e0218e5681c3111c07043598cbe1a34314840f081612021abc80f1d850d2e23690ce86630e5482391ee84df09bc35f8652864f011c1d78f6485f70bec19383312732397a179c2d70b8d0b1e5d382f31751037e13c827b0056011c7f583f1058e0ebc88880de869312644a742d785ae46ca19ec025004e333219cc38b009d0cce58b86ed0dee2c62198c50b0a063972193c5132422141c7324315855e19cc0dc43138ec214247474303a3520502180ca4f14a61bac52842fd97562ea43778b64809f013c897829285f7070470740df87e2011c163802b00ee3e7c06f900083c327b415881e085e71bac5d542ed941a293c3798a5285cb036400f42c387e20b0c9b74231951629bc1188a8285c30ea467c42d9962e2a7458142c78cc6469a14dc04d05362f420f0c2a903c207ba161c319062a17c20f0cf0903c10ace5d58ba70de62d92151c3a9074634aa150c5091a1907065dd81c0853711541c94271809a2f4422d8392847b08f4576426b8a1e4ec2128c151207508f658286ef160d08ce026918d21ae02ea10dc7d30ea2491a106c31b26c9082e245838e840b10dc26f41fd9f7a3fc20f3d3d70141077e4ed809e839f0e548b741c5a79245ba0dec5130a123b3a0d5c0f5236106762a68628832730a4612862883170c942888182829b10448aa8db8829304a46e0410b864a14445b240098a8a046a000c10b001200041be8f2103ae052462980428293000400481490f52042c092800122da40ac6e44149a0ae042a096cc6b1b75042e7fd8001062600242df8001873a0002042c44f0b4900fe89b903d03e500f65ec8ce480030004085812d016200fc019810b06fa431c0a483d3010a169c01e800900fa0d4467b91f3262a121c13a85fc8293042c042800102920b1c64e8157007a083c935818b1a7105260858149000202c4042803d06a233dc0cf818b04363394679812310010526000812d807a055c67b410ba0ae000206dd3011a810216000803d19ea00fc01e854f18b642fc867904704561864019837d218e33dc5e681a508de07140ab8c9d0682499a000d25301b60024085812d010a000401e800907c60d448f087d10f820e0c21b81491ff631ac67b8ce50b1604a43dd8cf11fa633ca0a4c03d179a2f24091803f00120df40218125214a33941e98497029904b601e800903f633a2085c0db007a00241f18069010600047fd832681b700f467a89dd007f47dc06d839f07c645f40968009007a036c085803f073e00ec7f981d718a606f2096c19d001200f406d810b007e3fa40de8157025901c62cc8ed0807f052401f810b1be900fe01f83d90566042c03880da8293042c6ee80db0b7e0022085c10b01b5041e1a0820f041a314c10581f303ce0f2486040db820e00241cb803d01b6015c05c905704d6351c0588397007a0df42ad83b3142a284c2fe8c351e7a094206dc193007d01c68b68df6807f002401f80db029201c40d587a9039e3e5c0edc1510829073e8b68eb08357036c038803f02ae0bca038c009007e0524038837d073e0f8c8ac804301b6073c058812902460ffc8b784ff06820cc40d581511c59073e01f837d02920e7c1f1800922b2010c01d87d50e923fcc0eb8c528293041c06dc03f0456186400483970172036c0a48071039e076c0588cc122da44e477641db872e02e41be81e90085073e85a803e8293) (ReplayFast.packedGroup 6 0xf341b5911281af035c00f436b901233fc1b543cd8b16444c404881122ce0dae6c7855b131a4c1a1acc3ed0f9e1fe4270908d25750c8e2c5887322150bce17d8a3881bf168475b8225105a012460a93711de901ce6f283231c3201cc05a8e0901be000403982f317fe36c45fe8d9319ba14a41d5924517a207741d48ffb089a2be44f681cd1f8a32ca179ce0901be000403981fb05e60d641d58b2686b307ec7fd836a85e700cc0008395075234c4161c04d248a007c222844d18d6031a06fc073257a386406f8e09000201cc5cf8d9313ae3a6a06fd31700e70c8c70480df021e0f5c03982c31ce231940218d0f075607741d48783249e285457c864d08520aa492a905d07e649142a4845703510b0e70480df00e600c408782c30a1e0bcc88e8e1085e7000492d8ec485870f5c17983ab07e601349a98783249e491426885490aa2114c22c90b316ee06a41d48d4480e7043c1d8909b0f0610a40398c65031901ce1d8909b20d200c49f580011d8a029c020850f00e611ac51c425f88a6116452e40df9c32382400080df04be02ec16f81fb13ae3a6c69393831e71097e06f8e090002097c6c38d930746273c1d78a1484bf382406f89d71be5037e704800101be02ec12f835903f60dac1d583f3231a2f441618f3b1a1e350c12a83e7263234e21b5cd3106d63b3212fce0901be02ec12f83598002364c66e834187564c2212fc3f91c12037c05d800104be0b0e0fd81dd07523ce488290d884bf3d1c69841fd83fa3f7206fce09005a41a412f80df20d2011c1d8802d17a2155400f82c31ae636946d78bdd0fb2205c3a3820103da035c0f842c3a0d238447f190691c2207ec03e8bbd0806287c98c87d3000e39bc3a8880b25621fea06fce09005a41a412f810f009f011c1d88f9f089a11141f8838b009e10c422c859d22520b0c800404f87620fc41c5805125f60f0c06f82c3009d0c8e02b8df28617103484f93e308690bce0008dfe85bf015c6c34289a02a38b20d4c1a908a61ca434583590235097e02180011d8a364c17c81fb02564b0498c87570ea20ed41db8fcb0fa6474c71142538d7628a20f2d20903c909260fd89f2845b009c0fd908524c506162348473249d05c67a881a3060103ae1e68d5e80d703ac7048a1702e2061403580eb007a1ba4295851307ba37941928b650b360bca0c2ca1701d608b46ce803d1cbe01ac744832521aa3b7c75286e905f614ac76b840516ca04ac8de86cb153e1d5417182df05aa1de45d48b5316b229540c2422d942e08b486a80eb049237cc0b687d30ea2356c8de8e1084933ad46d78ee90746448a116c03d00d603ac86a8d731cde3914727826d07ce03ea102c025040901ae50b806a840b0e9499940aba1324682035c03d0dd20bec29580ab00d505c601e80eb1ba901ae622806a81930e8c5bb406ba1aa00f407581710dd214ac17d806b1d4a3b5c6ce8c490256009c06486e921aa4e4454f82e30b862abc16340c9a1aa08b40958b650dde1fda035c0c907ce08140358da51ace049c24580af19ba00941d2923f26661f4c29c87f317dd01ae013806b0256503a102cd871d5a04ac0358023015e349a064ceb51b5e3ba401391550ea21f4c06441718dd20bec6b98e6f1cbe39947278db9004e0f9c06740eb942e03ac102803d0dd214ac86a83f50d92142c0b8422d8dd210145d5831b1f1e4b8c5178a7b04a5081601e80eb142e1ba429582fb21aa398c3648171862a2eaa075c03d0dd2435408780eb0456097c1448325040a1b240b8852b259a08b49f4827f05160d345b542058002097c86a830b040a380c1f983dd0b3609242e3431fa6a6328a185c0eb05120c9412f822b0a0e00f437490d50a562d9415e901527f62b3c0a38dc88513141c01e804305120c2a18cd3e90dbe1a3408d430b807a43546ec425f942e03ac01e86e921aa14ac12f928302e21f4c36487511bee357c178d1bd1c29097e283804304be0a260a4927684bf141c6ba826d166d096686a8de882e3141c3748170845b4b3409f915b045903ae50b80ea840b0f6431340eb81d6141c01e86e921aa14ac12c820504be37a2102d0d5040a392212cc5070dd2096412f85070156357a12cc3e50a0e010c12c93c684bf1b240b8cbab080a1b9486493910dbe3e3c18f831916b219d45178171159d02ae0558a3882e3051c0b88fb9000229743d0846508e21fac5ce882517210966201814987e6013436483e50a0e0522102c6c907ca141c021804d07e6100c0a4c7d1040a49443e782010aaa07b48e8839281d7285c283803d0dd2435429580eb0d922eac9c88f8f079628ba075c3e50a0e00f486a8149004e03ac748830b1c9103ae01383e50a0e37649a1812b024a03aa0a4ce531cfa3ac4057812b1a52008c9a140eb988a38e201eca17252200f4704803d01d60b446ad40eb807a37cc07583e7246e1f4c3a88e1123463712075d0d51c35033e0949342807b285c067803d05a2355a067c259007a4a4470386c90dd24354281859b03a61b945d580cf02922ab2067c19914a500f612c86c90dd2435428380eb007a097c37290c90dbe4b8c14482f102b2188433a81ed08a21494067425f868200f2102c3f3009a141c1f686c90fb21f4492888170f9e155483583930772081201ec6e921aa00f4101d0c927d24b8c0fc40cf8dd210145ac8b4b159e)) (q (ReplayFast.packedGroup 6 0x5a0a9d35318f104ce9bc8fdf012a27ca042c0610002015c048804f015a04cc0428ea081a314246e64091809e024402b8df4817b375c8aa8d5c8123013c039809100c2015c06887bd1c9a4a0c3e887d30ece000474c802f009a3fec00f8eb1017a162c80a8e2b028e4e4c88088c302460b9c04a887281a3015c030804f012201cc0c48153005e3fec94287d30412013400f80bd0faa1d243ec88170ece1f442448501202a09242c5800d01a206f4129920712f20f8c138855506b24aec26e822f118624c412393fa84a7409467e42499ca64ecc717420980020f940218e9f0b16405471481471d09054e0538152831301cc0308091041201cc02782490a0202a47a28a390312424a124d1ef076602a450a42098166054e4398871065e424c4f981230b560ca2048c1530122013c02b819f800237b20a9cd5702a6024439c4153809e37ba099c02b1ea5024602b804f0122354a068c8e911ce1fea048c09100c201cc0278df103f601f41f2850109124c6450f80070ff62e7c7fd8e528123015c0308073009e02446c292850faa1d243e8848919aa3fec6c5858b001a06f4812409180e6018402781fb07ca024456d8d24812301f41f285010912287c00380230ff63fec6944061809e015c6f7404f809e024403080c780023802027c091009e0eac92787830c9a00c41eb80d11c41013e91180911c260184063809100e60a1494287d10f9e14041f283ad03520eb45e885e5003611349a9802d009e3cec01f40df808e3e7c104844502a5031e063809100e6018409980bb07ca100c3e883ab0f9e4a9c50a8489075234ea063c061012201cc28085091dde031c733409181be473c04840df8122037c018922c81bf01cc030809101be0f5c05a80431ff6067a0dec003000e0cba0cfd2830faa1d240008c4719da067c0ee83a92615067e00083a91c0637f40cf8dbe831b1e0c39a8417072a0ff206fc09124b6018404880df07ae063408e83ab0a560b845bb418d823a0bea06fc09100c201cc0548f4d25163d3c1eb8a390a0204741d593091a7d0246030809101be05ce0008d5481bf037c04881bd00c201cc0c6802d223a0f9400d843702e635c420187d10f9e4dcc6b28dab235604720c6c501075a043c01683e500364d4c5e892850fa21f3c0d485e502063cec226803e8123018400081fb037a037c03983e50122010c98c818c8123037c1d68061037a01cc00d843704920f9412984030fa61f643a8881703f6021c1d68bd10aaa043c834804f1c2a02443a342538a1241a46e9424997a215540fd807d07ca14042449319250a287c3e987d90fa2001c8e38fe10f9e0d642c684df264606a4182820109ce1b3a0ded31701bd06368348dfc81bf0184039818d037a000405d80df19c60d046cc40df800202ec4388249008614249418a390fa2148c6c8832301be365a124c3e507560d046688509250628e43e885230f9e336c24492a682e714240b941bd80c2063400080bb00e60f941248253008634dc0de82918046287a129c07300c2063405d824903f60f941d58a15075234542849319143e34fc010911c849307ec00083e50492010c2849319143e28e401185231a5d09264388873075628541d581fb07ca41641d4819508061f4c3a8808719f633c47d491c6832b1404150418d80c20634039819500023664019911d1b5612241d58ce3075225144a391f31ff636da0cac061031a01cc67c83e5032906a6922880303d90636039818d00c1047e866811e831b031c129852907ca00040c68d2f1b2206560fd8ada831b00040c68c6b06c90636280897912ee0cbc19485ab166d031e01983ab023a0f04063411d875600cc1bb83750aa20342063d245089a11145e887ad07e614a41a2818d018e05441198c73023a03dc522418da48a11145e887ad009a4d4c97a8c7102a6159a042c527027a0d1408a90dd240101867058061016a0212068d3530f5a0342042c061026602120a9c6ad032904ce1d58033058502160428cef1aae41146fd411f832a491493c84450d59045629386bb022904760a982c90239021698b80618492021403040d187e601349228bd109a2114c22c853103520342042c3ab249e1e0c1eb803108620eac9a983f3009a1eb49228bd109a2116429890b30352383a030cdd10492496c030824900e6021408f841706da119c70384890a0a2e844bc89771bf62cdc1f485a90b5a0eea08fce071ff637ec39a9297091233bc706855b131a4c0a042c0610492493c214878300620f5c2a48c07089e0e1c1b086dc80c3092479f83b10f06426c21480610dba0d0c0c640618a92446c099806117ca047c06382910109092615382491aad0a9e6ab90691ba20a9c20b81fb00e60f3470342a79ba20b4c03983ad008e4bec1de838d086e3f942aa802d06f214e40fd8e070912141496087570e9e3f2c3e783590b6238341db82a685a701cc1b582d307a60fb45fa8da317ee10b482992270a92414435d90fe87db0dac12442d385a6105c6ab81fb07da411470383cd1a150fb61ad83cd1d750b4e05d835f049233646b78d8f1b360e842828a21142a28e422d847508e628b44d48a4f080e0b4c9764249817609221edc58b18450dae039906906d6105c7038d5703f637441e6c48902561414711436b9f8e41a403981030a724a5c7038e0d06d607ec6ab436b8b16) (ReplayFast.packedGroup 6 0x3d49a1419b816246349c683f3233217940cd41cf8aaa07b410081c58e8e205c3ec8764837b1f4c3e887510f9e3fa40d68dac836305a414385670a6a066e25190e280130f542a5800882af0f5486285350b8903d60948dc6819f49cc30c8157029e010c2c580cf01ea0d441f393112056066c6b392f9049e1f0a0cdc39f0a02066a0abd2730362033c85a839f02ae066c28093111b5906c693980f59aaa033e0408001041e4de41b280f4801343a400440cb81e6033c82b80cb0362376482581bd1c35032e82b800101964f2a0ded1570ea21f4c1d493008197033c0658042835314041f2874f0ea21f3c3e981cf035102f601180bc819f415c06781b1a4e6357a067d081000202c40d8800100460f942809087019e38c20dac3e50a0212240e241b1a52a3b320d6c3e50a024c8a079d27301e506ae1f9804d089a11240ef41a78b16122c1f392770ff61f4c3e8835506a61fcc82d84b91eb21a7c34d910283374be43e28fae8313147c83940f582023fa2065d1570ea2032a079c0f320ae42d46fb814f1be903ce6a980f307ce0004252902b041e13a40f981f10b120afc07a905b0e9e315467540f59c5242046dc40f3a0ae37da072c3dd0b360994070c5c90d720452030c1150a560bca01ec03d01e600f4030811501ea0ec429481d9005a09042d081f3257e113c2f0821f0446039483182610486038482e40f38c02483c03040858a0212240c64061815a010475b8061007a04540428600813b4354042c3d90d6e149c120933f250209d490e90c9092a124c9a5872d0cba4a3a030c03d00c2021408a4061973e01840cf803d022a015c86a90f100c202748c98d59015a06ac091923a813b2e7c0c49367007a0454878805721aa01849da8041015a03d4294802b01e642ec79e81e31abe1ba487880ad04822fa46aa8d5b1f9e156c280848922de02740d681a7159a1f643e882010e3a048c40b87c10bb62e941fe884b21d506265cf806100ae43540008027008202b401e824102aa4c9c0798539184227e417b819b2181018695e803d00c21ba408ac60521aa180a044c5391ec501866f780f5007a09040568041173e01846d18bf70a5200ac07990bb03c63f3c1a281ac80c301040568061005642ec0eb81e321aa009c7068f2d072a02b402080f321aa00f4301852901ea09046fd8c290ab63f3c1fd9009035a14e438e917480c300f48768600807b01849078061011243c401e40c98a1a141c7734061a62e4af403085dd1bb9018606480610bba00045cf8e9c81cb089c7fc40c980c200040648089173e1ba463c80ad21e2039474d81b50db1032607a811500c202243748189224e0ebc015907f064e0b7c1d185410a0e085452c8b7d01921f4c96381b10322068c3db8b89169e2b145b089c906c5062608a817300c104564eb80619bc24af470580891aae0454292813d00c237ba08ac189022a37ba0c4c69d1c0d01860fd854100c102ce555819917510216059808482ab0004701413982aa31ca08fc33f066a0a4a08ec2e5071904562a0822c811343c403990d100e6483c5cf8115011204740008d98823b01cc86a80011d420d5c76a91712522285c3e98e3323923b2a08ac089033e01cc04486b90a520d1486a872f219220741758123247605ca044c07301123aac6d18027197632f47558ec321aa3b941cc855b005602b402080f32176075c0f183fb1f9e14e4861809e811303d486a808907b214a413a8345027a12547ca91ea811314a41a286b90e661cbc33680f521aa02b40d691690c42187c21a85651c0e37ec706855b172a2e8c2568bb080e7013c6f38073045e013c6f580890002377c1eb811c81a30f949cb4085827206aa039c04f1aa202140398089009e37ac08a80bb0266047c291922307ca03442848a38823f047c0c483ab01be4c2468e418987564c24682411f823e0f9406f8208823f38fc7218d05004e0e940484115810a0224039804f062241a46f18dcb01bf04ac28483e526324d0c19485ab0379034689a8e3e81231504977408581be0244039808907ca013c6f5808501a235f428081151aee0eac0428d7d0a02122429483450c32047c4bb8188822b0e146694085a4020454042804d09a1034602780df00e6022411783ab1bc637ac1a285290c32047c068422f809e0c42104d1351cf1037e044804f026502460398089009e37ac06f89e7012106264bc87fb1afd024604880571aed037e039804f1bd6022404880011af1024606f9069010a04549008091008e134206fc0df005a02b483f813281a301f4244850101a237a2099c0011bbd037e30c809100fa0d141f28529075e433406f91351cfa39e4244850101a1024600083e5226a39d2044c04f1bc102161de83c704e901a6330839080c3022490d404f809e015c6fa809124b6021402b8091009e01cc0308189017601a46c68d6d0a120b3a034c073009e015c0428061031202ec1f2820907e601347a2813303be037492283951f4201a2099c1330121082600083e5008634842848290826707ec099418980c201cc1f2808500ae024402782091a56363401181fb0311082635d8527068a1cbc08a920105d20824864921c84130004236811f1bd90626151913c81a325e43fd40858122496c030807300ae013c04280d10312354c1f284030fa61d440fd8fa1010d06260008153021e)))) (q (q (q (ReplayFast.packedGroup 6 0x34ea05bc0b7008a02f205bc0ab016e02ac9c68619015603dc0559057008a001467b8ce5067a4c943e98751199a04e62088cf081b702e406d412d99ae34cc66480b881cf4d4c07340ffa1aa33446888043017201349a440d787ce45aa063d057022102ae0228ce880eb18040394045818e001402b804500ea4354063800506be37ac301806a808b001406390d500ea03fc02282050a720e940128fef082e1adc9a5914480eb0844022c0c7000a015c03a8045018e00140558313074a009486a80ff247e1f4c3db836701a314e44fb40ab808a031c0008ddf012327e41fb90d5009a11241c990c501c901d6063800500ae0b44022c0c71aa2031c0558045000a378c01283a506be034486a807522b2391c0488e4481a30e9407f91591b95011606380ab0176001402280c71aa101160228a331c863a440008e81009a4adc992821b1c49011602b83a5004a435406884ff2246392402180d7009a4adc02240d1804a0e948918e490086112425e814c80eb0f9403a40ab818e35440638de3018e034412c8005018e02ac094812c81ff0f9c1f28e9281c70fdc86a93d920e64ebc1e091c281a3001402b80c7a4e6031a038c5fb0d6e4f3c29185c726aa2c34263853300e1031e85a80050272038c06380d11aba38649a2902b1b8d03460688c271ab5031e0ab80c702ae010c61381a907ca06b42929057069e30249658f2f01fe1ed46308d68835b309c29281ad01fe429c5f941ad8b16309c853834f1ac64e4c62741a9984e364c85390571b5d055e0ab90811bad066e09e83f326a606ba0abcc27004a3c7c058815681c700140718001033638040008c27029e415c6cb419b8c3204e49a9820f03e607c42ec83c30b46145c7688a1905ba445a071c139000a186407190571bae0094613939d1ae9038e24880b102b6146c9ac819b229e44cc9fa8217002600d49c08293068e458407182ad207e425a0cdc0b124d505e6647840082db3ba486a8ee6827349cc09c41579cb635ca09cd057027200140ab90b502d9053684c814c82e33764212915882db387c0b683a507ce45646eb9081018d05b685a8eed02da399c99287d30ea207a48d0416d800242047634157827242d46ae4139800a186409c8c270002365c5f9814f020e010a09cc005184e4e7c6d49397276a4bf46ba8f2f1f824752034c1791e85001600280691bb9001603481332446001208fc13d2639001603480051bc501a60348ceb00d2047c05e41078162041a08fc069000a3f0a088c15719c101a69399057000a18640348d53000204446f68df701ee047a073c3d907e6124403c81c701ce017c08d90e902ce0b6c370411f87ce4ab43e9875120563e847f440f78162300429280f71fb1044675883e7255a1f4c3a88fe9022239340b0814f188a3aba088c00121023a62073c517212901a6002806901ce044486980430002380c000814f1c0104462168525041e07cc09e915c81cf00046fe40df87ce3bc206bc3e7268501a68258033009a083c307908101ae07c202ac66300d10016002805519d1035607b87f0819700cc914905d08aa0dda02ac00500aa04ca05ac14902d9015602a80051bb9015600284a50c324d4c02683f300aa0eac8258bd1248a113422280b501960f5c0188783249e41742a884d108a603549f9801e8197435405d918d0bc2037a05ac0550756014493c924517a2412c06580b50c324d4c7e78151088a113486a92e7023e039c0c8818701e601cc2868a9e81e704542ef867125ad039e86a918d0bc217a4039850d05da117451c40cb81ce0156065805501d70fcc02683ab248a06ac05d80310239015682580cb094a0c4c07580f30c0201cc374852b07562f449228783249e2ddc77e825f00aa2c02079c3f301d600c47e88111047d03ae06583f3094a02ec11980eb07aa0eac8e18bd081d7180406fc0730dd20182065c0b50196037c82585a70c020fcc0269353094a186403986e90a1a1a7407592e307562f44922919903a21134309861f023e1b145d483c51ea103ae1f9804d21964a2454f80eb1bca05243b240df8196412c1f9804d21ae169c30084a500e61ba4286869d25c6037c1f9804d21ae03b425086c506d2184c8cc40df87e601345d483c502e1032e8a38de68013148409c40058012001405ec00119d90016939905701e600248159081000a33848258d13094a02f46a180df1a8d00168259081094a02f40ab84a519f6340413580cb1a82340c68881471c4e00148e5876b0fae2f720abccdf029e3342067d0d519e9032e03e83e70ff6001c9a14009a4e603cc06580cf0012053c0cd83ab248a10dc5e8904b039e050c0ab85011ba9055e93b87d11baa1f3c0d6400983361734252800902be02f46ae8fe90e9e1f3c25285cd017a0eac92284372096183c0a181ad1c3102f61d59245089a2f4482583f303620eac5e8879703da084c0ab40098c32066c1d59245088a412c1f99353094a02f4286850f0a020704736800923c502f630c81d903360eac9228445086e412c1f9935307ce07143078143036a025405e81a91c3106d66eb812b22ae06f43a78e190f9e06d20ecc19b07564914222904b07e64d4c1f393b71aba07161ea800906e6105c873840321c617243e984870659066e1d58bd10aaa412c2e684a501624634100819b038a07642808e1883b34e341f38d5d0046) (ReplayFast.packedGroup 6 0x14049a1812918d638a2022c021002200046c08e9921aa3a7c1f380230656010c19880448043008467a89dd002233aa010c02100e23cfc0548011000a08ac80a80ea80e300446fa802126a601a2010c0711aba3fec047922300220014038822b0c02008c04e80df009e032420193430fa61d440108e94813b412c047402183d209b46358020811f01c40088df480e3277427780710022354a038c011000a4354038808f013a033c0558eb0813b01c4047801121aa008c002822b019a1d943e98a1725221d443018083013a3e82067d0d507e601348c68c2d0342087424b80cf0726066c0d540cda1aa49fc1f9804d013e050c0558ead07521d940ee91b325221f4c82a82bf1c561d9c005926e815743541f9804d013e050c93f802306562b6c136815123660afc0558fe926861d3c2808f15211638b2055c3f3009a076c04f408f80224354055808f1bed02ae008800504560fcc05d90d5142e033c301829b2401023e9488101004610540414071a1aa0044002932d07de01c40478eb1009a49b40a6809f075207747298e2f028604ac105408fa65a008c1f38011000a0134936814d269245c442287d304da1d448b58161010501c699680230022001486a822b017601349a48df7008b45c43e987510106405c20a402181ea384a008c011093e00840008ced008a00840558071254633da038c001004202ac03880110259011604780cd008902460ca826b1a71023e008849e808b004424f800100420f9c00880711a6644d466b40218022127c0224011804200040088cec8043008486a801119ed008604783e7012248b40108013027e1b0c1ee9329142e3d5429c902726660e547a08391078e4f4a048c01119e20244008808f05a209ac93b87d10f9e1f4c3b387f307ce0d3c80a8ce7178e33cc5e58ce5096e01fc0939393020a3e9420d841902960ca42c782ff04c50246068808f04560242068c08f019b49cc055408f8022435406b808f19c2344c06686c301b6034400880f681b74cb4066d0d50022023c67080d71a2601c411580bb1a7a46f4095850f0eaa1d443bc87d301b6062c0c181811a960c8406692831a8503361be84d30892147451380cd0f3e110206dc0710456035c05d81431e89023e038822b01ae02ec00890d507ce023c1ec80db19a203fc3e887cf0d86039466e850907e601347a280cf0726050c21b80dd09c2077c243813727a503fe00880d701b633448b89283072a473466e40db811e1b0c1d180da81cb4cb404740d7a1aa004467b83a322e20044047933f01ae337486a83f30292338c90080cf0535035e04786c321aa036c068c39517a2033e99489f92189023e0088ccd074645c43e98751004e00442cd91a902723392008c08f0022000486a80cf194601a2067c3e701a20812063c00121aa380a008c08f002205ca047c08f074a435406382970f721f549d640c781ca035c047801121aa36bc06780c71ae9033e86a93b5019d0396108808e81af01141f382050a72023c11580e6811f435406b8e1501ae011407f822b21aa039429c808f0122386a07fc11101af011411583e7040a14e407280ff008a0f9c1028539045603941d2917101ae00441d2802507ce3fbc5f18be70832081431d87d30b4e0d3c0ff859b23521e0429d8d4d04ae1f2a088c011022103fe0088d5881af43545de804501ae08ac1d282050a720394022822b017646340ee80fe81af035c00882d1022343546af40ff8402395206bc045074a45c43ec8fe11e623d52008c011004a0e9486a80d72652084429c881d2665039e2cd838081af004400090d501ae380a071d1b31eaa06ec0df89f9061e0aaa06bc08100020e948b880b98fa61d447f49291077d004600885a709de4d4c1f980b8819f00941d285251fde105c3a540c7853a0b3205cd329016f0684227828c8023004486a8e15002202e401290d51c362ef4280929107a100460089291018d00461d2804522e21f543a487d90e7600941f38fef082e02e402683f326a6169c277816b00220774812904d006e38440a48b850b0a15545e8839308c211141c4826f13fd00460b583a5008a45c43e987511fd21f543a487d90e760f9c10280251fde18ec3e8801100fa00041a7841918aa12a425787990b1e16440ee9025209a00dc067814904ee2e1440985850fd210fc05b40cfa522371205cc04d0102011411583a521aa02e405d8f45256e050c06380cf1cd238e4092924703ba0e3c3a883b52429033e1d28170818f0e948b887d30ea2370c7f440b981020114115815b0a3e038a05bc34f2216140424485cf230901c605b80ab008a001430c80cf01ae01c40638071074602e2038c0e719ba334486a8ce107b202d40388ce281cf1b0c07383a301ef435493287d3260245c46a140e78d860e8c86a8d1301b749949e040d7816e02ac02290b5018e001402280ab016e42d406b80db074603da06dc005019e02ac02291bd0ea21f4c1d180da81af325c68840cf816e02ac02280050c32033c06b80e708921244805804d01fe4d2419e80b919be338c2a081b2817302e467a40e781ae145c224804d097a04449a480b91a22351c681821b22e1035e86a80e6819f02dc0558045000a0e8c0ab80d7019e02e466640d781ee044401380b91a22035c6a3415799e2435419e8ccd19ce2ef48b5414d82c63d1207bccdb0172)) (q (ReplayFast.packedGroup 6 0x3a3206ec0011d0d036e0008c6e81af00046cd40d180023b62067c001195503360008d228193000475340c780023a5a05ec0011d4502e60008eaa816f00046f740b5800231ea055c00118f902860008e08813b000470640918002381a047c00119dd02160008d5680ff0004707407b800230a202dc0011ba101560008de080a30004754404f80023b6a023c0011cb901160008dc080870004625403980023b0201bc0011bf500d60008d8e8063000475d4027800239fa010c001193500760008ec28037000468d400b8002360a003c0011af500165fb80018036001c86a85a7000a00dc057800b07460074000802122463b24893816d25063ef417840218036001c86a8005015e000418f80210036001c86a80370016000418f83a3004e1ecc0bc4027800e0f642d384ef21aa0fdc03c84910a320a6200ec005007a001c86a80431c9209b407d83e5224e39ba00dc037000a02bc01e800b264a1f4c3a891a1006200dc00593250fa61d448d0812307ce009c1d18fef082e4c9c29c801c80170004002800b02a6006c1d78034806f00dc00291bf000d00de0028173075e4d4c01ad24517a21134002802b000e43547aa8f3b01c500c6139800680430fcc010402f83ee42e400f4021800e169c27780b701cd007610c8007800e1774002400780420014115803d0036449c081801d000a006c89380070016008411585cd0c02013c05a8df2800f002c0108005045600f401780071ca500be0028021045600f402191270205001e0058005004208ac01e8043224e393c2e680068043002c00280af1bb900760058df68037002c0cf40118056087495f8242801f1a5400e400b9ff6002a006c9d90069002e00290690016483c002400b800200148e7800b000a02bc0068ec70c020014057803d1d0236440fd8c9f278a005c6e1814114f1003600581550002002c00689dd07ce00140578005007a010c98c813303f63802006c00b13ba00148e78005015e00f417c8043278a2fcc5f88d9524ee1f4c3e88767002e358c0af800c8017002c4f380048017001400d810f075a011c02a8f33002e0362003c04500e900160028011001633aa002c00b000233b400283e50016412c679400580620eac82c800f09fe001c1f883ab0716014400880050042002c11585a7209649145e892790122332c22684450dd201cc12085e1067607b40798fce801f00bc00880050042003c0fd84030fa61d44003800b006e33948488cf0806f0134128402f802200140078007010200ba003c001001633b41d59059209600440028021000e002c11585a719961ba403a40078016001c1f383e51a6a412c6a14007802200140078001004207ec005822b0806001c3e987d90772121c3a8880b1fc2205c2d885b3010e14e4255812319ee00dc100805b20f200e4697405b8022001400780010102002c11580bb231a41b4697403987e602049ec8cf30466123c67240378022001401081fb046a15cc3a3400780220014010800f143e001c03e800b0ff633da01ac4f909ee1264047400f801e00c600580bc801f412c0188ffb001633740088005045600842d38601010a3382006c3e70b1601fc98f81a7028a003a005c021002200141158001001a01ec0058d8123de07ec0ee8adb1e7243641f083e5040200d40f38e9a801700840088005013a3f743a987490e9e3c543ab8fcb004607ec03d800d04560fcc0ee83a904762b6c0fe8f39204a016c14f83b5076e0f94643820105ea002c01b80390b621bec0f693d9046614fc0a18c85191238b4084879b23962104979409d9ff6003403d80110752001411580210b4e18046c5809d010a361a04ec3f3001a0044002802104564f649d782010aaa4c3a047c49b019501ee03d800d002200140008021045607741d4808f03f62b6c79c90d907c20f941008035014a028480780ba811f01ec000800d1aa901ee1f983a9002200140ee80210456169c82583ab248a2f44226807b24f2014401987ad011e466c2f285e900e62be40f08fc5036d023e0068011000a08ac1d5924500660fcc026823305c901ee300861d00e62be437489ed1e121b9415882b9036d00be1158bb2801b3fec0178011000237b492d802f00f60f5c3b287d50e921f443e98001188e37f40068dbe80f70554017d25b0042169c008800504561804018807b1be20ea400880210b4e0014115802f09e21d943e987d90fa21f5439d874903ba00340478073008a0a22047c02f07e608ac9d785550b0614e49d1913713da0aa47844085808a01ca03dc0111bed00c61f9804d00620f5c1d58c47023900361f380210b160044002848b049e00340039024808b0f9c0a4807a80430004022802119d90116022800100423802022c04521a6004400080211bd9011601080c7008a4354008800500020084277822b005e02748638389015643cc091801107ce0004047854f010a37fa047c001011d0276022802f21aa00440028001004213bc11590c707120274055cc9f1d32153c86790b302de439c30186ab04b902760088021005e4354863838921e6048c1f383dd000213bc16883f705f2017c047854f219e06340988487100a42ca047cc7900d101c6054914e808b435400080211c0601148238395000200846aa83e7000202e42004045a1aa004400080211d3e360474c83e700460cac02180451d36) (ReplayFast.packedGroup 6 0xfdc80480a9016200a2003c0070002004c0068409042210d2003c04302b614843bb83f70002004c01d84590c2e402405880a9001a105c878807923de002402f8007107a038a02fc001002600ec22c815b0a421ddc1fb8617201202a40218079001243c400691ef011e105c7fd805f0262002c01a833d0225017e41e805e80130024070405f813e0142021c15b0a421ddc1fb8001002600ec22c8617201202c4054800d21e200a602b80cd0052032201dc44900250036000842d0002004c7fd8455208e10c422490f1011e10240ad85210eee0fdc021800d0daa1b6c065905d0c520f0c29b8c350ad609ec53840018026056c29087771ff643c41fb803b219e055422492af0c0200040478043001a1b1c36a922920ba0f5c27d846100be04b407281790289017e0248039006a009c2c5802303f608ec1b8831b207101260c980df208a04c2021c2690206010c067811127ba0a12000c03b02b614840aa803307ee400c829923d0daa1524000403ba55e03f401d815b0a421ddc31180491eaa40f404980d4807704240ad85210eee00ec1fb83c102ba004c225844921e2322c077903d0ce2058201dd14f016202dc02b815502b614843bb805f0b3600ea009c15b0a421ddc1fb8fc909ea0f0424d8499255e004c0849229016e00ec02b40138a42056c1fb84f50932457c00980ff0c2e0754019843481ff00fc7fd815b0a42457c95780131916080403883f709ea126424d83c11f9246dc3bb80e10076015c07f80c90016427c21a81fb0ca23cdc0eb81b881ff4174859904b186a14da01dd28f007500fe9578054802714840ad83f709ea126424d8fc922be1ddc024801303ee099c01f928f20ba317a046c0130152023207ec057016d00a6005802901c503a608a91fb1555038604281290121007600e80f2803f007c37d86f51635036e1128eb7014601248fc811702d102fe3708167017d03661e483f91fea01d206ac27d04f6035201ec0af0079030e03480848043008406d811301f5017e1fb805e817f0c5c0514089962a2c443758b12807703842e2401f95e61bb4578400380760e843e480030225005e34e851102162a7c1718ba88023023c00880a7237e177479f80b680230044073808f015e015404780af017e0214008816b0bba02dc834807b033e07ec00b4011811e483c00f808f241e02dc0428011082e030c092808926a64e1441e4089811e030c0928011085e109c90780b7040e105c04493cc81870044213920f040e02bc24b813727420e5c28b811500d6445496680ff221d02fe04790d50bba02dc06180bf010a0ec4946825a8187023c0578055011e05ac86a85dd016e0ec40168081002241a40a4841700820244073817318ae07ec3ab874f0eaa01fc1e68fe11e2a1de479480a1200a05040229151091612ec34a8fd70186422c0bf82bf06360baa061c0af02d6050c0ba823681374aac1658fdf205e07e404d815681573d8c05b402ba6a6008200fc02b0082007c008402f894a028485784170022043a00fc30b003d00a682280c6802300a400880d9016e02bc01e85dd021201ec4fc859b008200ac18192bf089e007c959819526d6030c0ce40298022021406c80b7005206042ee402980520044057803d01fa063405585dd005e03a404886c309960474923874f1e2a028450b8105022a1c9c9a040e980b603a43a787551e2a1de479480a1020a051c2828819057e08340c1402f815617740149107005e024208ec0af007a016a017c5dd091602bc01e801101fa063402080e90e9e3c54015802e8157036405b402f8b3600ba014c0af00a9004606c91c5014e02ac020802903aa3c0c1de8ff7002240b206ccffb005a41a41d8837507860ef47e390cf239e068401683b123520244057803d0256010400f85390c020c0c06c811d151e2a6c94b8aa502960dfc01c816f01e50686020802d003e02bc1d891cf0c0200f40cf8303151e46a406c811d153600d494b837f1549067e0a48084831b016c0428125824a0112087c02513ba02da04fc0230226031a012c18d00aa027c0c68057011e043c012806980f601a2012c03721aa00940cf81130261067e0129048821f435407a835b021e01a419b8100813f01341f9818d033e020405d809f0286015c2cd808f00b605248ab874f1e2a46cc15f908b235201120cfd353031a015c0348084831b063485a80e6831b49cc04793870109049e0938090810f07ec043411b831a046a0cdc3cf0b2e16642db8edc832b189430985472799064e2c5839a831b0a54279818b89361a2c08d4181a5220112043c0871e2641ba0bcc33701e505ce04381fb241e039a0b8c58b143904a6094804482df07ec9f04017802e05043008a7882db3f7402a4127824e0112074d1bd01d104ae09581ea82c30ecc242401d8d3a00720afc6710909006e01e801a82af125c08d40cb8cc6032a00bc207002d041e2da810682ab12641ae41539f1e1b7c34684c680c71284031414d9e361f0a000c0010325052e000847c8293000467f40bf800202fa0a2c0011dc104e60008c4c8267000465a413180023682096c0011b3d04460008c98821f0004731410980023092081c001196d04060008d6e81ff000465e40fb800232e207bc001196103d60008c5c81e7000475f40eb80023982073c0011c1503960008e8a81c7000473b40df8002))) (q (q (ReplayFast.packedGroup 6 0x7c2043c2b5010d027e07c831880cf019c05c86e080a30ad4028409b86660b62049c0d3056e50ca030c0610126435400086e9062a026c02c8a528137435405086c90139017602c805c80c30014013809300d20154374809b013e004419280dd00c200141fb8031028226cc05780e48137024c03486e9000a026c01880e1274d026e002852b05f627ba049c0050126034402a809b01ae07ec37489f31ff60122049c0e70136015434e808503f6315c02d80930b163fec04e409b9e7e00a2015c2250145009e0028090802b000402d401381da0382004c00501ae1a740964005815600141e98028800b004c80e8013015600242928029085a032c06786e9009203d402989bf031a125c267805521ea1b0400a80c506f6026c29c813301f6009c0024013802602ac00485250196033c374804901ea130c09f805314a6294418086ef0cba283415a807903860b5481e81f08027004c06580cf0dd2080a004c0130196033c37480ab0012054c2168028801302ac0148009005640440848493020100ae05580130196033c07a8133005603dc0b880fa820f09fc145805081bf037c17e86fb0dea2ee2080c42d20e2093491440df85fa2dac3768b68801302ac06580cf0dd2012407a813f027a014c0048a531472294437a82e31419004e92d80ab005202ac06580cf0dd2012428b849100020fdc07a83d300a6416406f801308c20e72067c0ab019e00040658074804b00940ac936e8197042c1e980ca819f043c08580cf01ea02ac075810100a602fc083835a821f033c0858f4f00b5042e0558028819f033c07a816b24b6014a082cffb00e9033e082816b016e10b41e980ab00fe042c067807482171aec88b41078156463482583ab04aa01cc8138bd0820b02ac02b410383f608ea07ccf6f201903d60558057016e0f4c016842d01de0dd2055ca170156148c02c40ab815603d407c803c81eb02ac07a8011015603e6034808521aa00ac06480fa81cb02d44d540ab8156124c24a8a170482039407c40ff807a03f6008805a8157285c12080e507b203f4216841700d20214361936b099a14e409180aa81fb285c8a28058803f077400f40f38392013a067c0cf054902be18480ae81e30ac4027408f839a0ae4027405f80a60044080405380a6017a027c053009d01de03b808e80db01b404740ef8762023a074c0f1011d00f601e808e805b00b404740ad815a023a053c0a7011d0106020808e804b0fe4012401d8dd2007204dc1370135000e001805481cb0f0c0cd40e387ee092a010d3530041037e1fb811a81bb12940cf40db87e60ce206acf3900a9004e0098318819f0f1c06d40cd82d60522065c3f903c9027e04f805481930cdc02a40c787e6134205fd04500a902f61fb84fc81770fe40b2401b893a006a05cc3f70315018e0a88062816b077402a40b1809a0fcc1c94077808201da057c2b100a1027e1368100812700f41ef808e8053015c05b401f803e08f2010c0290041023601480e880eb00a403a408b805205b2043c0291f210186014806080e700a4039407d80520b0203cc029057901c6014838280df00a460a40578052015a02fc02901750166014811480ab00a402a405180520d32027c02903dd012601485fe808700a413d8287069900a682b8029210200a402180fb020d010e85a803700520004021807d205602bc047804f027203dc0248132809f041c0144035937200d44d14029a0ae00a2024c48f2605010e9398084805349cc85a8028807f28bc01f86fb0dee2d9a01fcb690dfa2ed201dc9a3134e05ec4d240398e6a11b43c1403582fa26ca018c2cb208100a602d80e7029e0272013c1fb00b100961d585630672454c0af401d80ce3d4200dc163024100360068001209602dc252912700490036000835b094a0044029810e801328e43768a52800300047fd83f70012448400680a9017e1a2c0fb400d9ff6000400690f1011e4abc00d801d001244848d9401d80ae032405c805101c6002c0fd869d0b160f7a00dc00d1ff64abc878808f00121b1c00083f70036412c014849b0d16438c0188035004600e4013801d01e6162c7ed40358092039419b8144806304c401a8193025900a67fd800902aa147c00091210212056c3708317005207e2003c00706f500a61e180cb1f910036006802907a610b408f40298012003400d8ffb21e2023c02792af20960374018833701ad006e0008ffb07ee02a41eb8013831602fa006c00d002602f406b92af00d2015a009c15b07ee04ec00592af0025003600480011ff6056c006804d0f121b8424d8188801b003400d92af01b9006e00d8ffb21e2124428d8fd3086e4abc06f802701c6015c037802880370424988801a801b43c4006808e8027084402b400d80023fec004912100260032014c3d9029a38d2009c51b0922008c11580090d8e3fec1088057018e014406483eb0b1607ec7ee83710eae1a5440b874520c1003611582c50179002600092af022a00fc7fd809d02b6147c4ec8009011a01c2004c00906de147c85b849b02b613dc0aa89d90212032c9578001001a147c85b815b13b204241e7877706921712006c057017a002c05c80c90d3a021a004c36f0a3e056c4ec866f02460384054808a800f14dc8594001801a001c0008619093e02d2000c0070002004c01d8459001a056c290877721e2) (ReplayFast.packedGroup 5 0x1843748059005a0004056806b003e0f542a7834b22ea0072004c009010200b4002800b0dd2016400480810026018400080ad002e0064070801a80171ba402c802900263d4406f92c708e611a427d400980260184005806d0dd20164004801f0cba0ae4236847308c22394339808f01e6037c05886150c222b9c91486e1078645ca005c05700261ba400492c70ce6010432184fb0015002637480590072004c0308245007e13fc00480a7003e3fec22786e08013001403086e90012017c059801701c100e63748059007101063c1802880732da4013869d01cd007e1438279009d006615c8673009e184414386e2802f0544000812f00c60062009c6e900b2007c0028061002e02b402a80a90002004c374812301c2054403180191ea2068c0ee809a80333dbc36f86e302320064114401f80c2005c37480590026007c0cc81a30119007e00b801300c200fc0cb8794803702340cc803e802f018400b80b5003601843748053003e0164577401f800a01a402a86e9064a011c075869d00b22c4a00dc00500361ba4009806100aa014c034802922360f5c16a900d0092007c29582fb27220b1a00fc0130dd20fdc0ee8089061a019a00dc061002f029c016401380c21ba40098017031e021a00bc00500c2004c04a80550dd2005c054818702a2038402c8230802f001400d80610026025c02a86e90052005c016852b014e0f5c04f801e802f00a403086e9002e03f4029904b00723df402040178026058c00b401ba1aa02e400980610dd200040c8922f0131004e374801300363dbc80686e900360f2c009402d80c2014c028401b80c20004057801307ee19743748029209600b401c83d70c823df4020912100ce005c00d8281093a038a020c2250b4201c2016c00100520fdc32e806100a6010401680ef0f12075403b80e90576413a009c013000202f401486e90146412c00b80bb044a01ba05dc0391efa02ea00bc005000200a403086e90092016c008812700a6009c02a80e7030a005a05ec00101730184057c06900a603f2051c49d0cde117405e407d80d600a2028c061015a03f2009c6e90026016440d401380c21ba4009805100fa066404cc05901bd01f637482af05dd014600280ff00c21ba4029852b00d2012406f40138146018403e83c707920264009805101560b540fa40a3800a018437481a30a5501461e480af14ee45d2009c0610dd2004c0e9805080270014054801280fb001415a865d00c21ba405180510152065c03e80e1026a0b2c82780c1023101f615a86e900a201840cb807d0156166c02c80af80d60f542e340ab8dd2012454f8aab0dda2ab2051c221060e)) (q (ReplayFast.packedGroup 4 0x660028007001201540148f3f00220c74190885510a626bc4e289c3104e039c04280910142210c04583db2315004e004801102d6004a00bc005001200440b5831b0a3a00c40708141006a004e04980e4801f002418d803b02ee00d2004c05b0012030c003800102090026013805b0012001c002831b000243540398059002609041fc808100aa00f429480e7014201ec0fd8fdd017e03543aa803704023ca402683ab21ae2f440708025082e031c00792fe80274354014400980b60c6c0048007000a00f400585290102008c010800100ea02dc04e8109074e032401b8f552366088410e90c922a61ae4948872d01c219c47d5804f01b60a4c7e78539037611848eb400b800e01fa004c00700b600044ee8074800f001400480070dd2004c325800a8027004c0048029006606fa009c0050012001c37486470017113c3624009800e0b5c03480070dd2435402c8009005a00047c7807d034a0aca004c6e900ca001e00286e90016000403080a9002e00a400481970346063c0568013056200cc02780f300960a3c14181cd0396029478383bd07924e4405580e100c6031482e8006802f0184004800b031e004c37480170096072402e80a4802f0184004800b015a03c4009400b8dd20024083804300260ac403c81c32565002600480690026) (q (ReplayFast.packedGroup 3 0x40c073400b800a43540038091013a0324006400781fe003c011800b000d003e0618007800e0412005c009000a015405a80691eaa080411c87870ea24a4407080828013001c004801102d6002c0298069020a009c004816b0022002c029800380d200a480a80e7008a122c82580371ff6000c04e400b801e01a4005801307ee005a009c00f00d2021400280910012003c034801b002205ac8ab87551e5200ba007c00700fe001c00783f701b1003e00380291e7e005c03a8005001205ac0148f3f001e0504015810d2019003e00380291e7e005c039801b0026003c390870f0e36006200dc005001205ac06680dd01ad) (ReplayFast.packedGroup 1 0x5001200440008007010a000c0484009802a001a000c007000203f4004800b00aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30204 : (runProg 6 (evenMask 217) (s30204,get4 s30204 0) p30204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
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
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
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
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h52 h56 h71 h74 h82 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s30204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R Z4842 u8 8),Z1148,Z1148⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6090,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7262 u10 10) u74 74),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z247,Z4076,Z247,Z247⟩,⟨(R u91 Z1383 91),Z5105,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),Z6546,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3123 57),Z7654,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z639,Z4440,Z639,Z639⟩,⟨(R u27 Z1570 27),(R Z5399 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2437,Z6774,Z2437,Z2437⟩,Z3291⟩,⟨⟨(R Z799 u8 8),Z4672,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1786,Z5778,Z1786,Z1786⟩,⟨(R u52 Z2667 52),Z6992,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3530⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,⟨(R u85 (R u71 Z1188 71) 85),(R (R Z4872 u8 8) u56 56),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R (R Z2140 u10 10) u44 44),(R (R Z6200 u10 10) u74 74),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2940 121),(R (R Z7291 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4152,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u27 Z1401 27),Z5177,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z6582,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3180 u30 30),Z7740,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z670 u69 69),Z4508,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1623,(R Z5451 u86 86),Z1623,Z1623⟩,⟨Z2471,Z6839,Z2471,Z2471⟩,Z3307⟩,⟨⟨Z822,Z4732,Z822,Z822⟩,⟨(R u52 Z1828 52),(R Z5839 u56 56),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7014 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1234,(R (R Z4890 u8 8) u56 56),Z1234,Z1234⟩,⟨(R Z2195 u44 44),(R (R Z6230 u10 10) u74 74),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2974 121),(R Z7426 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4236,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5263,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2369,Z6664,Z2369,Z2369⟩,⟨(R u94 Z3203 94),(R Z7774 u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R Z719 u74 74),Z4568,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u94 Z1646 94),(R Z5507 u86 86),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u52 Z2553 52),Z6875,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3339⟩,⟨⟨Z936,(R Z4765 u8 8),Z936,Z936⟩,⟨(R u101 Z1891 101),Z5954,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2800,(R (R (R Z7180 u10 10) u74 74) u104 104),Z2800,Z2800⟩,Z3642⟩⟩,⟨⟨⟨Z173,(R Z4004 u8 8),Z173,Z173⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5066,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2257 108),Z6329,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7465 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨(R u94 Z1539 94),(R (R Z5323 u56 56) u86 86),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2404,Z6729,Z2404,Z2404⟩,⟨Z3259,(R Z7815 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u71 Z764 71),Z4616,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1726,(R Z5713 u56 56),Z1726,Z1726⟩,⟨Z2632,(R (R Z6916 u10 10) u74 74),Z2632,Z2632⟩,Z3437⟩,⟨⟨(R u82 Z1016 82),(R (R Z4795 u8 8) u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1958,Z6028,Z1958,Z1958⟩,⟨Z2839,(R (R (R Z7230 u10 10) u74 74) u104 104),Z2839,Z2839⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3810,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1173 u7 7),(R Z4847 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2093 121),Z6096,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2917 57),(R (R (R Z7267 u10 10) u74 74) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u86 86),Z4096,(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,⟨(R u91 Z1388 91),Z5135,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z6551,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),(R Z7662 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z644,(R Z4456 u56 56),Z644,Z644⟩,⟨(R u91 Z1584 91),Z5403,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2444,Z6784,Z2444,Z2444⟩,Z3295⟩,⟨⟨Z807,Z4688,Z807,Z807⟩,⟨Z1799,(R Z5783 u56 56),Z1799,Z1799⟩,⟨Z2700,Z6998,Z2700,Z2700⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1194 71),(R Z4877 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2145 108),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2945 121),Z7353,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u71 Z381 71),Z4168,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u91 Z1421 91),(R Z5187 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2336,(R Z6605 u104 104),Z2336,Z2336⟩,⟨(R Z3184 u30 30),(R Z7746 u104 104),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z680,Z4524,Z680,Z680⟩,⟨(R Z1628 u30 30),(R Z5471 u86 86),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u108 Z2480 108),Z6846,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3311⟩,⟨⟨Z826,(R (R Z4747 u8 8) u56 56),Z826,Z826⟩,⟨(R u52 Z1837 52),(R Z5848 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2760,Z7025,Z2760,Z2760⟩,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1244,(R Z4895 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2201 108),(R Z6261 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),Z7432,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z512,Z4248,Z512,Z512⟩,⟨(R u94 Z1476 94),Z5280,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2377,Z6684,Z2377,Z2377⟩,⟨Z3219,Z7785,Z3219,Z3219⟩⟩,⟨⟨(R Z745 u7 7),(R Z4576 u56 56),(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1651,(R Z5555 u56 56),Z1651,Z1651⟩,⟨(R u82 Z2577 82),Z6882,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3353⟩,⟨⟨(R u91 Z967 91),(R (R Z4769 u8 8) u86 86),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1896 101),(R (R Z5962 u10 10) u74 74),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2804 u86 86),(R (R Z7186 u10 10) u74 74),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3661⟩⟩,⟨⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5076,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2261 108),Z6456,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u52 Z3070 52),Z7477,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4355 u56 56) u86 86),(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u94 Z1549 94),(R Z5348 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2409,(R (R Z6752 u10 10) u74 74),Z2409,Z2409⟩,⟨Z3264,Z7835,Z3264,Z3264⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨(R Z1737 u38 38),(R Z5748 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2644 u116 116),Z6930,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3445⟩,⟨⟨(R u82 Z1027 82),(R (R Z4803 u8 8) u86 86),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u37 Z1969 37),(R (R Z6036 u10 10) u74 74),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R (R Z7236 u10 10) u74 74),Z2850,Z2850⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3817,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u85 Z1178 85),(R Z4861 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2106 121),(R (R Z6170 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2931 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4112,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u91 Z1392 91),Z5154,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2304 101),Z6564,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3150 121),Z7676,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z654,Z4472,Z654,Z654⟩,⟨(R u91 Z1591 91),(R Z5412 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2451,Z6790,Z2451,Z2451⟩,Z3299⟩,⟨⟨Z812,Z4700,Z812,Z812⟩,⟨Z1815,(R Z5798 u56 56),Z1815,Z1815⟩,⟨(R u37 Z2714 37),Z7003,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1206,(R Z4881 u8 8),Z1206,Z1206⟩,⟨(R u108 Z2157 108),(R (R Z6214 u10 10) u74 74),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2949 57),Z7368,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u71 Z387 71),Z4184,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R u91 Z1425 91),(R Z5193 u86 86),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2345,(R Z6612 u104 104),Z2345,Z2345⟩,⟨(R u94 Z3194 94),Z7757,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z701,(R Z4539 u56 56),Z701,Z701⟩,⟨(R Z1632 u30 30),(R Z5478 u86 86),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u121 Z2516 121),Z6851,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3315⟩,⟨⟨(R u82 Z924 82),(R Z4756 u8 8),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u108 Z1859 108),(R Z5864 u56 56),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7030,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1248 u86 86),(R (R Z4899 u8 8) u56 56),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2222,Z6286,Z2222,Z2222⟩,⟨(R u121 Z2982 121),Z7450,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4276,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1488 85),(R Z5303 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2381,Z6716,Z2381,Z2381⟩,⟨Z3234,Z7794,Z3234,Z3234⟩⟩,⟨⟨(R u71 Z752 71),Z4587,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5616,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u82 Z2587 82),(R (R Z6905 u10 10) u74 74),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3373⟩,⟨⟨(R u91 Z980 91),(R Z4777 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5990,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2821,(R (R (R Z7194 u10 10) u74 74) u104 104),Z2821,Z2821⟩,Z3689⟩⟩,⟨⟨⟨Z188,(R (R Z4033 u8 8) u56 56),Z188,Z188⟩,⟨(R u27 Z1363 27),Z5085,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2265 108),Z6486,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3097 108),Z7482,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4396,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1553,Z5371,Z1553,Z1553⟩,⟨Z2427,(R (R Z6758 u10 10) u74 74),Z2427,Z2427⟩,⟨Z3270,Z7846,Z3270,Z3270⟩⟩,⟨⟨Z783,Z4648,Z783,Z783⟩,⟨Z1756,Z5760,Z1756,Z1756⟩,⟨(R u52 Z2650 52),Z6940,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3463⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R Z4807 u8 8) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u101 Z1996 101),Z6067,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2856,(R (R Z7251 u10 10) u74 74),Z2856,Z2856⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1183,(R Z4866 u8 8),Z1183,Z1183⟩,⟨Z2122,(R (R Z6186 u10 10) u74 74),Z2122,Z2122⟩,⟨(R u121 Z2936 121),(R (R Z7284 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u71 Z336 71),Z4128,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u27 Z1397 27),Z5165,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R Z6570 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3161,Z7735,Z3161,Z3161⟩⟩,⟨⟨(R Z665 u69 69),Z4488,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1598 91),Z5416,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2464,Z6820,Z2464,Z2464⟩,Z3303⟩,⟨⟨Z818,(R Z4716 u56 56),Z818,Z818⟩,⟨(R u52 Z1821 52),(R Z5812 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 Z2734 101),Z7008,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4885 u8 8) u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2181,(R (R Z6223 u10 10) u74 74),Z2181,Z2181⟩,⟨(R u57 Z2953 57),Z7386,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z396,Z4220,Z396,Z396⟩,⟨(R u91 Z1429 91),(R Z5217 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2353 u38 38),(R Z6624 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u94 Z3199 94),Z7766,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4552,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1640,(R (R Z5503 u56 56) u86 86),Z1640,Z1640⟩,⟨Z2541,Z6869,Z2541,Z2541⟩,Z3322⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u86 86),(R Z4761 u8 8),(R (R u82 (R Z931 u81 81) 82) u86 86),(R (R u82 (R Z931 u81 81) 82) u86 86)⟩,⟨(R u37 Z1885 37),(R Z5871 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,(R (R Z7173 u10 10) u74 74),Z2784,Z2784⟩,Z3635⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z3984 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1253 u86 86),(R Z5017 u56 56),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u108 Z2253 108),Z6316,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7458,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4296,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1532 94),(R Z5308 u56 56),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2392,(R Z6723 u104 104),Z2392,Z2392⟩,⟨Z3246,(R Z7805 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z758 71),Z4600,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5689 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2597 52),(R (R Z6911 u10 10) u74 74),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3380⟩,⟨⟨Z995,(R Z4783 u8 8),Z995,Z995⟩,⟨(R u101 Z1939 101),(R Z6000 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2830 u56 56),(R (R Z7200 u10 10) u74 74),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨Z192,(R Z4044 u8 8),Z192,Z192⟩,⟨(R u91 Z1379 91),(R (R Z5098 u56 56) u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),Z6536,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3110 57),Z7646,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4416,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1560 27),(R Z5378 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,(R (R Z6763 u10 10) u74 74),Z2432,Z2432⟩,Z3277⟩,⟨⟨Z790,(R Z4659 u56 56),Z790,Z790⟩,⟨Z1762,Z5773,Z1762,Z1762⟩,⟨(R u52 Z2657 52),Z6973,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3472⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z4812 u8 8) u86 86),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6078,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2894,(R (R Z7256 u10 10) u74 74),Z2894,Z2894⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1155,(R Z4843 u8 8),Z1155,Z1155⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6092,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2910 u104 104) u116 116),(R (R Z7263 u10 10) u74 74),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4080,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5111 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z6548,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3132 121),Z7655,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z640,Z4444,Z640,Z640⟩,⟨(R u27 Z1571 27),Z5400,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2438,Z6776,Z2438,Z2438⟩,Z3292⟩,⟨⟨(R Z801 u8 8),Z4676,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1787,(R Z5779 u56 56),Z1787,Z1787⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z6993 u104 104),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3539⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3841,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1189 85),(R Z4873 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R (R Z6201 u10 10) u74 74) u104 104),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2941 121),(R (R Z7292 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z4156,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u27 Z1402 27),(R Z5179 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2325,Z6596,Z2325,Z2325⟩,⟨(R Z3181 u30 30),(R Z7742 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z671,Z4512,Z671,Z671⟩,⟨Z1624,(R Z5453 u86 86),Z1624,Z1624⟩,⟨(R u108 Z2473 108),(R Z6840 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3308⟩,⟨⟨Z823,(R Z4733 u8 8),Z823,Z823⟩,⟨(R u52 Z1830 52),(R Z5843 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7015 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R Z4891 u8 8),Z1235,Z1235⟩,⟨(R u108 Z2197 108),(R (R Z6232 u10 10) u74 74),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2975 121),Z7428,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4239 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u30 30),Z5272,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2371,Z6668,Z2371,Z2371⟩,⟨(R u94 Z3204 94),(R Z7775 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R u94 Z1647 94),(R Z5528 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u52 Z2555 52),Z6876,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3341⟩,⟨⟨(R u27 Z941 27),(R Z4766 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1892 101),Z5955,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2801 u86 86),(R (R Z7182 u10 10) u74 74),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3644⟩⟩,⟨⟨⟨Z175,(R Z4008 u8 8),Z175,Z175⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5072,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2258 108),Z6330,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7466 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z565,(R Z4332 u86 86),Z565,Z565⟩,⟨(R u94 Z1542 94),(R Z5325 u86 86),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2406,Z6730,Z2406,Z2406⟩,⟨Z3260,(R Z7816 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u71 Z765 71),Z4620,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1733 u38 38),Z5716,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2639,Z6923,Z2639,Z2639⟩,Z3439⟩,⟨⟨(R u82 Z1018 82),(R Z4796 u8 8),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1959 37),(R (R Z6033 u10 10) u74 74),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2841,(R (R Z7232 u10 10) u74 74),Z2841,Z2841⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3811,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1175 85),(R Z4854 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2096 121),Z6098,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2924 57),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4100,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u91 Z1389 91),(R Z5144 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2285 37),Z6552,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),(R Z7664 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z645,Z4460,Z645,Z645⟩,⟨(R u91 Z1585 91),Z5405,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2445,(R Z6785 u104 104),Z2445,Z2445⟩,Z3296⟩,⟨⟨Z808,Z4692,Z808,Z808⟩,⟨Z1812,(R Z5784 u56 56),Z1812,Z1812⟩,⟨(R u37 Z2703 37),Z6999,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3860,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1201,(R Z4878 u8 8),Z1201,Z1201⟩,⟨Z2148,(R (R Z6209 u10 10) u74 74),Z2148,Z2148⟩,⟨Z2946,Z7356,Z2946,Z2946⟩⟩,⟨⟨(R u71 Z382 71),Z4172,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1422 91),(R Z5188 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2339,(R Z6606 u104 104),Z2339,Z2339⟩,⟨Z3186,(R Z7747 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z686,Z4528,Z686,Z686⟩,⟨(R Z1629 u30 30),(R Z5472 u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2485 u104 104),Z6847,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3312⟩,⟨⟨Z827,(R Z4752 u8 8),Z827,Z827⟩,⟨(R u108 Z1846 108),(R Z5849 u56 56),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2762,Z7026,Z2762,Z2762⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3885,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1245,(R Z4896 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2203 108),(R Z6262 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),Z7444,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4252,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5281 u56 56),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2378,Z6688,Z2378,Z2378⟩,⟨Z3220,Z7786,Z3220,Z3220⟩⟩,⟨⟨Z747,Z4580,Z747,Z747⟩,⟨Z1652,(R Z5568 u56 56),Z1652,Z1652⟩,⟨Z2584,Z6883,Z2584,Z2584⟩,Z3355⟩,⟨⟨(R u91 Z970 91),(R Z4772 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),(R (R Z5963 u10 10) u74 74),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2805 u86 86),(R (R Z7190 u10 10) u74 74),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3663⟩⟩,⟨⟨⟨Z185,(R Z4024 u8 8),Z185,Z185⟩,⟨(R (R Z1329 u18 18) u30 30),Z5078,(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u108 Z2262 108),Z6458,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R Z3075 u44 44),Z7478,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R Z4360 u86 86),(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5359 u56 56),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2414,(R (R Z6754 u10 10) u74 74),Z2414,Z2414⟩,⟨Z3265,Z7836,Z3265,Z3265⟩⟩,⟨⟨Z777,(R Z4636 u56 56),Z777,Z777⟩,⟨Z1750,(R Z5749 u56 56),Z1750,Z1750⟩,⟨(R Z2645 u116 116),Z6934,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3446⟩,⟨⟨(R u82 Z1029 82),(R (R Z4804 u8 8) u86 86),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1970 37),Z6062,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2852,(R (R Z7237 u10 10) u74 74),Z2852,Z2852⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3818,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1180 71),(R Z4863 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u121 Z2109 121),(R (R Z6172 u10 10) u74 74),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2932 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1393 91),Z5155,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2307 101),Z6566,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3155,Z7680,Z3155,Z3155⟩⟩,⟨⟨Z656,Z4476,Z656,Z656⟩,⟨(R u91 Z1592 91),(R Z5413 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2455,Z6791,Z2455,Z2455⟩,Z3300⟩,⟨⟨Z813,Z4704,Z813,Z813⟩,⟨Z1817,(R Z5803 u56 56),Z1817,Z1817⟩,⟨(R Z2722 u21 21),Z7004,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3572⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3864,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1212,(R Z4882 u8 8),Z1212,Z1212⟩,⟨Z2160,(R (R Z6216 u10 10) u74 74),Z2160,Z2160⟩,⟨(R u57 Z2950 57),Z7369,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z390,Z4188,Z390,Z390⟩,⟨(R u91 Z1426 91),Z5203,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2348,(R Z6618 u104 104),Z2348,Z2348⟩,⟨Z3195,Z7758,Z3195,Z3195⟩⟩,⟨⟨(R u94 Z705 94),(R Z4540 u56 56),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1634 94),(R Z5480 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2519 121),Z6853,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3316⟩,⟨⟨(R u82 Z925 82),(R Z4757 u8 8),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5865 u56 56),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7034,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3620⟩⟩,⟨⟨⟨Z141,(R Z3977 u8 8),Z141,Z141⟩,⟨(R Z1249 u86 86),(R (R Z4900 u8 8) u56 56),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u108 Z2250 108),Z6288,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z2998,Z7451,Z2998,Z2998⟩⟩,⟨⟨(R u91 Z546 91),Z4280,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1527 94),Z5304,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2382,Z6719,Z2382,Z2382⟩,⟨Z3239,Z7795,Z3239,Z3239⟩⟩,⟨⟨Z753,Z4588,Z753,Z753⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5634 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2588 u116 116),(R (R Z6907 u10 10) u74 74),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3375⟩,⟨⟨(R u91 Z982 91),(R Z4779 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1936 101),Z5992,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2824,(R (R Z7196 u10 10) u74 74),Z2824,Z2824⟩,Z3690⟩⟩,⟨⟨⟨Z189,(R (R Z4035 u8 8) u56 56),Z189,Z189⟩,⟨(R u27 Z1372 27),Z5086,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2266 108),Z6488,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R Z3100 u116 116),Z7486,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z608,Z4400,Z608,Z608⟩,⟨(R u27 Z1554 27),Z5372,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R (R Z6759 u10 10) u74 74),Z2429,Z2429⟩,⟨Z3271,Z7847,Z3271,Z3271⟩⟩,⟨⟨Z784,Z4652,Z784,Z784⟩,⟨Z1759,(R Z5764 u56 56),Z1759,Z1759⟩,⟨(R u52 Z2651 52),Z6941,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3465⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R (R Z4809 u8 8) u56 56) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6068,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,⟨Z2858,(R (R Z7252 u10 10) u74 74),Z2858,Z2858⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1184 71),(R Z4867 u8 8),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2134,(R (R Z6194 u10 10) u74 74),Z2134,Z2134⟩,⟨(R u121 Z2937 121),(R (R Z7285 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u71 Z346 71),Z4140,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u27 Z1398 27),(R Z5168 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R Z6572 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3166,Z7736,Z3166,Z3166⟩⟩,⟨⟨(R Z666 u69 69),Z4492,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1606,Z5417,Z1606,Z1606⟩,⟨Z2465,(R Z6821 u104 104),Z2465,Z2465⟩,Z3304⟩,⟨⟨Z819,(R Z4720 u56 56),Z819,Z819⟩,⟨Z1822,(R Z5813 u56 56),Z1822,Z1822⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7010 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4886 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2188,(R (R Z6224 u10 10) u74 74),Z2188,Z2188⟩,⟨(R u57 Z2954 57),Z7387,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z405 u104 104),Z4224,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1430 91),(R (R Z5218 u56 56) u86 86),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2354 u38 38),(R Z6626 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u94 Z3200 94),(R Z7770 u104 104),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z712,Z4556,Z712,Z712⟩,⟨Z1642,(R (R Z5504 u56 56) u86 86),Z1642,Z1642⟩,⟨(R u52 Z2544 52),Z6871,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3326⟩,⟨⟨(R (R u82 (R Z932 u81 81) 82) u86 86),(R Z4762 u8 8),(R (R u82 (R Z932 u81 81) 82) u86 86),(R (R u82 (R Z932 u81 81) 82) u86 86)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5890,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,(R (R Z7176 u10 10) u74 74),Z2790,Z2790⟩,Z3637⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3988 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1254,Z5020,Z1254,Z1254⟩,⟨(R u108 Z2254 108),(R Z6317 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7459,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4300 u56 56),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u94 Z1533 94),(R Z5309 u56 56),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2394,Z6725,Z2394,Z2394⟩,⟨Z3247,(R Z7806 u104 104),Z3247,Z3247⟩⟩,⟨⟨(R u71 Z759 71),Z4604,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5698 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2600 52),(R (R Z6912 u10 10) u74 74),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3432⟩,⟨⟨(R u52 Z1007 52),(R (R Z4784 u8 8) u86 86),(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u101 Z1940 101),Z6008,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2831 u56 56),(R (R Z7201 u10 10) u74 74),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3696⟩⟩,⟨⟨⟨Z193,(R Z4048 u8 8),Z193,Z193⟩,⟨(R u91 Z1380 91),(R Z5099 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),(R Z6538 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3111 57),Z7647,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4428,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1564 27),Z5379,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,Z6764,Z2433,Z2433⟩,Z3280⟩,⟨⟨Z793,(R Z4660 u56 56),Z793,Z793⟩,⟨Z1763,Z5774,Z1763,Z1763⟩,⟨(R u52 Z2661 52),(R Z6974 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3475⟩,⟨⟨Z1111,(R (R Z4834 u8 8) u56 56),Z1111,Z1111⟩,⟨Z2016,Z6080,Z2016,Z2016⟩,⟨Z2900,(R (R (R Z7257 u10 10) u74 74) u104 104),Z2900,Z2900⟩,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1157,(R Z4844 u8 8),Z1157,Z1157⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6093,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7264 u10 10) u74 74),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4084,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),Z5112,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),Z6549,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3136 121),Z7658,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z642,Z4448,Z642,Z642⟩,⟨(R u27 Z1572 27),Z5401,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2439,Z6781,Z2439,Z2439⟩,Z3293⟩,⟨⟨(R Z803 u8 8),(R Z4680 u56 56),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1788,Z5780,Z1788,Z1788⟩,⟨(R (R u52 Z2672 52) u56 56),Z6995,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u71 Z1190 71) 85),(R Z4874 u8 8),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R (R Z2143 u10 10) u44 44),(R (R (R Z6202 u10 10) u74 74) u104 104),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2942 121),Z7337,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4160,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u27 Z1403 27),(R Z5183 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2329,Z6598,Z2329,Z2329⟩,⟨(R Z3182 u30 30),(R Z7743 u104 104),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z673,Z4516,Z673,Z673⟩,⟨Z1626,(R Z5465 u86 86),Z1626,Z1626⟩,⟨(R u108 Z2474 108),Z6842,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3309⟩,⟨⟨Z824,(R Z4740 u8 8),Z824,Z824⟩,⟨Z1831,Z5845,Z1831,Z1831⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7022,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,(R Z4892 u8 8),Z1236,Z1236⟩,⟨(R u108 Z2198 108),Z6233,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2976 121),Z7429,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4240 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5273 u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2374,Z6672,Z2374,Z2374⟩,⟨Z3205,Z7782,Z3205,Z3205⟩⟩,⟨⟨Z727,(R Z4573 u56 56),Z727,Z727⟩,⟨(R u94 Z1648 94),Z5545,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2573,Z6877,Z2573,Z2573⟩,Z3351⟩,⟨⟨(R u27 Z945 27),(R Z4767 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),Z5956,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2802 u86 86),(R (R Z7183 u10 10) u74 74),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3645⟩⟩,⟨⟨⟨Z178,(R Z4012 u8 8),Z178,Z178⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5073 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2259 108),Z6332,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3052,Z7474,Z3052,Z3052⟩⟩,⟨⟨Z570,(R Z4352 u86 86),Z570,Z570⟩,⟨(R u94 Z1545 94),(R Z5326 u86 86),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2407,(R (R Z6748 u10 10) u74 74),Z2407,Z2407⟩,⟨Z3262,(R Z7817 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u71 Z768 71),Z4624,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1734 u38 38),(R Z5734 u56 56),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2641 u116 116),Z6926,(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3441⟩,⟨⟨Z1021,(R Z4797 u8 8),Z1021,Z1021⟩,⟨(R u37 Z1960 37),(R (R Z6034 u10 10) u74 74),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,(R (R Z7233 u10 10) u74 74),Z2845,Z2845⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1176 85),(R (R Z4855 u8 8) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2100 121),Z6100,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2929 57),(R (R (R Z7270 u10 10) u74 74) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z4104,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨(R u91 Z1390 91),Z5152,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2290 37),Z6561,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3143 121),(R Z7665 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z647,Z4464,Z647,Z647⟩,⟨(R u91 Z1586 91),(R Z5408 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2449,Z6787,Z2449,Z2449⟩,Z3297⟩,⟨⟨Z809,(R Z4693 u56 56),Z809,Z809⟩,⟨Z1813,(R Z5785 u56 56),Z1813,Z1813⟩,⟨(R u37 Z2708 37),Z7000,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1202,(R (R Z4879 u8 8) u56 56),Z1202,Z1202⟩,⟨(R u108 Z2154 108),(R (R Z6210 u10 10) u74 74),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2947 57),Z7357,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z384 71),(R Z4176 u56 56),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R u91 Z1423 91),(R Z5189 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2341,(R Z6608 u104 104),Z2341,Z2341⟩,⟨(R u94 Z3188 94),Z7754,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4532,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R Z1630 u30 30),(R Z5473 u86 86),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u57 Z2490 57),(R Z6848 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3313⟩,⟨⟨Z828,(R (R Z4753 u8 8) u86 86),Z828,Z828⟩,⟨Z1848,Z5854,Z1848,Z1848⟩,⟨Z2771,Z7028,Z2771,Z2771⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1246,(R Z4897 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2205 108),(R Z6264 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),Z7447,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4256 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5293,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2379,(R (R Z6714 u10 10) u74 74),Z2379,Z2379⟩,⟨Z3231,Z7789,Z3231,Z3231⟩⟩,⟨⟨(R Z749 u7 7),Z4584,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1657,(R Z5582 u56 56),Z1657,Z1657⟩,⟨(R u82 Z2585 82),(R (R Z6901 u10 10) u74 74),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3359⟩,⟨⟨(R u91 Z971 91),(R Z4774 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R (R Z5964 u10 10) u74 74),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2806,(R (R Z7192 u10 10) u74 74),Z2806,Z2806⟩,Z3665⟩⟩,⟨⟨⟨Z186,(R Z4028 u8 8),Z186,Z186⟩,⟨(R u94 (R u82 Z1344 82) 94),Z5083,(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨(R u108 Z2263 108),Z6460,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3090 108),Z7480,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4380,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5366,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2418,(R (R Z6755 u10 10) u74 74),Z2418,Z2418⟩,⟨Z3267,Z7840,Z3267,Z3267⟩⟩,⟨⟨Z778,Z4640,Z778,Z778⟩,⟨Z1752,(R Z5757 u56 56),Z1752,Z1752⟩,⟨Z2646,Z6936,Z2646,Z2646⟩,Z3456⟩,⟨⟨Z1032,(R (R Z4805 u8 8) u86 86),Z1032,Z1032⟩,⟨(R u37 Z1972 37),Z6064,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,(R (R Z7248 u10 10) u74 74),Z2853,Z2853⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R (R Z4864 u8 8) u56 56),Z1181,Z1181⟩,⟨Z2112,(R (R Z6174 u10 10) u74 74),Z2112,Z2112⟩,⟨(R u121 Z2933 121),(R (R Z7281 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u71 Z334 71),Z4120,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u27 Z1395 27),Z5156,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2310 101),Z6568,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3158,Z7681,Z3158,Z3158⟩⟩,⟨⟨Z657,Z4480,Z657,Z657⟩,⟨(R u91 Z1596 91),(R Z5414 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2458 u44 44),Z6792,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3301⟩,⟨⟨Z815,Z4708,Z815,Z815⟩,⟨Z1818,(R Z5807 u56 56),Z1818,Z1818⟩,⟨(R u101 Z2729 101),Z7006,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3574⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4883 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2168 u74 74),(R (R Z6221 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2951 57),(R Z7372 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z391,Z4212,Z391,Z391⟩,⟨(R u91 Z1427 91),(R Z5204 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2350 u38 38),(R Z6620 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u94 Z3197 94),Z7761,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z706,Z4544,Z706,Z706⟩,⟨(R u94 Z1635 94),(R Z5485 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2525 121),Z6854,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3317⟩,⟨⟨(R u82 Z929 82),(R Z4758 u8 8),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u37 Z1879 37),(R Z5869 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7035,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3632⟩⟩,⟨⟨⟨Z161,(R Z3979 u8 8),Z161,Z161⟩,⟨(R Z1250 u86 86),(R Z4901 u8 8),(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u108 Z2251 108),Z6310,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7452,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4288,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1529 94),Z5305,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2388,Z6721,Z2388,Z2388⟩,⟨Z3240,Z7796,Z3240,Z3240⟩⟩,⟨⟨Z754,Z4592,Z754,Z754⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5671,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2594,(R (R Z6908 u10 10) u74 74),Z2594,Z2594⟩,Z3376⟩,⟨⟨(R Z985 u81 81),(R Z4781 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1937 101),Z5994,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2827 u56 56),(R (R Z7197 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3691⟩⟩,⟨⟨⟨Z190,(R (R Z4036 u8 8) u56 56),Z190,Z190⟩,⟨(R u27 Z1377 27),Z5087,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),Z6533,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨Z3105,Z7643,Z3105,Z3105⟩⟩,⟨⟨(R u108 Z609 108),(R Z4408 u56 56),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1558 27),Z5376,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,(R (R Z6761 u10 10) u74 74),Z2430,Z2430⟩,⟨Z3274,Z7848,Z3274,Z3274⟩⟩,⟨⟨Z787,Z4656,Z787,Z787⟩,⟨Z1760,Z5767,Z1760,Z1760⟩,⟨(R u52 Z2655 52),Z6944,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3469⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z4810 u8 8) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 Z1998 101),(R Z6070 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2887,(R (R Z7254 u10 10) u74 74),Z2887,Z2887⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u71 Z1186 71) 85),(R Z4869 u8 8),(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R Z2138 u44 44),(R (R Z6196 u10 10) u74 74),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2938 121),(R (R Z7286 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4144,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u27 Z1399 27),Z5171,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),Z6578,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3172,Z7738,Z3172,Z3172⟩⟩,⟨⟨(R Z668 u69 69),(R Z4500 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1614,(R Z5445 u86 86),Z1614,Z1614⟩,⟨(R u108 Z2467 108),Z6823,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3305⟩,⟨⟨Z820,Z4724,Z820,Z820⟩,⟨(R u52 Z1824 52),(R Z5819 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2738 101),(R Z7011 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1232,(R Z4887 u8 8),Z1232,Z1232⟩,⟨(R Z2193 u44 44),(R (R Z6226 u10 10) u74 74),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),Z7395,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z406,Z4228,Z406,Z406⟩,⟨Z1446,(R Z5219 u86 86),Z1446,Z1446⟩,⟨(R Z2355 u38 38),(R Z6628 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,(R Z7771 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u94 Z713 94),Z4560,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1643 94),(R (R Z5505 u56 56) u86 86),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2547,Z6872,Z2547,Z2547⟩,Z3331⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z4763 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u101 Z1889 101),(R Z5922 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2791,(R (R Z7178 u10 10) u74 74),Z2791,Z2791⟩,Z3639⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z3992 u8 8) u86 86),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5038 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2255 108),(R Z6320 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7462 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4304,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1536 94),(R Z5315 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3257,(R Z7809 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z760,(R Z4608 u56 56),Z760,Z760⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5702 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2601 52),(R (R Z6914 u10 10) u74 74),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3433⟩,⟨⟨(R u52 Z1008 52),(R Z4791 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1941 101),Z6022,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2836,(R (R Z7228 u10 10) u74 74),Z2836,Z2836⟩,Z3707⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4052,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1381 91),(R Z5100 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),(R Z6540 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3112 57),Z7650,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z618,Z4432,Z618,Z618⟩,⟨(R u27 Z1565 27),Z5381,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,Z6769,Z2434,Z2434⟩,Z3283⟩,⟨⟨Z796,Z4664,Z796,Z796⟩,⟨Z1765,(R Z5775 u56 56),Z1765,Z1765⟩,⟨(R u52 Z2662 52),Z6976,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3512⟩,⟨⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4839 u8 8),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6082,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7259 u10 10) u74 74),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z4846 u8 8),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨(R u57 Z2067 57),Z6094,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2915 57),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4088,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1387 91),(R Z5134 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z6550,Z2276,Z2276⟩,⟨(R u121 Z3137 121),(R Z7661 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z643,Z4452,Z643,Z643⟩,⟨(R u91 Z1580 91),Z5402,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2443,Z6783,Z2443,Z2443⟩,Z3294⟩,⟨⟨Z805,Z4684,Z805,Z805⟩,⟨Z1797,Z5782,Z1797,Z1797⟩,⟨(R (R u52 Z2673 52) u56 56),Z6996,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1193 71),(R Z4876 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u108 Z2144 108),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2943 121),Z7341,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u71 Z380 71),Z4164,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1404 27),Z5184,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2335,Z6600,Z2335,Z2335⟩,⟨(R Z3183 u30 30),(R Z7745 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z675,Z4520,Z675,Z675⟩,⟨(R Z1627 u30 30),(R (R Z5469 u56 56) u86 86),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2477,Z6843,Z2477,Z2477⟩,Z3310⟩,⟨⟨Z825,(R Z4744 u8 8),Z825,Z825⟩,⟨(R u52 Z1834 52),(R Z5847 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2753,Z7024,Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1237,(R (R Z4894 u8 8) u56 56),Z1237,Z1237⟩,⟨(R u108 Z2200 108),Z6254,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),Z7431,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z455 u74 74),Z4244,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5276,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2376,Z6681,Z2376,Z2376⟩,⟨Z3211,Z7784,Z3211,Z3211⟩⟩,⟨⟨Z728,(R Z4575 u56 56),Z728,Z728⟩,⟨Z1649,Z5550,Z1649,Z1649⟩,⟨(R u82 Z2574 82),Z6881,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3352⟩,⟨⟨(R u27 Z954 27),(R Z4768 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),(R (R Z5961 u10 10) u74 74),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2803 u86 86),(R (R Z7185 u10 10) u74 74),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3649⟩⟩,⟨⟨⟨Z182,(R Z4016 u8 8),Z182,Z182⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5074,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2260 108),Z6340,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u52 Z3063 52),Z7476,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z582,(R (R Z4353 u56 56) u86 86),Z582,Z582⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5336 u56 56),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨Z2408,(R (R Z6749 u10 10) u74 74),Z2408,Z2408⟩,⟨Z3263,Z7834,Z3263,Z3263⟩⟩,⟨⟨(R u71 Z770 71),Z4628,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1735 u38 38),(R Z5747 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2642 u116 116),Z6927,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3443⟩,⟨⟨(R u82 Z1026 82),(R (R Z4801 u8 8) u86 86),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u37 Z1961 37),(R (R Z6035 u10 10) u74 74),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2847,(R (R Z7235 u10 10) u74 74),Z2847,Z2847⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3816,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R Z4860 u8 8),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u121 Z2102 121),(R (R Z6169 u10 10) u74 74),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z4108 u56 56),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,⟨(R u91 Z1391 91),(R Z5153 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2291 37),Z6562,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),Z7673,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z648,Z4468,Z648,Z648⟩,⟨(R u91 Z1590 91),Z5409,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2450,Z6788,Z2450,Z2450⟩,Z3298⟩,⟨⟨Z811,(R Z4696 u56 56),Z811,Z811⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R u37 Z2712 37),(R Z7001 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3569⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3862,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1203,(R Z4880 u8 8),Z1203,Z1203⟩,⟨(R u108 Z2155 108),(R (R Z6212 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2948 57),Z7360,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z385 71),Z4180,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1424 91),Z5190,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2342,(R Z6609 u104 104),Z2342,Z2342⟩,⟨(R u94 Z3193 94),Z7756,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u94 Z700 94),Z4536,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨Z1631,(R (R Z5477 u56 56) u86 86),Z1631,Z1631⟩,⟨(R u57 Z2493 57),Z6850,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3314⟩,⟨⟨Z829,(R Z4755 u8 8),Z829,Z829⟩,⟨(R u108 Z1853 108),(R Z5863 u56 56),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7029,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3891,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1247,(R (R Z4898 u8 8) u56 56),Z1247,Z1247⟩,⟨Z2207,Z6269,Z2207,Z2207⟩,⟨(R u121 Z2981 121),Z7448,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4272,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u94 Z1483 94),(R Z5294 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2380,Z6715,Z2380,Z2380⟩,⟨Z3233,Z7790,Z3233,Z3233⟩⟩,⟨⟨Z751,Z4585,Z751,Z751⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5613 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2586 82),(R (R Z6902 u10 10) u74 74),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3372⟩,⟨⟨(R u91 Z979 91),(R Z4776 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1901 101),Z5972,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2817,(R (R Z7193 u10 10) u74 74),Z2817,Z2817⟩,Z3666⟩⟩,⟨⟨⟨Z187,(R Z4032 u8 8),Z187,Z187⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z5084 u56 56),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R u108 Z2264 108),(R Z6464 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3094 108),Z7481,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z598 108),Z4384,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z5369 u56 56),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2421,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2421,Z2421⟩,⟨Z3268,Z7841,Z3268,Z3268⟩⟩,⟨⟨Z780,Z4644,Z780,Z780⟩,⟨Z1755,Z5759,Z1755,Z1755⟩,⟨(R u52 Z2649 52),(R Z6938 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3462⟩,⟨⟨(R Z1040 u116 116),(R (R Z4806 u8 8) u86 86),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1995 101),Z6066,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2855,(R (R (R Z7249 u10 10) u74 74) u104 104),Z2855,Z2855⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1182 71),(R Z4865 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2117,(R (R Z6176 u10 10) u74 74),Z2117,Z2117⟩,⟨(R u121 Z2934 121),(R (R Z7282 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u71 Z335 71),Z4124,(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u27 Z1396 27),(R Z5161 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2311 101),(R Z6569 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3160,(R Z7733 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z660,Z4484,Z660,Z660⟩,⟨(R u91 Z1597 91),Z5415,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2462 108),Z6819,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3302⟩,⟨⟨Z817,(R Z4712 u56 56),Z817,Z817⟩,⟨Z1819,(R Z5811 u56 56),Z1819,Z1819⟩,⟨(R u101 Z2732 101),Z7007,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4884 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2170,(R (R Z6222 u10 10) u74 74),Z2170,Z2170⟩,⟨(R u57 Z2952 57),Z7383,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z393,Z4216,Z393,Z393⟩,⟨(R u91 Z1428 91),(R Z5213 u86 86),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2351 u38 38),(R Z6622 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,Z7762,Z3198,Z3198⟩⟩,⟨⟨(R u94 Z707 94),Z4548,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1636 94),(R (R Z5490 u56 56) u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2537 u81 81),Z6855,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3321⟩,⟨⟨(R (R u82 (R Z930 u81 81) 82) u86 86),(R Z4759 u8 8),(R (R u82 (R Z930 u81 81) 82) u86 86),(R (R u82 (R Z930 u81 81) 82) u86 86)⟩,⟨(R u37 Z1880 37),(R Z5870 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2781,Z7036,Z2781,Z2781⟩,Z3633⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z3980 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1251 u86 86),Z4988,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u108 Z2252 108),Z6314,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7453 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4292,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1530 94),(R Z5307 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2389,Z6722,Z2389,Z2389⟩,⟨Z3245,(R Z7803 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u71 Z755 71),Z4596,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5676 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2595 52),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3378⟩,⟨⟨Z989,(R Z4782 u8 8),Z989,Z989⟩,⟨(R u101 Z1938 101),Z5996,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2829 u56 56),(R (R Z7199 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3692⟩⟩,⟨⟨⟨Z191,(R Z4040 u8 8),Z191,Z191⟩,⟨(R u91 Z1378 91),(R Z5090 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),Z6534,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3106 57),(R Z7644 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z610 108),Z4412,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1559 27),Z5377,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,(R (R Z6762 u10 10) u74 74),Z2431,Z2431⟩,⟨Z3276,Z7852,Z3276,Z3276⟩⟩,⟨⟨Z789,(R Z4657 u56 56),Z789,Z789⟩,⟨Z1761,(R Z5770 u56 56),Z1761,Z1761⟩,⟨(R u52 Z2656 52),Z6972,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3470⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R Z4811 u8 8) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6072 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2889,(R (R Z7255 u10 10) u74 74),Z2889,Z2889⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3837,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 Z1187 85),(R Z4870 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z6198 u10 10) u74 74),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),(R (R Z7290 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4148,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u27 Z1400 27),(R Z5174 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6580,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3175,Z7739,Z3175,Z3175⟩⟩,⟨⟨(R Z669 u69 69),Z4504,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1616,(R (R Z5450 u56 56) u86 86),Z1616,Z1616⟩,⟨(R u108 Z2468 108),Z6827,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3306⟩,⟨⟨Z821,Z4728,Z821,Z821⟩,⟨Z1825,(R Z5828 u56 56),Z1825,Z1825⟩,⟨(R u101 Z2740 101),(R Z7013 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1233,(R Z4888 u8 8),Z1233,Z1233⟩,⟨(R Z2194 u44 44),(R (R Z6228 u10 10) u74 74),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2973 121),Z7424,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z424 1),Z4232,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1447,(R Z5221 u86 86),Z1447,Z1447⟩,⟨Z2358,Z6656,Z2358,Z2358⟩,⟨(R u94 Z3202 94),(R Z7773 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4564,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1644 94),(R Z5506 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u52 Z2552 52),Z6873,(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3337⟩,⟨⟨(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R Z4764 u8 8) u56 56),(R (R u82 (R Z934 u81 81) 82) u86 86),(R (R u82 (R Z934 u81 81) 82) u86 86)⟩,⟨(R u101 Z1890 101),Z5953,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2796,(R (R Z7179 u10 10) u74 74),Z2796,Z2796⟩,Z3641⟩⟩,⟨⟨⟨Z172,(R Z3996 u8 8),Z172,Z172⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5065,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2256 108),Z6325,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7463 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4308,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1538 94),(R Z5318 u86 86),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2403,Z6728,Z2403,Z2403⟩,⟨Z3258,(R Z7810 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u71 Z761 71),Z4612,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1712,(R Z5703 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2604 52),(R (R Z6915 u10 10) u74 74),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3434⟩,⟨⟨(R Z1010 u18 18),(R Z4792 u8 8),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R Z1957 u104 104),Z6026,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2837,(R (R Z7229 u10 10) u74 74),Z2837,Z2837⟩,Z3708⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4060,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1382 91),(R Z5101 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),Z6545,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3118 57),(R Z7652 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z621,Z4436,Z621,Z621⟩,⟨(R u27 Z1566 27),(R Z5386 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2435,Z6773,Z2435,Z2435⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z798 u8 8),Z4668,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1773,Z5776,Z1773,Z1773⟩,⟨(R u52 Z2663 52),Z6980,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3527⟩,⟨⟨(R (R (R Z1120 u18 18) u21 21) u30 30),(R Z4841 u8 8),(R (R (R Z1120 u18 18) u21 21) u30 30),(R (R (R Z1120 u18 18) u21 21) u30 30)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6084,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2907 u116 116),(R (R Z7260 u10 10) u74 74),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30204 ok30204)
