import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s20396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 106113677910173) (lf 9298023798844391161900) (lf 106113677910173) (lf 106113677910173)) (lf 13490495625) (lf 2007157)) (node (node (lf 900812293645844612) (lf 1026927927893983260) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1342130966965354530) (lf 87970459942926) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 6241869851) (lf 141304224719085)) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 104466222637210) (lf 8117450185926272122912) (lf 104466222637210) (lf 104466222637210)) (lf 123710025212065) (lf 3326217)) (node (node (lf 121506840682651) (lf 125354795368476) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819226783) (lf 127558113624156) (lf 12819226783) (lf 12819226783)) (lf 136904835899561) (lf 3227973))) (node (node (node (lf 1138823) (lf 12080734260) (lf 1138823) (lf 1138823)) (node (lf 15235080355) (lf 127552476479496) (lf 15235080355) (lf 15235080355)) (lf 5302181903) (lf 16980549845)) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 130854635823270) (lf 87970862596116) (lf 130854635823270) (lf 130854635823270)) (lf 53332555767837) (lf 69826438225983)) (node (node (lf 88520954912905) (lf 1117002671837872200) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977629) (lf 130855037943876) (lf 35738221977629) (lf 35738221977629)) (lf 1876069) (lf 3277077)) (node (node (lf 121508719730829) (lf 125355869110316) (lf 121508719730829) (lf 121508719730829)) (lf 9445602264933595545760) (lf 1126030764565946594) (lf 3490133))) (node (node (node (lf 4630683653) (lf 15436177510) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631024772) (lf 8559955859918876213260) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 51132995625029) (lf 2056315)) (node (node (lf 10403111059) (lf 1035935128222482476) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 140747421515796) (lf 1564857) (lf 1564857)) (lf 1135030266232520860) (lf 70927023808609)) (node (node (lf 102815008792731) (lf 1026943873429831776) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100906021037) (lf 130857722298476) (lf 139100906021037) (lf 139100906021037)) (lf 1892455) (lf 3375401)) (node (node (lf 105014166282395) (lf 123159530176596) (lf 105014166282395) (lf 105014166282395)) (lf 11953940559313576148996) (lf 1135037413930598572) (lf 3457381))) (node (node (node (lf 10134560903) (lf 963877532842246168) (lf 10134560903) (lf 10134560903)) (node (lf 1384489) (lf 127552744914956) (lf 1384489) (lf 1384489)) (lf 1098995421161226388) (lf 2072701)) (node (node (lf 99516339658901) (lf 954870335466537012) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526453) (lf 108861986488346) (lf 12953526453) (lf 12953526453)) (lf 140202699612319) (lf 17249050849)) (node (node (lf 51131384569883) (lf 1144050657881211000) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592315) (lf 122058944790596) (lf 4362592315) (lf 4362592315)) (lf 66527500755017) (lf 3506487)) (node (node (lf 8191210140627843104910) (lf 9150449837458353291292) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1035945575462789314) (lf 17248936169) (lf 3309935)))) (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 123705863938201) (lf 9298023803242437673012) (lf 123705863938201) (lf 123705863938201)) (lf 745539) (lf 8121131061)) (node (node (lf 1155211) (lf 878300893987373086) (lf 1155211) (lf 1155211)) (node (lf 7315234829) (lf 108861181181966) (lf 7315234829) (lf 7315234829)) (lf 14832853203) (lf 139104664527069)) (node (node (lf 10671546503) (lf 1026927930309902400) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688218) (lf 127554087092256) (lf 137451705688218) (lf 137451705688218)) (lf 17248821469) (lf 3260685)) (node (node (lf 103914386186381) (lf 139648446742556) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567457) (lf 129757271130206) (lf 70922862567457) (lf 70922862567457)) (lf 136904835670185) (lf 3162439))) (node (node (node (lf 1204363) (lf 12886040640) (lf 1204363) (lf 1204363)) (node (lf 12148121769) (lf 127552476479496) (lf 12148121769) (lf 12148121769)) (lf 1843401) (lf 16443416757)) (node (node (lf 9961593105864873598982) (lf 954870334661230632) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1482805) (lf 127553281785876) (lf 1482805) (lf 1482805)) (lf 12839366271999406669852) (lf 141304358985951)) (node (node (lf 720660063086346376) (lf 1008922877850550356) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570810925) (lf 129755660517446) (lf 68723570810925) (lf 68723570810925)) (lf 13134604255219359170628) (lf 3522841)) (node (node (lf 8117414155484147122316) (lf 102266661453876) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 565315) (lf 1639378441399517284) (lf 3178845))) (node (node (node (lf 13221568645) (lf 16912572540) (lf 13221568645) (lf 13221568645)) (node (lf 6912548903) (lf 7231817308207136849932) (lf 6912548903) (lf 6912548903)) (lf 12544308438262509879364) (lf 8523833403)) (node (node (lf 29139004497941) (lf 878300895061114926) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564823) (lf 8117288053041151606810) (lf 1564823) (lf 1564823)) (lf 69825498701911) (lf 70926889590849)) (node (node (lf 8043618171440365453450) (lf 1135030264486920288) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472885) (lf 8707746011679214305340) (lf 139101174472885) (lf 139101174472885)) (lf 13208364209916567142438) (lf 3162411)) (node (node (lf 122606352326799) (lf 138553498501216) (lf 122606352326799) (lf 122606352326799)) (lf 1026937276696404162) (lf 13503584176538450182222) (lf 3424615))) (node (node (node (lf 11208351879) (lf 1116999920173121560) (lf 11208351879) (lf 11208351879)) (node (lf 1333122668064743432) (lf 8117414146134136815628) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 52232641470535) (lf 70926889558109)) (node (node (lf 6641530511650192507012) (lf 1116999922052169780) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526441) (lf 129752707727386) (lf 12953526441) (lf 12953526441)) (lf 1144037465621479582) (lf 17249018049)) (node (node (lf 33537319477261) (lf 102264782405656) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341791) (lf 140750642741316) (lf 4228341791) (lf 4228341791)) (lf 66527500738601) (lf 3440955)) (node (node (lf 35736342749213) (lf 9150593952646429409308) (lf 35736342749213) (lf 35736342749213)) (lf 1035945575395639430) (lf 2105581) (lf 3506547)))) (node (node (node (node (lf 548883) (lf 13087506460) (lf 548883) (lf 548883)) (node (lf 1008894837821505688) (lf 9298276015816687157320) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 1794243) (lf 7852564565)) (node (node (lf 147336437276676) (lf 954870333990141982) (lf 147336437276676) (lf 147336437276676)) (node (lf 15906218125) (lf 84672327663636) (lf 15906218125) (lf 15906218125)) (lf 16846151899) (lf 9445872513900345131228)) (node (node (lf 1253401) (lf 1135014321366990912) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 107764756545596) (lf 35738222026781) (lf 35738222026781)) (lf 1153045214564941984) (lf 3211535)) (node (node (lf 103914654638229) (lf 126455112319016) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691421857) (lf 130857453863016) (lf 106115691421857) (lf 106115691421857)) (lf 7449960547) (lf 3342663))) (node (node (node (lf 1597587) (lf 14228217940) (lf 1597587) (lf 1597587)) (node (lf 15369314437) (lf 5682263784414951669772) (lf 15369314437) (lf 15369314437)) (lf 14430150867) (lf 13872528070710125199416)) (node (node (lf 95668115988618) (lf 1135014319756378152) (lf 95668115988618) (lf 95668115988618)) (node (lf 12685090997) (lf 8117450179329202356244) (lf 12685090997) (lf 12685090997)) (lf 123709890978005) (lf 1153061709118554302)) (node (node (lf 828750302635262088) (lf 1135023667417153620) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 95509714816837451367415836) (lf 1900648) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 15906709733) (lf 3277083)) (node (node (lf 34636831121435) (lf 105565599039546) (lf 34636831121435) (lf 34636831121435)) (lf 1614019) (lf 1639378441399468076) (lf 3342685))) (node (node (node (lf 1220741) (lf 878287699444989976) (lf 1220741) (lf 1220741)) (node (lf 11342766215) (lf 6936696424625011425292) (lf 11342766215) (lf 11342766215)) (lf 117112149942421) (lf 16980599003)) (node (node (lf 83418980732527781374738436) (lf 963877534318641198) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 122056126218266) (lf 3825639449) (lf 3825639449)) (lf 105784551419033653416149022) (lf 141304359002337)) (node (node (lf 18143888236557) (lf 1117018065000661092) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996946589) (lf 122058407919676) (lf 103915996946589) (lf 103915996946589)) (lf 1071984270166999206) (lf 3375413)) (node (node (lf 105014032031887) (lf 139654620758136) (lf 105014032031887) (lf 105014032031887)) (lf 1630279) (lf 16040943791) (lf 3178861))) (node (node (node (lf 1122313) (lf 878288799225069596) (lf 1122313) (lf 1122313)) (node (lf 15637881001) (lf 108861046964236) (lf 15637881001) (lf 15637881001)) (lf 122060220809414) (lf 68727329366109)) (node (node (lf 7822230220957683957892) (lf 900827140340645946) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622825) (lf 108862389141536) (lf 16711622825) (lf 16711622825)) (lf 70925010329693) (lf 3252619)) (node (node (lf 51129237020685) (lf 136349643374616) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341855) (lf 8560289157077627813956) (lf 8523341855) (lf 8523341855)) (lf 128108608659625) (lf 3350935)) (node (node (lf 35736342732825) (lf 9150620974244193681436) (lf 35736342732825) (lf 35736342732825)) (lf 57729259986953) (lf 1666398940121808978) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 8559955857719852957704) (lf 319523) (lf 319523)) (lf 1925259) (lf 16712114405)) (node (node (lf 774704907278172292) (lf 1116979578335592478) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468943) (lf 84672327663636) (lf 7449468943) (lf 7449468943)) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (node (lf 10330428896601853558792) (lf 963880284506996808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860085) (lf 1605700) (lf 68723570860085) (lf 68723570860085)) (lf 15772459235) (lf 3326223)) (node (node (lf 121508719763613) (lf 105564659515436) (lf 121508719763613) (lf 121508719763613)) (node (lf 141300197728417) (lf 140753461313646) (lf 141300197728417) (lf 141300197728417)) (lf 15906726115) (lf 3260747))) (node (node (node (lf 1409359877) (lf 15033524320) (lf 1409359877) (lf 1409359877)) (node (lf 810742502202294404) (lf 7231790286609372577804) (lf 810742502202294404) (lf 810742502202294404)) (lf 14430134419) (lf 1153058410180968632)) (node (node (lf 10109185061857406386195) (lf 878304193461829676) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 134702859460757) (lf 8560181044298291658772) (lf 134702859460757) (lf 134702859460757)) (lf 139103322218653) (lf 2105473)) (node (node (lf 10404368998033204142098) (lf 1035945575126450262) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115557187741) (lf 122060555403356) (lf 106115557187741) (lf 106115557187741)) (lf 16443613413) (lf 3490079)) (node (node (lf 52231030431759) (lf 123158187999296) (lf 52231030431759) (lf 52231030431759)) (lf 1613893) (lf 139104127639725) (lf 3490145))) (node (node (node (lf 1006706695) (lf 878304192119652376) (lf 1006706695) (lf 1006706695)) (node (lf 11745419399) (lf 107761535320076) (lf 11745419399) (lf 11745419399)) (lf 134704470204565) (lf 17114816699)) (node (node (lf 99516339626131) (lf 1135014320159031342) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705081) (lf 7231970438291049119770) (lf 8120705081) (lf 8120705081)) (lf 140202833862871) (lf 17249067201)) (node (node (lf 33537051025429) (lf 1135033563021803622) (lf 33537051025429) (lf 33537051025429)) (node (lf 7084401006900703232156) (lf 8707908141265799938108) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1908841) (lf 3522869)) (node (node (lf 122608365592719) (lf 8486258964412544385052) (lf 122608365592719) (lf 122608365592719)) (lf 98531217785703672605851654) (lf 131407411994799) (lf 3342701))) (node (node (node (lf 110511187370117) (lf 878307490923020316) (lf 110511187370117) (lf 110511187370117)) (node (lf 3959808045) (lf 129751768203276) (lf 3959808045) (lf 3959808045)) (lf 999917328870719638) (lf 141304224768189)) (node (node (lf 5838675991) (lf 1116999922454822970) (lf 5838675991) (lf 5838675991)) (node (lf 4094124059) (lf 127554087092256) (lf 4094124059) (lf 4094124059)) (lf 1585337444088922144) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 105563585773596) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17114341567) (lf 129755660517446) (lf 17114341567) (lf 17114341567)) (lf 16712016101) (lf 3522881)) (node (node (lf 10625756950164884652056) (lf 7084360466799689891884) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 15638012103) (lf 2056419) (lf 3506553))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 123705863954589) (lf 9298113871936450363438) (lf 123705863954589) (lf 123705863954589)) (lf 15638012041) (lf 8389599349)) (node (node (lf 7379454317793297612932) (lf 1116999920441557020) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 107761669537806) (lf 1417261) (lf 1417261)) (lf 8255168603) (lf 141304224719069)) (node (node (lf 14429659287) (lf 963877535526600768) (lf 14429659287) (lf 14429659287)) (node (lf 137451705696443) (lf 108862389141536) (lf 137451705696443) (lf 137451705696443)) (lf 17248821471) (lf 3178765)) (node (node (lf 86322065875085) (lf 126454307012636) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114325167) (lf 129757136912476) (lf 17114325167) (lf 17114325167)) (lf 16712016073) (lf 3260741))) (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (node (lf 11611218083) (lf 107761266884616) (lf 11611218083) (lf 11611218083)) (lf 7449862223) (lf 16980549813)) (node (node (lf 1216014782356905990) (lf 878296496611885096) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 130853629116558) (lf 8117288049742616723476) (lf 130853629116558) (lf 130853629116558)) (lf 68725987057693) (lf 14093889002893577404510)) (node (node (lf 101715631349909) (lf 1135017070347386952) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311925) (lf 1622086) (lf 68723839311925) (lf 68723839311925)) (lf 59930430971973) (lf 3375385)) (node (node (lf 8117288054694580748428) (lf 136350985551916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1153027620231151776) (lf 1941613) (lf 3359063))) (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631073924) (lf 5903651734897633214476) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 46734814781461) (lf 8523849851)) (node (node (lf 14161240211) (lf 1116999921515298860) (lf 14161240211) (lf 14161240211)) (node (lf 1515687) (lf 8560280123490093989908) (lf 1515687) (lf 1515687)) (lf 1135028616763703452) (lf 70927023808577)) (node (node (lf 120407194837147) (lf 1035951072684589152) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100906021021) (lf 107764756545596) (lf 139100906021021) (lf 139100906021021)) (lf 61029942616135) (lf 3408169)) (node (node (lf 122606352326811) (lf 138552693194836) (lf 122606352326811) (lf 122606352326811)) (lf 11953940565910645915652) (lf 1957999) (lf 3539301))) (node (node (node (lf 11208302727) (lf 1008913529116033048) (lf 11208302727) (lf 11208302727)) (node (lf 1333122668064743462) (lf 129751768203276) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 9003002017000365523092) (lf 70926889607277)) (node (node (lf 117108525703317) (lf 963877534721294388) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622761) (lf 120956614574106) (lf 12416622761) (lf 12416622761)) (lf 140202699579551) (lf 17249050817)) (node (node (lf 18143888187405) (lf 1144052856904466556) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592303) (lf 127556503011396) (lf 4362592303) (lf 4362592303)) (lf 66527500754985) (lf 3522871)) (node (node (lf 8191210140627843072142) (lf 9371810766343270563868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 963880284776317062) (lf 1958121) (lf 3482023)))) (node (node (node (node (lf 286727) (lf 10201686040) (lf 286727) (lf 286727)) (node (lf 123708011454621) (lf 9298023806540972556346) (lf 123708011454621) (lf 123708011454621)) (lf 876611) (lf 8389566565)) (node (node (lf 1171595) (lf 878304192522305566) (lf 1171595) (lf 1171595)) (node (lf 59927477723149) (lf 122055320911886) (lf 59927477723149) (lf 59927477723149)) (lf 16846135515) (lf 139104664527037)) (node (node (lf 14429708439) (lf 1035935129564659776) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 129753110380576) (lf 1548349) (lf 1548349)) (lf 15101304993) (lf 3293453)) (node (node (lf 121506572230797) (lf 94568603549726) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806208975238779568160) (lf 130856782774366) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 1925227) (lf 3211591))) (node (node (node (lf 1335435) (lf 13087801408) (lf 1335435) (lf 1335435)) (node (lf 11611218053) (lf 129751499767816) (lf 11611218053) (lf 11611218053)) (lf 1835208) (lf 9298276040562678857908)) (node (node (lf 96217938911367) (lf 1008913530189774888) (lf 96217938911367) (lf 96217938911367)) (node (lf 1387172460931514421) (lf 7231970434992514236436) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 12839492374438441861148) (lf 141304358756543)) (node (node (lf 828750302635278484) (lf 1026937276360065108) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570810909) (lf 130855172161606) (lf 68723570810909) (lf 68723570810909)) (lf 130307497681093) (lf 3162395)) (node (node (lf 8117414157133615890572) (lf 105565196386356) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 581699) (lf 1639370194860933164) (lf 3244381))) (node (node (node (lf 10000375941) (lf 16913031292) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 84671790792716) (lf 6912598055) (lf 6912598055)) (lf 12544308438262509879316) (lf 8255266875)) (node (node (lf 46731190542357) (lf 878307492130979886) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 108861986488346) (lf 1368215) (lf 1368215)) (lf 53332690001951) (lf 70926889394241)) (node (node (lf 8043618172539877081226) (lf 1144037459983581280) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557073053) (lf 9445615774628938547260) (lf 106115557073053) (lf 106115557073053)) (lf 131407277777095) (lf 3195179)) (node (node (lf 122608365609119) (lf 139653010145376) (lf 122608365609119) (lf 122608365609119)) (lf 954873085387358340) (lf 13503516619794991923246) (lf 3457383))) (node (node (node (lf 13355835527) (lf 1135014318682636312) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 107761535320076) (lf 11342766217) (lf 11342766217)) (lf 1540282755446358038) (lf 70926889492573)) (node (node (lf 7822122132367603810436) (lf 1135014320561684532) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526425) (lf 130852219371546) (lf 12953526425) (lf 12953526425)) (lf 1144037465621446814) (lf 17248821441)) (node (node (lf 51129505521677) (lf 116558433779736) (lf 51129505521677) (lf 51129505521677)) (node (lf 8523341883) (lf 8191345268403510935620) (lf 8523341883) (lf 8523341883)) (lf 66527500509225) (lf 3506491)) (node (node (lf 35736342749209) (lf 9371954881531346681884) (lf 35736342749209) (lf 35736342749209)) (lf 1646665) (lf 2105577) (lf 3539315)))) (node (node (node (node (lf 548899) (lf 10604339230) (lf 548899) (lf 548899)) (node (lf 1008911880453079196) (lf 9372081006510169096264) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1925315) (lf 7852564533)) (node (node (lf 147337511018500) (lf 963877533244899358) (lf 147337511018500) (lf 147337511018500)) (node (lf 130304812884109) (lf 6936669407425293664276) (lf 130304812884109) (lf 130304812884109)) (lf 14967070875) (lf 9445872513900345131196)) (node (node (lf 18143619768329) (lf 1144019867797536832) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723839311931) (lf 1540156) (lf 68723839311931) (lf 68723839311931)) (lf 6913040483) (lf 3244303)) (node (node (lf 121506840682645) (lf 136350717116456) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197744829) (lf 140753058660456) (lf 141300197744829) (lf 141300197744829)) (lf 8255299691) (lf 3162443))) (node (node (node (lf 1597603) (lf 14228676692) (lf 1597603) (lf 1597603)) (node (lf 12148121733) (lf 5903624713299868942348) (lf 12148121733) (lf 12148121733)) (lf 14698586323) (lf 1693423836756607032)) (node (node (lf 783713206178758790) (lf 1144021519011135528) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 8707745989688981749780) (lf 103916265447573) (lf 103916265447573)) (lf 121510733455517) (lf 1153061709118423230)) (node (node (lf 32437673631771) (lf 1144030866671910996) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714830349899516968988) (lf 1933420) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 16443580645) (lf 3293467)) (node (node (lf 52229017165851) (lf 138550948364346) (lf 52229017165851) (lf 52229017165851)) (lf 1630403) (lf 15906726117) (lf 3162463))) (node (node (node (lf 13221666949) (lf 878288798956634136) (lf 13221666949) (lf 13221666949)) (node (lf 15503532199) (lf 7231844329804901122060) (lf 15503532199) (lf 15503532199)) (lf 134705007206597) (lf 16980598971)) (node (node (lf 83418980840616371454885892) (lf 1008913530592428078) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639541) (lf 127553684439066) (lf 8120639541) (lf 8120639541)) (lf 105785658228184424664121374) (lf 141304359002305)) (node (node (lf 33537319477275) (lf 1135032463510175844) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100905971885) (lf 129754989428796) (lf 139100905971885) (lf 139100905971885)) (lf 1044962122311188646) (lf 3391797)) (node (node (lf 122606218076303) (lf 139654889193596) (lf 122606218076303) (lf 122606218076303)) (lf 56630687899719) (lf 17114718439) (lf 3195245))) (node (node (node (lf 40134926082057) (lf 878296495806578716) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749897) (lf 120955675049996) (lf 15637749897) (lf 15637749897)) (lf 122060220809366) (lf 68726792364093)) (node (node (lf 7822230220957885309060) (lf 954870335869190202) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711622809) (lf 1310752) (lf 16711622809) (lf 16711622809)) (lf 53332690051105) (lf 3318163)) (node (node (lf 51131384569877) (lf 138548666662936) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575611) (lf 120959567364166) (lf 12953575611) (lf 12953575611)) (lf 16712016103) (lf 3375425)) (node (node (lf 53328528777241) (lf 9372062967922403770396) (lf 53328528777241) (lf 53328528777241)) (lf 57729259970569) (lf 2056437) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 13087637548) (lf 1204357) (lf 1204357)) (node (lf 811043) (lf 84671522357256) (lf 811043) (lf 811043)) (lf 128657491771530) (lf 16712114389)) (node (node (lf 85771370446980) (lf 1116999920575774750) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384938639) (lf 8117261028144852451348) (lf 131403384938639) (lf 131403384938639)) (lf 1810525) (lf 9445872510601273245884)) (node (node (lf 10330428900450345598984) (lf 1008916280780783688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860077) (lf 120959433146436) (lf 68723570860077) (lf 68723570860077)) (lf 15772475619) (lf 3490067)) (node (node (lf 103914386137229) (lf 109962706092076) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197695649) (lf 8781695136252470034526) (lf 141300197695649) (lf 141300197695649)) (lf 16846266603) (lf 3293515))) (node (node (node (lf 4630585349) (lf 15033983072) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631073954) (lf 7305577262904345001996) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 14698569875) (lf 140754200461496)) (node (node (lf 10134659219) (lf 878307491996762156) (lf 10134659219) (lf 10134659219)) (node (lf 16443154581) (lf 120956211920916) (lf 16443154581) (lf 16443154581)) (lf 139103053717661) (lf 70927023841401)) (node (node (lf 10404369013426501156891) (lf 1117010368419266646) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399665325) (lf 129757136912476) (lf 103916399665325) (lf 103916399665325)) (lf 15906676933) (lf 3178785)) (node (node (lf 86441664369572614550798358) (lf 136352327729216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55531042054213) (lf 16980484325) (lf 3514795))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 15503581351) (lf 1146892) (lf 15503581351) (lf 15503581351)) (lf 1098999269653364932) (lf 16846250171)) (node (node (lf 117108525670547) (lf 878304193998700596) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825541145) (lf 8117414153830718210074) (lf 3825541145) (lf 3825541145)) (lf 123710025162911) (lf 17249050873)) (node (node (lf 51129237069845) (lf 1144040762276560998) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401697948) (lf 108864805060676) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66527500755045) (lf 3359031)) (node (node (lf 7010483411371519295630) (lf 9150341751067296202780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 98531217821732469624815622) (lf 140203773452463) (lf 3211631))) (node (node (node (lf 110512261243017) (lf 900827138327379996) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342104577880981538) (lf 130851279847436) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 1794139) (lf 139105067180253)) (node (node (lf 5838725143) (lf 1135014320964337722) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751533025091610) (lf 129753110380576) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1585337444088905760) (lf 3178761)) (node (node (lf 88521223397525) (lf 109961632350236) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 130855172161606) (lf 12819325103) (lf 12819325103)) (lf 15638241481) (lf 3547567)) (node (node (lf 87046201075363972919820312) (lf 9297969755648862617644) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 13490512009) (lf 2056403) (lf 3187075))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 7084387492795500675124) (lf 123705863954585) (lf 123705863954585)) (lf 1044945627757707400) (lf 8121131109)) (node (node (lf 900812294652502150) (lf 1135014318951071772) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4094009357) (lf 1163278) (lf 4094009357) (lf 4094009357)) (lf 6376087579) (lf 141304224719037)) (node (node (lf 10671546515) (lf 1008911878976176192) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261210) (lf 120957017227296) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 15101321377) (lf 3195149)) (node (node (lf 103914386186389) (lf 136349911810076) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325151) (lf 140752253354076) (lf 17114325151) (lf 17114325151)) (lf 16712016041) (lf 3293509))) (node (node (node (lf 1335431) (lf 12483387450) (lf 1335431) (lf 1335431)) (node (lf 15369314467) (lf 108860778528776) (lf 15369314467) (lf 15369314467)) (lf 6375989263) (lf 16443547861)) (node (node (lf 1216014783430647814) (lf 878307491728326696) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 130854635823246) (lf 1212436) (lf 130854635823246) (lf 130854635823246)) (lf 68725718556701) (lf 14093889002893577404478)) (node (node (lf 101715094446217) (lf 1144024269602144328) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311917) (lf 120959567364166) (lf 68723839311917) (lf 68723839311917)) (lf 64328745918533) (lf 3408153)) (node (node (lf 8117414157133615939732) (lf 138550008840236) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231119008) (lf 68726792478821) (lf 3408215))) (node (node (node (lf 10000343173) (lf 16644137080) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 84671790792716) (lf 1368103) (lf 1368103)) (lf 64327672045637) (lf 8389615723)) (node (node (lf 945840594210685075) (lf 1135014320024813612) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515671) (lf 6936696432321592819738) (lf 1515671) (lf 1515671)) (lf 1135030266232471708) (lf 70927023611969)) (node (node (lf 6862900449933387776138) (lf 1117015862219309152) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138605) (lf 8117450201319434911804) (lf 106115557138605) (lf 106115557138605)) (lf 13208364209916567371814) (lf 3457321)) (node (node (lf 88521357582479) (lf 139652204838996) (lf 88521357582479) (lf 88521357582479)) (lf 125908377215173) (lf 69826438324271) (lf 3359079))) (node (node (node (lf 13355786375) (lf 1026927927625547800) (lf 13355786375) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 130851279847436) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1098999269653250196) (lf 70926889607261)) (node (node (lf 117110136316053) (lf 1008913530995081268) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 122056126218266) (lf 12416622745) (lf 12416622745)) (lf 1144037465621479638) (lf 141304224555201)) (node (node (lf 33537319477269) (lf 85772107743256) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592287) (lf 129755526299716) (lf 4362592287) (lf 4362592287)) (lf 57731273269289) (lf 3359035)) (node (node (lf 1318945) (lf 8265105201110486532124) (lf 1318945) (lf 1318945)) (lf 1035937878814244998) (lf 2105583) (lf 3391859)))) (node (node (node (node (lf 548871) (lf 13087473688) (lf 548871) (lf 548871)) (node (lf 123708011454617) (lf 9298059838636526469184) (lf 123708011454617) (lf 123708011454617)) (lf 876635) (lf 8389566549)) (node (node (lf 1269899) (lf 864777999202385950) (lf 1269899) (lf 1269899)) (node (lf 12684992653) (lf 127552879132686) (lf 12684992653) (lf 12684992653)) (lf 14832853147) (lf 139104664395965)) (node (node (lf 14429642887) (lf 1116998270033264704) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 130852622024736) (lf 35738222026805) (lf 35738222026805)) (lf 141302345474209) (lf 3326221)) (node (node (lf 121508719730843) (lf 105563719991326) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 140752387571806) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 7449976939) (lf 3227975))) (node (node (node (lf 1597579) (lf 13422911560) (lf 1597579) (lf 1597579)) (node (lf 15369347241) (lf 130851011411976) (lf 15369347241) (lf 15369347241)) (lf 5839167571) (lf 2039929)) (node (node (lf 86871016292486) (lf 1026927928699289640) (lf 86871016292486) (lf 86871016292486)) (node (lf 11363716799950966136852) (lf 8117414150532183326740) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 12839492372788973043740) (lf 140203773386943)) (node (node (lf 828746454143238280) (lf 1035944475614822484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570745373) (lf 1802332) (lf 68723570745373) (lf 68723570745373)) (lf 15906676963) (lf 3195163)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (lf 680003) (lf 1639378441399517228) (lf 3277149))) (node (node (node (lf 1155205) (lf 17046790270) (lf 1155205) (lf 1155205)) (node (lf 11342766243) (lf 8117261023746805940236) (lf 11342766243) (lf 11342766243)) (lf 121510330785989) (lf 17114833147)) (node (node (lf 46732801155093) (lf 900827139535339566) (lf 46732801155093) (lf 46732801155093)) (node (lf 104465954029718) (lf 1261594) (lf 104465954029718) (lf 104465954029718)) (lf 69825498701855) (lf 70926620958785)) (node (node (lf 1286173) (lf 1144037463741677664) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 108864268189756) (lf 139101174472877) (lf 139101174472877)) (lf 131407143526599) (lf 3309867)) (node (node (lf 87421577519247) (lf 136354877866086) (lf 87421577519247) (lf 87421577519247)) (lf 1026930679425286276) (lf 16040943847) (lf 3539303))) (node (node (node (lf 13355901063) (lf 1144021517937393688) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 8117450174931155845132) (lf 128104447402121) (lf 128104447402121)) (lf 1540282755446259734) (lf 70926889492541)) (node (node (lf 7822230220957885309074) (lf 1144021519816441908) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711688377) (lf 140747824168986) (lf 16711688377) (lf 16711688377)) (lf 1144036915530088606) (lf 9482770506747171569856)) (node (node (lf 51131384602653) (lf 125354526933016) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228243487) (lf 8707854102468317904964) (lf 4228243487) (lf 4228243487)) (lf 13282128667113555558440) (lf 3522875)) (node (node (lf 53328528793625) (lf 8486529180390187106332) (lf 53328528793625) (lf 53328528793625)) (lf 57729259987013) (lf 140753462198504) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087522846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1008911880453079192) (lf 7305577260705321746440) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1925339) (lf 7852433461)) (node (node (lf 147337511141389) (lf 1008913529518686238) (lf 147337511141389) (lf 147337511141389)) (node (lf 129754989961356) (lf 7231817312605183361044) (lf 129754989961356) (lf 129754989961356)) (lf 14698569883) (lf 9445872513900345000124)) (node (node (lf 18143619751945) (lf 1144021520621748288) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504365) (lf 129754989428796) (lf 33539064504365) (lf 33539064504365)) (lf 7181475939) (lf 3260687)) (node (node (lf 103914654638221) (lf 138549740404776) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744801) (lf 130857722298476) (lf 141300197744801) (lf 141300197744801)) (lf 909419) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 14362435670) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412781) (lf 81373255860236) (lf 15369412781) (lf 15369412781)) (lf 14295916691) (lf 1693419988130267192)) (node (node (lf 1204243) (lf 878297596391964716) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 108861583835156) (lf 12416622741) (lf 12416622741)) (lf 139103322218709) (lf 1153061708313116862)) (node (node (lf 50031738724379) (lf 1008923977362178134) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187765) (lf 1949806) (lf 106115557187765) (lf 106115557187765)) (lf 15638241477) (lf 3326235)) (node (node (lf 52229017165839) (lf 109964048269376) (lf 52229017165839) (lf 52229017165839)) (lf 1728707) (lf 16980484331) (lf 3318163))) (node (node (node (lf 1613957) (lf 878297595049787416) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 87970325725196) (lf 11745419427) (lf 11745419427)) (lf 121510330671253) (lf 17114816747)) (node (node (lf 86321931657363) (lf 1026927929101942830) (lf 86321931657363) (lf 86321931657363)) (node (lf 4362543145) (lf 129752707727386) (lf 4362543145) (lf 4362543145)) (lf 123710025195735) (lf 17249067257)) (node (node (lf 51129505521691) (lf 1144039662764933220) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100905971869) (lf 130854501072956) (lf 139100905971869) (lf 139100905971869)) (lf 1071984270166769830) (lf 3473717)) (node (node (lf 122608365592731) (lf 7822203197156533583896) (lf 122608365592731) (lf 122608365592731)) (lf 56629748359175) (lf 16040911023) (lf 3244397))) (node (node (node (lf 9740205143286557491204) (lf 878300893853155356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128105521160329) (lf 122055186694156) (lf 128105521160329) (lf 128105521160329)) (lf 118211594469526) (lf 141304224768237)) (node (node (lf 1237015) (lf 963877535123947578) (lf 1237015) (lf 1237015)) (node (lf 9150449853405299277976) (lf 120957017227296) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 70925010329633) (lf 3514795)) (node (node (lf 51131384569869) (lf 92369446043676) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575599) (lf 122059079008326) (lf 12953575599) (lf 12953575599)) (lf 15638257833) (lf 3408193)) (node (node (lf 53330676293661) (lf 8486285987109820284958) (lf 53330676293661) (lf 53330676293661)) (lf 13490512069) (lf 2007267) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 11678081070) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 84671522357256) (lf 1368227) (lf 1368227)) (lf 6375989319) (lf 16712114357)) (node (node (lf 94567463469188) (lf 1134993976845107230) (lf 94567463469188) (lf 94567463469188)) (node (lf 131404458745999) (lf 8559982885914686996500) (lf 131404458745999) (lf 131404458745999)) (lf 68725718605909) (lf 2089087)) (node (node (lf 84122774184073) (lf 1026930679290298440) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860061) (lf 127556503011396) (lf 68723570860061) (lf 68723570860061)) (lf 15504007331) (lf 3178773)) (node (node (lf 121506572181645) (lf 117659287601196) (lf 121506572181645) (lf 121506572181645)) (lf 869299194305118368) (lf 16040943843) (lf 3342667))) (node (node (node (lf 1409392645) (lf 15301959780) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284316078212) (lf 81373255860236) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 8043744303020015894674) (lf 136905574121656)) (node (node (lf 10403094675) (lf 963877534184423468) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675520925844) (lf 129752305074196) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1135030266232520916) (lf 70927023841377)) (node (node (lf 10404369013426366930962) (lf 1135024766928781398) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021045) (lf 127558247841886) (lf 139100906021045) (lf 139100906021045)) (lf 16443547845) (lf 3211553)) (node (node (lf 88521357615255) (lf 138551351017536) (lf 88521357615255) (lf 88521357615255)) (lf 11953940565910847266882) (lf 15906676909) (lf 3539297))) (node (node (node (lf 4764852231) (lf 900827138058944536) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 120955675049996) (lf 15503515783) (lf 15503515783)) (lf 990909030104334484) (lf 16846119099)) (node (node (lf 117110136283283) (lf 878307492533633076) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120639529) (lf 107762474844186) (lf 8120639529) (lf 8120639529)) (lf 140202833862815) (lf 141304224751841)) (node (node (lf 33537051025421) (lf 1135043458626453624) (lf 33537051025421) (lf 33537051025421)) (node (lf 9298010295745849426076) (lf 8560181070686570725444) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 57731273498697) (lf 3408183)) (node (node (lf 8191075032088930599054) (lf 7822203199355556839452) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 98531217821735768159698950) (lf 1144045712696983726) (lf 3244399))) (node (node (node (lf 756688309476966532) (lf 954870333855924252) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1342130966160048162) (lf 84671925010446) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 6376104027) (lf 139105067180221)) (node (node (lf 10268893331) (lf 1144021520219095098) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 8117414157129253093408) (lf 105016045559963) (lf 105016045559963)) (lf 15101321437) (lf 3211529)) (node (node (lf 88521223397517) (lf 116558702215196) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 140750776959046) (lf 12819325087) (lf 12819325087)) (lf 15638241449) (lf 3178821)) (node (node (lf 10625756967207516225564) (lf 7084387488397454164012) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 128106595147913) (lf 1859795) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 548869) (lf 548869)) (node (lf 123708011454623) (lf 9297996781644673400884) (lf 123708011454623) (lf 123708011454623)) (lf 745551) (lf 8121131093)) (node (node (lf 900812294652502148) (lf 1144021518205829148) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7315365933) (lf 122055320911886) (lf 7315365933) (lf 7315365933)) (lf 14967087323) (lf 141304224522429)) (node (node (lf 14429642899) (lf 1008913531800387648) (lf 14429642899) (lf 14429642899)) (node (lf 137451571470490) (lf 122056528871456) (lf 137451571470490) (lf 137451571470490)) (lf 141302345490593) (lf 3244301)) (node (node (lf 121506572230805) (lf 138548935098396) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 127558247841886) (lf 1581121) (lf 1581121)) (lf 15638012073) (lf 3342661))) (node (node (node (lf 1597575) (lf 13087752250) (lf 1597575) (lf 1597575)) (node (lf 12148121763) (lf 120955406614536) (lf 12148121763) (lf 12148121763)) (lf 7449731087) (lf 16443547829)) (node (node (lf 1216014783430770703) (lf 900827139132686376) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176664227982) (lf 120956211920916) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 12839492374438441861204) (lf 14093889002893577273406)) (node (node (lf 101715631349897) (lf 963886881576763476) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 127556637229126) (lf 68723839311901) (lf 68723839311901)) (lf 13134604257418583777378) (lf 3490073)) (node (node (lf 8117414157133615939724) (lf 139649520484396) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1153027620096901280) (lf 68726792429613) (lf 3490135))) (node (node (node (lf 1122437) (lf 16644595832) (lf 1122437) (lf 1122437)) (node (lf 3154452519) (lf 6936669403027247153164) (lf 3154452519) (lf 3154452519)) (lf 51132995510293) (lf 8389615675)) (node (node (lf 1220629) (lf 1144021519279570988) (lf 1220629) (lf 1220629)) (node (lf 1564839) (lf 87971265249306) (lf 1564839) (lf 1564839)) (lf 1826911) (lf 70926889590881)) (node (node (lf 8043492070650799079562) (lf 1117015865977405536) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138589) (lf 8560172059089269456956) (lf 106115557138589) (lf 106115557138589)) (lf 13208337187768711561254) (lf 3522857)) (node (node (lf 105014166282383) (lf 136354475212896) (lf 105014166282383) (lf 105014166282383)) (lf 117111478853765) (lf 69826438291503) (lf 3408231))) (node (node (node (lf 10134610055) (lf 1035935126880305176) (lf 10134610055) (lf 10134610055)) (node (lf 10920940896786378440712) (lf 7231970430594467725324) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1761367) (lf 68727732019293)) (node (node (lf 117110136348821) (lf 1026927929504596020) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622837) (lf 127553684439066) (lf 16711622837) (lf 16711622837)) (lf 1008928926708973726) (lf 17249018081)) (node (node (lf 51129505521685) (lf 94568200896536) (lf 51129505521685) (lf 51129505521685)) (node (lf 8523358271) (lf 130855037943876) (lf 8523358271) (lf 8523358271)) (lf 66527500738633) (lf 3391803)) (node (node (lf 18144022470681) (lf 9371909845535072895004) (lf 18144022470681) (lf 18144022470681)) (lf 8486466154191170060422) (lf 1941737) (lf 3473779)))) (node (node (node (node (lf 286739) (lf 10470121500) (lf 286739) (lf 286739)) (node (lf 864779649745649816) (lf 9371981927318366765128) (lf 864779649745649816) (lf 864779649745649816)) (lf 1486246157188972610) (lf 8389566517)) (node (node (lf 1155085) (lf 878307491057238046) (lf 1155085) (lf 1155085)) (node (lf 15906349229) (lf 5903651739295679725588) (lf 15906349229) (lf 15906349229)) (lf 14967070931) (lf 139104127525053)) (node (node (lf 7895918115861830975622) (lf 1116999922857476160) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026797) (lf 140748226822176) (lf 35738222026797) (lf 35738222026797)) (lf 17248821409) (lf 3162383)) (node (node (lf 88521223348365) (lf 94569274638376) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 129757942218856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 893035) (lf 3293511))) (node (node (node (lf 1335443) (lf 13423370312) (lf 1335443) (lf 1335443)) (node (lf 15369412777) (lf 140746616209416) (lf 15369412777) (lf 15369412777)) (lf 5704933395) (lf 1693423836756607080)) (node (node (lf 95667109314694) (lf 1116999921246863400) (lf 95667109314694) (lf 95667109314694)) (node (lf 1387172460663054356) (lf 107762072190996) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 12839492374438441811996) (lf 1153061709118554334)) (node (node (lf 828750302635278472) (lf 1117009268907638868) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 95509714830349899919622172) (lf 1818718) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15369789637) (lf 3244315)) (node (node (lf 18144022454287) (lf 138550545711156) (lf 18144022454287) (lf 18144022454287)) (lf 811075) (lf 13429788191944845590572) (lf 3293533))) (node (node (node (lf 13221601413) (lf 17047249022) (lf 13221601413) (lf 13221601413)) (node (lf 11745435815) (lf 87970325725196) (lf 11745435815) (lf 11745435815)) (lf 121510330785941) (lf 16980599019)) (node (node (lf 46732801187861) (lf 954870335063883822) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543157) (lf 120956614574106) (lf 4362543157) (lf 4362543157)) (lf 69825364418591) (lf 17249067261)) (node (node (lf 18143888236565) (lf 1035953271707844708) (lf 18143888236565) (lf 18143888236565)) (node (lf 139101174472861) (lf 120958896275516) (lf 139101174472861) (lf 139101174472861)) (lf 1071984270166999238) (lf 3326251)) (node (node (lf 122606218076311) (lf 138555109113976) (lf 122606218076311) (lf 122606218076311)) (lf 1026937276495052932) (lf 17114718443) (lf 3309929))) (node (node (node (lf 13356032135) (lf 711654512359882780) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 8707745985290935238668) (lf 12416524425) (lf 12416524425)) (lf 122609976631495) (lf 70926889361469)) (node (node (lf 7822230218758660702340) (lf 878307492936286266) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416524441) (lf 107762877497376) (lf 12416524441) (lf 12416524441)) (lf 1843297) (lf 3162371)) (node (node (lf 33537050976269) (lf 126454038577176) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 8781641078763290329156) (lf 8523341871) (lf 8523341871)) (lf 15638257893) (lf 3309885)) (node (node (lf 53330676293663) (lf 9150611967044938924060) (lf 53330676293663) (lf 53330676293663)) (lf 40136939708425) (lf 811091) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 13087604776) (lf 1106053) (lf 1106053)) (node (lf 1008911880453062808) (lf 81372987424776) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1794187) (lf 16980582645)) (node (node (lf 1206988891270258692) (lf 1026927928028200990) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1433647) (lf 7305604288900155785236) (lf 1433647) (lf 1433647)) (lf 16846119067) (lf 9445872513899808129212)) (node (node (lf 10330428900450345598996) (lf 954873085252239432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064504349) (lf 108864805060676) (lf 33539064504349) (lf 33539064504349)) (lf 15504023779) (lf 3293455)) (node (node (lf 121506840682637) (lf 139649252048936) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171361) (lf 140753327095916) (lf 106115557171361) (lf 106115557171361)) (lf 16040960235) (lf 3244363))) (node (node (node (lf 872488965) (lf 14362894422) (lf 872488965) (lf 872488965)) (node (lf 15369412741) (lf 6936642381429482881036) (lf 15369412741) (lf 15369412741)) (lf 14698602707) (lf 140754200461544)) (node (node (lf 1812111379) (lf 878300894926897196) (lf 1812111379) (lf 1812111379)) (node (lf 12685058197) (lf 8117459186528457113620) (lf 12685058197) (lf 12685058197)) (lf 123709890928797) (lf 1148555359906676926)) (node (node (lf 10404224882845128286226) (lf 1026938375871692886) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187757) (lf 2097280) (lf 106115557187757) (lf 106115557187757)) (lf 134706081079493) (lf 3490077)) (node (node (lf 52228882915343) (lf 116561118134336) (lf 52228882915343) (lf 52228882915343)) (lf 1859779) (lf 15906726061) (lf 3342687))) (node (node (node (lf 1105927) (lf 878300893584719896) (lf 1105927) (lf 1105927)) (node (lf 15503515811) (lf 8117288045344570212364) (lf 15503515811) (lf 15503515811)) (lf 134705007206549) (lf 17114816731)) (node (node (lf 99516071190675) (lf 1116999921649516590) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543129) (lf 130852219371546) (lf 4362543129) (lf 4362543129)) (lf 123710025195679) (lf 141304358969537)) (node (node (lf 15944730714125) (lf 1117019164512288870) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905906333) (lf 140750105870396) (lf 139100905906333) (lf 139100905906333)) (lf 1071983720075411622) (lf 3506485)) (node (node (lf 122606218043535) (lf 8412471988117571960860) (lf 122606218043535) (lf 122606218043535)) (lf 98530627489893313900199942) (lf 17114718383) (lf 3309933))) (node (node (node (lf 9740205152082650513412) (lf 878304192388087836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962468488) (lf 127552744914956) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 122060220711062) (lf 141304224768221)) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 122056528871456) (lf 1531963) (lf 1531963)) (lf 70925010313249) (lf 3547567)) (node (node (lf 85837127663781805736280084) (lf 98966515908636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953575583) (lf 127556637229126) (lf 12953575583) (lf 12953575583)) (lf 136904835915945) (lf 3440961)) (node (node (lf 53330676293657) (lf 6862999537914772619308) (lf 53330676293657) (lf 53330676293657)) (lf 110514274869385) (lf 2007251) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 13087653934) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 1114120) (lf 1859747) (lf 1859747)) (lf 7449731143) (lf 16980549861)) (node (node (lf 94568470126730) (lf 1135014319085289502) (lf 94568470126730) (lf 94568470126730)) (node (lf 104465350049934) (lf 7231844334202947633172) (lf 104465350049934) (lf 104465350049934)) (lf 68725987057749) (lf 70927023726687)) (node (node (lf 88520954929289) (lf 1035937878545055816) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977645) (lf 129755526299716) (lf 35738221977645) (lf 35738221977645)) (lf 8634112179769926238370) (lf 3227925)) (node (node (lf 121508719730837) (lf 123156845821996) (lf 121508719730837) (lf 121508719730837)) (lf 1153027620231151800) (lf 16846282987) (lf 3391829))) (node (node (node (lf 4630618117) (lf 15302418532) (lf 4630618117) (lf 4630618117)) (node (lf 1026919682362589316) (lf 8117234002149041668108) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 1744981) (lf 140754200363192)) (node (node (lf 14161191059) (lf 1008913530458210348) (lf 14161191059) (lf 14161191059)) (node (lf 1396149973103722518) (lf 130851816718356) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 1008927827197329564) (lf 70927023841345)) (node (node (lf 87421711769747) (lf 1144031966183538774) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916399599773) (lf 130857453863016) (lf 103916399599773) (lf 103916399599773)) (lf 9003074085041039229124) (lf 3277089)) (node (node (lf 88521357615247) (lf 139650862661696) (lf 88521357615247) (lf 88521357615247)) (lf 11953868501719538221060) (lf 16980484269) (lf 3391845))) (node (node (node (lf 9597689991) (lf 954870333587488792) (lf 9597689991) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 122055186694156) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1098999269653364884) (lf 9372081034554964132026)) (node (node (lf 86321931657349) (lf 900827139937992756) (lf 86321931657349) (lf 86321931657349)) (node (lf 8120639513) (lf 8117450182627737239578) (lf 8120639513) (lf 8120639513)) (lf 122610245099679) (lf 141304224751809)) (node (node (lf 51129237069837) (lf 1144050654123114616) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564735) (lf 120959433146436) (lf 1564735) (lf 1564735)) (lf 57731273498665) (lf 3424567)) (node (node (lf 8191210140627843104918) (lf 8265006121918684200988) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127008023044231) (lf 1958125) (lf 3285391))) (node (node (node (lf 900803497552822404) (lf 1008913529384468508) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342130966965370924) (lf 84671925010446) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 8255152219) (lf 139105067049149)) (node (node (lf 10671562903) (lf 900827140743299136) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393243) (lf 107762877497376) (lf 138001394393243) (lf 138001394393243)) (lf 141302345490653) (lf 3227913)) (node (node (lf 103914654638235) (lf 123155772080156) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325179) (lf 122060555403356) (lf 17114325179) (lf 17114325179)) (lf 136904835899593) (lf 3195205)) (node (node (lf 88521357631641) (lf 9297996777246626889772) (lf 88521357631641) (lf 88521357631641)) (lf 15638012101) (lf 137455329886418) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p20396 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7bc0fa83890d9a2cbc5968b1300322264095819f03c221ba44cc2f310062262482cc571209244e1798bc4911b244c567888c9227023404580ff0ece076c1c28912950f2b3c4094a4589d20a7a420c08d01160ddc08581da903b1614638438d98ae20a20f6c3790db20e92015c38d10722104015881d03da202a40ec29f005621041c681e5148a315214fc1e5011a022c0ee8a8683db022c0f2808d03da204c4018377073a076c1a5833905962064412829f04f22072522c2eb0032038c095402b871a1984010c417101e13045224019805a00ac00c802102062fba62ac38d1072198420b84bd1062127c5964841871a079441c88290d96315c62a81f703ea200c405880f01fe2104095438d871a2b3e046808b150a06bc566438d871a204a522c08d011231d4522882d82d62b3a402c13305f50e361c688050dd620a2402c1e5071a1d9c4144803811a022c3b9c2c50582076a3b3c08d011631921c6c1e5071a2cdc35f8767188221323b3c82d10250e3635c882d18e6079404680890116204c62081dd098e2134321876706ce1a9c405880103e20b5c401880f0ee6069c185838c8ecf2134321808d03ca022c0ee84c7011203fc0ed82c106be0df4095882510821a9c189880f100a1ffc3b382fb18eb05440aa8a5c9083023404580ff03b60d7c0ee84c7109a319c32186a70ee620d64018800905b31cc1c381e5011a02240d68365105a1ae46298c39034e068c18580c701c2038c4108831059e18541568c1b071920b659b86bf0d9229f40d6802d0042314c42688450852136441683e317d620d4591857307a62102639c02b003231cc63a84ff166e314c364884518ef0bcc5f5863b0b0a15e430e823e98eb31cc543c81314fb02340458a7d15a206bc5434a7d811a022c0d981b514f931ce0f2808d011631040ee84ff166e1afc4264c7185e218e2637c485036e04e2636c2c9074931ae10583a298d302dc09c4c67811a022c07f80e103b620841be8377104a2e74414477f8ffa1dfa632c377074a0b140ed4c6382722eb43814c5d98ba0242630c5891289317e218847498bb0efc62dc70d0ee21e1a62cc78d0fda1c4a62bc1e5011a00b401580190042022c62a81dd09c60e140ed8bef107207dc4054c55902607bc41c4c53902607ac405476590061d9261cc80f1872204a628c15f152915d62ba8c4c97e715d42e98bf2989f20a442286c310993136129855298970dd46254c1f983e0ab2625c24f053d16062c086389893187c2dd8690988f0bc430b85850c7130a630f8c28986f0ba44a5c379073d24364a5890c8f47310c3d14bbd84c60afc5de8740929730dc4a5475982e6293237bc6f70eb130e60f488288f3f1ffc3cf411998720462622c34905c2188c15e4c4390061fba619c2dd18651d163f187449883023404584dd03b930fe32c8308987b16fc34b494b92261b344a547778eee1fce3fa87f29877187c34a4c398dea1fe261bc6c10d86241261ac64d0d2530ce1338c318c6a30be3a287e30fed30b617082bc985716fc14a4c298b761a4a613c2dd0c1218d41558c258ea61fc20f0c38503b507760ee82c903c12ab60ad8a4295272a4c0af8aac9847188c34a47798dee1de23e5c7e30f95308630e82e70c71307e08b87258ea61c9260ec5170aa5306e3ba87538ffe1d4a3adc6590d651be637c875b057d1f1640187c48e47045c15f8bbd0e45306612d85d50aa92a3e0b58a8e8e4f057c0a88aa28deb1bd43934b1f8cb217fa58dcb1f0cd62c6a5d1c6591745305e1a2823e982b0a24609c58f0b59304640187a2854b193435842a385460b1c1524c0f820604b212fc21d04bd1c863ef8720981b10c4230469b891a051a34bc69b0be61a5a605c653060d30260818c07886211ca28ec6210d310e9e12b851d0aa104c62f985fb08bd04a609882c502510e8e1d382c1074530161788c038c3618f2600c197009e026a5ffc6250a7d1f5617782768f9f01345ef418f831e1bce044804b013515b63c2856d0de61f3a04ec0890522013404e47818faa1fb43c04bfd858e0e7a5fdc04b033a026a5fcc2ed0c7d2fde02783cc87cb0ecc1f2495f8112013c04e494585e218fa486c95f128a1b14486446585d20bbc10a445d88ba17dc2324bf58be617ec22d4bf384a615525f8c2f10c792fbe07f80fd09ce105c01a4bed81ca11825f5c2f30c7d2fa6179863c97cf022c0574be584b62f8e28b855097c3186431b4bc787e22f1a5efc08901391d263fd874897bb0ea4291803b07812f6e29185aa97b305d4339809509562f5e3848bd58fbe1eb25e9c1af17a3017421080a28e9b1bcc3a64bcf8b2e106a5e6c3c10de31bc43c0474b8ffa1d2a5d4cba90e952f2e249841a979319cc2d74bc780b601da5e2c6170c752f0e23585f10f4a2f063ff87e48de31bc438380928f131fec3c44bbf857e1d445dec8030eb52eee38586f30fae16aa5dcc7490ff61c0a5dbc38105412ed602e80a4976709cc0404bb1807e024a06fc3850c9a037a5d7c7030e1f1fec387411f823e0b325d6c7fb0e552eae3968ba98ffa1c425d3c7d70f6a1c2a3dcc7bb0f712e96216846a81bf137436886b281ab035406f803497470dfc184423186fe19641824225844a08c401a45db8bb6155e12d85569743094c2a84b9f820611ca5cec2cf061a0e322a2c5130a8908ae111822b0069) (ReplayFast.packedGroup 6 0x5ec3f64cbf8a5e14f42ff4cbd888e0f0a658c051196132ee23e871a98ff120463f4c998a860f62631c3d90b961f843c74bed817a051a5e6c03701211ffe0298455079d1ff602c80a28ff7016405247f580d602ca3f6c0bd01d51fae32c837f06051fa60db8c6f0fcf002405147e58a960f923f1c06b01591f06052800b04f915b61d4856c8f7f00f463147bb87522f323bdc16d19311c9e0ab87268ee318a45f643bf87520efa1e1c3a907850ef61d483bc87830ea41e043dd87560f721edc3ab07b50f661d583d887af0eac1eb476d8ef61db23a3c77b0e8d1ca63bd87288ddf1fd4377474f8ee21d3a39ac7710e691c663b887188ec31ff43b040b98f7602e23d3c7bb0f4d1e863dd87a08e6f1eec39b47b58fc61f023d9c7ff0fc91e6e3ff87be8edf1ed43b7478d8fda1e3238dc7fb0e3500563fd80148f331fec3d945f18fd617c23cbc7e90be11e563f385f0881f1e6420747938f2e103a3b0c795081d1d7e3cd840e8e371e4c20742bf8ec20afa377c75f057d02e638d80b8802b1bbc00a4cb987520fcc291803b187132de0be809a976b10845da4cb580920f32010c6e900411d6e21c875a8b030bc42c04c378db230da34dc08d0d3505160468144829302340a4414b811a052a5eec3f317b90fa61d983e887c30ecc1f040b3811602ca0a3c08d028d10f61da843c813f022404f4099811202621f3c3b307cd0f8e1d983e28a3f0edc28f43c987620f221e7c3b1079d0f361d883cc815b022c056409b8112026a655c3b11955202e1d8880a988f1b6c6234bfb81122fea5fbc3b117ed32ce21f84be98c7055c05b8c63012d32c61668123056a03a2657c77f0df932ae02a84530a7a0f3a5dec48b19551f863da87e08fa7163c14487d2908b01741d586fd0e221e2c03a8077014602941eb80f906da091c422484d81122132422c84500ea0b6c5de4c3987821e042d54c018112065c61c47018ee21c025e0c0891801021e3828090810b021400b80868ebb19cc255424380b6211211dc2bf0be22f043ae401d8486007411d40af811601a414d80ae995b10cc24c41cd839a0b32655c4890bfd09d613a82cc99171d343994763857e1dec3b1472d8ffa1cb257ec29504850f2e1d883ca958b022c24981d3191529465628a51148e05545344ac5958a05440b58ada958b2bf40af8ac499531bf4382c7fd0e09329e1da841a96970ec402a83cc968b2d143358b4a90df023443747df920e2454360890e8f5b1eb43ef8782994b121c25f4c8b9916051a651c6570d65328633985ac8163022c0584c9f86fa0c125cec0891739290e521816902a605b45264a43993e05d40b08a42993f295c0ae8ac8993b19bc5c14c9b937e26e436089ba9933101c3378c4f89ee12aa058c0ad0162009c6274c978bfe31d41db841a8e571cac06887fb0e39325600d802f0479323600b8c8c992704f40078280992310c42ff47e58fca17c2647c0250479323601282389917008c05647398f761ce25e6c03f0a462f32644c0ff100532161d88c850979321e229844d18e918ae31585fe990b114c2268c7899071394640c10b08e91c7e3f6871e98ff02dc09e4c7d8e561fec3be4c7b849e0a821c6c487071931e620d8c758b3e16742ff4c73811602c2634c017004a0a5411e4c67847e0ad41664c658a1610aa62ec089032e2e7262bc0310835315608880ea98a71ab427445f98bea17e434c4c4f8ba2106a621c653060531061db85fe9873010c04d4c1b89e212aa5f7c40718d12eee090807e973b013404d4acf876210044054a8780be2f9a53ec2830f9d29161f5842a8e1b1dc4386473f8fbe1cfa3e4c7c90fea201a486c48f08e9241617c89b2913b18843494899811a02f434d488d8116017c056486f817a124c0a3484d832e026a424c037012515b62b683c0908b00dc03b47318fbe1cc233cc6790d0a17fa420c06507ee0f92418c813012520a6339828b02ea16b45d38094904b16b4410c79d0f5d0e6e1ca839b0599204e5d385ac901f00fc62e480b80a611541e54809807a058c0484803810201fc177812a900307140e382cc8faf09242a247d3807a2eec04b479d8f6a1f5a3bcc2ef025d1d9e20a84e68b9f173c20d475b820e11ca37fc37f0eb50cee19d82bd0602014411380bd0069038607086e585ca0af2368c15f15e90e3628084c086bf1e74207429f8e0e01dc015c7ed0dfd008617685830c7d00660158849004200640f2834f053e0e8a010cacf00320794010838d053f1b4400c81e50da60d7c14f402180421b460158849159e00640f286e5071b1d9c409435f882e13a442084e4803300ac00c884883eb310c40041db8ffa1f4a00cc01903ca0e3440186d110420794046808b082e0774272810b03b60df41af84c7100620e4414884d104a07d40fb8649101e202c353812b10121de463348218d722f1448646d1805621241c681e51006006436886e1166d1b4635c8bc5189d0e3600c838d10522cdc015884d0d86314c422891310910e3600c8417148a20a462986b9005607940468089053e204c61c884909fe0d940d181a706861b7406380e301c20c2c41288451062208416c8607173a078660d82ac803307840f2838d188200ac00c86d10a0629f444e41e1871a07946208c53105100660f2801918822a1a00cc69d03ca24144468b3709ee13d40f2808d0116)) (q (ReplayFast.packedGroup 6 0x1eb60a68cb2894f0efc3d684a69c231e143ce85a89c1f042c2394e0d87ea0f2a401c07f07c6040c4014bd797ae025a705c62108bd38260e487e29c0f0a0c5ef4e0582d62f5c04a411785a2045a5d2c0fb1749380e16986329b47062c6d14e01890e13926ffc04f079d37f602d83ef00e930c661882629bf710b42254df98766106a11dc513047537de0a88bee9beb01ac1f14df3820611d26f8c2c9058204ba62bcc57029134e600b8d389bdf30941574ded80a203bc6f5c02f047d25de4b28977019a25f26f4c1b70ff92d663038632940312d4310869093ff13741c286b48ddf0b7c07b86ee93fb32fc4fdc055079d27e6144828516b127de4fb8a0113f60c344ff49f793ee27f418c89f893ef0c4c19189f69bcf066434384c48fd32eb438784250fd1349e01f8d269bcb041c01a40a980ba10840544d6f8c1235ba03bc05900ed378e03683e49bc301440744cdd80b233743814ddf835a139a3f3c7e7027137760b88dc317af2f5c2544ddb80ca0f8a6ecc05d07b1356e0a78d5a9baf042407f807e9bab006c04d48139026025a6e9c05d07ad31fe24981c309cd034e63f80d3063212b2670c48119c1374621f8cd09b9f1eb42564dcd87f610aa6e5c7350f6137263d684a89b8f06fc0564cd999b2051a159c2b301d137162c782809b8700f40b880909b83016c1eb4bef807e024238ec115029e02dc068871d0e1e2eb45f74bf1847208f42bc8c208b1316245f84dbf8c0a18ba619c5d50f7b096c2a8472980e615ac61946a5823613e439487bc8ca300d412a82cc8c9f193c328841a86df0dbc3524dbd802e0094120429d853a071c6394dbb87fa01943f24db9832e12fa6dbc6090c690c161b983049b6b01ac5f3438f86ce0e3a6d9c5f30bee136423982c90d6536c62e986b49b5f173c35840e186aa038208bc0cd022d1dde36482d90c661ddc1c74dad8c9a1aca60dc47d183536ae243841a9b170eac6c54da9870a1ada3b3cbaf1769086e3b384e5070a1ac210cc21b04321d0a6d3c7450ea9359e6b38bec8e87098c3a185269b4b06046d1c48d097d1d0e3cd87429ac7163c23e8d629b43012c0ce80989a4b00e46924cc588b233126cfc18317d9367601b8d9b82d602426ccccdd0df504d63a587050b1e0a243b08095012604d400282809b2f05ec0e18bec9a27124c6894d95839202b26c9c5fd0b41364614b8c729b1f166c2cc8453089a17fa6c6c1af0145362e64c858d0f25362602d8d05806e34126c3c0371b0b16ac5d380929b0712043b04cf1816e33c26c0c51707c913fe27f84c09aff10940da80a698730ea42918c389afb1c3c5e8486f83a621ba6bdccf3027935e6181865b083535de329830483af075c05645378922123c29b4d758b1e1c6a3c9c78d0f25315601d83bf00ea10fc62a49dd8546277213ec58f04f935ce0a48c43028d35c633584f7095d35be1698630976b0a645da4d6d85960a820e8c1d10d3535a63c187870e421c046b480d0995f010402d83ef195d35ae26084bf0c42193c2ff4d69801201d269ec0b71a7932be6928caf1a01359e1be81489a0301046804d658262168238ac1b509e61c526b1c40f17aa33ba29bc52b0a6e17fa6b0c05b00720fc464c8ce71a49357e6778d370e321ec26aec7e10e2d2fbe02c8bee9ab700e402c8d250dfa1bec396870f17dd3226644807e9ab306bc3fe472f8f1a1cba6abc3f71015355608584769aa716342d5427584da09d26a8c7051011353e2428d4d88461c6a6a5cd1b012d0a6e14d829d059935262278d149a8f10e423a4cef89e633ba6a2c1871a8702f40a441d183a2350620d81490cb60c0a69fc487097910f605f846f08791db63b685f09a7b06cc24281389a0b058c6828d249933107c64c41cd83a207323d0c7a10f2d1e9668a841a88d710b4235844b0f3e1e9269dc481035e336c09c4d39804a08fa3a0c6f90e82099a5e5cc7517951c5669b81f983f21cfc38a4d37884a34da5f7c1af17de028a69bc1b5014534d61f68d289a67017421081af02a234c60518baf012134be2cb8bcb811a2f2a621c37d188534b614487ba9a57016403a4d29807e148c693cd1b0121349608a807498b30f6462c80a29a47010c04d4d218522027a68fcc5b1979342630e8d089a3b03a431480ea993f194c64f4d1b98b60f0268cc7111a2f1c140494d158b3616642ff4d138386051a688c0b702ae31ba687cbbd0bfe166c20d4d0d8762106a685c5fd08e53426173863a81e714ec5a540ed81e6006c0764d07892a17fa653c6890cf62ef465385fe9a0b32a40484d0382e2111c40747c18e161c0c3a6870f0f81340622383be99ff1c44382809499fb1c0c04b4cfb80aa14ec1e74cf986fe196435b47958a4e1ed43ca4cf7884e0a643fd4cf5815a019c1664cf38e62103a678c48506be1cd409c4cef88fa12a208fc127023d33b61eb83bf19d71e243be4ce981ce0af2043c0870f151a56310869499cf1e2437d478180821e02672c4350189338e032807e99c302dc0ad813899bf0414084803499bb1c3c0514cdb8e621c540514cd9838205241818c430bf617cc23084c28b5f19842d74cd78a960f8266ac6570bfd334e33585ac99a30fbc1df47818b561e0465e4ccf809e026a666c17b17d9332e23e835e9993087401a4cc7890204ea662c4510bfd330e0b8803d012d330602983ce8fdb) (q (ReplayFast.packedGroup 6 0x90e1f782429d4f10747534ee5876e087c01a42f585620bd22c9c199098916462c885929b9701ac1f28ce19b6a096c5db4821817e116a254c4a91b9633822d8c8210b61385e056802301d20b8410744a98902111c0ad84a889db11d4276428d851a385a13ac275023e0212771c67302c212aa369c6d305493b863ad83e89dbf0dd41cf4d8b890a362a6a6c58d1a993b762c6841f0e353b6e2c6841f0ec12f0e2228441178535a601d81151a02111c0b38d689db30de435a44d38cb60c1a0d9c1b3090a134a582c44716093b3e10f851e9bf7013476744ff890e13fa3d0c42d0f4237ea76bc23f005e03c26a1c1831a851f2e3e587f69dab1ecc3e387d69d8f0494763435186a208fa6b6c2c91ad93b4e1bb834b073930961918c2484fb1d2c13e4c2f985e18c2767c28d1d9d3b463fb85278f6a149a767c19b01313b3616381de9d9709bc13582cc9d9303fc1664ec7856a3782762c7891931047608e80bb021d103e2408161081d3b0e1bd82a09d73011c1378eb89d830e0c1ba86ec9c77074c71d814a9d7f1d6c01a4ebd8f521d7275dc48d09853ae615a82388e57045469e814f016e1caa75bc48519e634f2412c75d0ce62092759c1671d653ad605e81851bc13ace2238cee99eb124c67a4eb19ad6106a5dbc7e3176e36d2757c377073935160c18e62959312346a241fd89ee0e240fe4a8f80be01ac20247278e4e2a3c0b1817115912a3e3938a8f1535075e03381d69d5b12040af84aa9c27384c2e04dc9888e37246804eab812e316c1df4c7d9a0231f46704ea982d633ba6e0c41f1b813a9e242871a9d4b1c1c01587030f121074121855f07b13a8e02d8e889d4312140d9813a9d3f041407f8de09d3b074c0564e9b830206fc71d869a9d330c241bd8be69a0f02f40c28051056e03c224bc4971a0d3a5e0e48c729d2b007c0198238941f1a7c5074cf5817a052a400c80119e93a4e08582cc87430b841d04e918d1e06641c64e8f87da0f02746c2b7003933360bd8ccc9a77055469d4c2585a63092616c35518591ede28387b68813004c204471d80721c72681c3a91a0532f60208cbc9cab0b4c72a4cb1808e32c26ecc4211bb119261b586489bcf14346f34db785a636da3ebc55f0fad20b61a3882c8dbb1b744894c5f809e0f2a070c62301c1040e0818c5e8b0318642c04e8b93a226fc36489d29767011c5d94e8987da3262743c0ff03c53a16246818109813a0e3848bee814f0a6405345c58b8a134a740c6270a7d1fb602281210fd9377e1fd8c648a2f145c2b88ba09ba701446e94d1f807e347c6e147ad9bbe1eb45f7480f8752203a44cc187113132d61fb8cb49cff100465a4e7d891a0634261414582fe0bf40e081449cf7070c249817f028d377623e8ddc977701145dd4e7985e618ea2b6c5430ad9200e021806507f6200a73bc0591a6d39d623e84aa9ce7106c620c3b5188107460c5848d0112026c00d801f03a134f60a78d3c8c6f186c31b4c79876211342588c788a6b0ffc29a8b4a9ce30eac23e841d0e3539be26e86b29b2f124c6cb4e6d88fa12b2268c1b5084a13cc23e84d09cd710940514e6980960262733c43108e13996102807e9a9b11f46a64d6f87e23262637c0b718dd309672a8c251add35ee17c85951af5398e05e814499930ecc0378cc89cc3040c0954a518c260ab2521ca4314a1397e2658ba49cbb18a407286e49c870b7c5ac4bb986d6390a548cbb904f928d6548815f1469099e03982668b13186c2c44e5b8c1e0ab272cc5f30c79395e2c289449cab18241554e538dbe0bb45e24e038c12380a728c64705f5337632186a6979b0dec1844a4585122e5a3a4c4ef148909ee66e8bcc827b1d245d6827f04f61034007813c8eef180c3bb4e4f870636b2726c6870981192632486a69c9706d45724e498c523032723c285162539161f98b309c87192426686a68fcb0fe43f24b078c3a2c1a1d0c3770741390617382bc985b039c25d81310a392c1e173863c905b18a40738c2c8da320b43688ac6905b05444164a8b951605440ab8aa095172a640b18ac695032c1c54081b315152c1e0db81af160d38fe14480969c7b056c5254839907620e401a494b85da1b5c4a54e3b804602b2644c38100fe02046eb8c89024a093c1664e398c362fa23dbc6ab039613a2268c7b709a131be0db8c6f175602a271bcc6117d601f271ac34b074538ce0b580949c6306847114e2f83160262716c68d0bfd38ae24384fd09d138a60c186f29bd310946f44e23809a388a713c04d051a2f7a712c4130bb9388e14680989c4301a41504e1f8a0a10aa70ec0650101386e02e8c989b33104c01a4b499b3201d2537ca6f050a2d22666c0bd199a125434d8ce79a3a116c0754c8f802e323a1d3c025074e0f925e3c3fb00ca0f923dbc7b70e32028a399c04317bd102e02d83f1178e339c64c4409881200442058e1b05f21ccc3a682809c370be40b0813c9c33062c69141bd818206f40a34e17832a02626e9c2b7047132c6135821d0471315e29c852d0bfd1e56017821d1961151e28985468ebf023424b82ff18ad1cc62108dd28b2716342c98794881f163c14382f9081e1d7c398874d027a003c6e24e158902055409c475d82da13cc23e875c9bbf00fc1df4dd38f121c3c02e8dd30146119c6ef4e13882a16d426143d980b60f62659c4fd0855) (ReplayFast.packedGroup 6 0x167c20d470d8e1a1ec2769c5030bd9306e3358c1a9d4b1c6473b4b49836a2d22725cbaf1a6d346601f8d191a6d346e7528d268f5b121c3d64bcf8076346c424424d849a00d2563c6550d5d0a9e12782a69503022c5e744778fc602b4033847694ff2a045638e4b14fd39ce1d983b10809136e26d8d549cd313dc27a8b7e9bb303fc6cfc4dd03bd35e65148b6287bf1d6c01a83df021a11da0cdc19b1cd119ee09a87d883ab124c6cf8d4303aa388c6bc40a38cf616d43448e7280eb028c03a44e78a0a07240eb8c7309ce3b4c23a4087806e021c6ec47a58b2e343229bc0530762100473f83cb0c4a14dc22887a48fd305443f487031bed2eae6888bab1bd130363108c0c9eab10d421981489cd30a4c7344ed38bf6123c7b184e889cf139c27584911ec5098e1238262993b093c7aa438f85c60b320f0c2cf03c20e3a503ca0516a619ac5a74a058cda327218fc32906362812187c30f064a0c7c503452b876214ac6874ec580920fdc0328082962b0a1458a4ea787da3b126b3c3ab1d4d351e1008ed28e5700e43954615817a359a157c615055d10f6247843c823b018408e476182161d82083c1071a8d211621088449a8302346a04d6b882a35aa3c9c5950f2635ba7b8c655083514ce14a85329edf1094387871b001a34da400c0af053a200276ec3ab1db92c561448b14976701945d94f6d8bfa17d422f4f6b97c218dc6604f698efa1e247444e6588aa014c7064ca987fe202a34dc4010855030601b82891951024e144809280db01b406083e302161a6a603c21104260bac096476189b6301a1dec5230b1a0ea40ed877f0ec20ef477b488d911a017c7324f679a1203a27b2c7310e052a362a1858d083e172a544ca8907da2a321a8c35104793d8e2eb83830d613d8600d802301013d7e79e82a09ebb148c62d4f5b94d60a245b24f598bfa2e7a7abc381054d3d561c08e929aa32c6459684471549342e1748ede999b0114666471582ce1c52619cd510e210f966fa806b07ca1f8c5f3810b1a1630ca7a9c48d030e12fa2ecc5d904b6146a6afcea902d6357c3d880010e1b1c346cd4f079e0e39f27a8c493011a37e26c7cd8f1a192f8e2008e1e80df005c0378be307993d3e2008cb2831306245624e9d9d3a074c71d8ec380d23b0c6394f3f83a613a2643cc871e7d3d363f1842b09b637d27a5c4fd090e1a3c0cf84c09e9300dc04b4e238312388a783c19f017a3c1c5644c258d9230927a3c2ab1b4e0992157c2d1019a0aba7a2c57917c13b562898ed494d314ec73f4a4780a20adc120410181fe04040564a3794d228dc0ad8a469e871aec4de4f419e02272a28fc5990a3d0416082813f01b6339213ec27d0e213cfe1d88daa9e7b2f9c1c080ac9cd7057c0484c938872041c062474f80b239aa31dc61b0c7504d639a874f1925001e3828eeb000e04d279dc06b07c93ce639681389e6f116c07845938d1e164a79ac5971b5526c60be8d22935726ac4d8831913793cce14287c09afb35f4381496985f225a24b9c67312e538ee2498e3a9d7f01ac1d9808b1bea0e9c75f45af8a4216bc25e4f3188e6364e2fd8d928a37146c2a84f2f82ce29b2774c70d01293b1661c8ee900023b143e84f1f9e3e1e3a097c2eb025d3cb621f8c5e9e57074c6394f2983a602ca6b7c05b1add3c9e17b814a9e4b0fbc6c44f2383a633d2790c67316ad3c563368f149d472f746758ea29c2719ac77b4c8b8992172224ec5fb0d250ef624e83bc8fbb1f6c3ee877f0f1a0f040008c98826f322c09b4adb82ae2b6a549ca9302ba05d454d4b05807e1c143bf809107820efc0a68e1295432c145504f1f8fc2172278ec0ff03bd3c6e0a5814702fe0c0a78cc68f1d6938b63438eb48cff19fc716413b8bea1682007c1370276003c20682809e2f01646924f1587120cba779c44717051eb677984fd0e061df43d64f1380ca0fec1f14e138a4210fc7094f1185960b0c0954f0f8186118212cc65104b20b32786c06507f62eea779c4fd1de50db667b8b8a81470b6c02c87fb0146091c1b64f0b8cde306a3e0c5950f810db607b836d0e452d262128b48994b13f46524f09835e3852783c33d01e12ea6684863b0c3208fa13fcba904fd345e01f8d169e0b0df40f14bed830a2fb23e0c03f0f8138761fd8e1c9b8b06bc6e24f039a120072633c051004a019c6334c4391322b246218e749b8b0be46e2800f026d3c0634e8c9b0d861b144e34c398b1a30e26c5c4231b1530c616e8c3098b7330c62d8cbc94533c0451483ed144928a65148f0187e60fbc5bb4eff884a1c6a313c6270dc93bf65ea84ac99e712146798d1087cf01941f34efb8bf61a4277cc50b09813bde2c685a8969301645a44ef58a16064c2604ef3890e1cc2409c58d10253bc6684823e902719b40b788129a5705bc04b4ca9909232a46954eef8f0e1c3414488489973163465c4bb185122ec267ec7870e1a3baa3e0c42701270a643e080929977109465d45338a66188c00e413d85f2057409e8cfc9ddb1c143bf87ac9dd70a240494c4f8cd6313a75dc03f097a130421f814d1d553ad6246818d0981322615b8eb4950f017c5438c89111939d60c38eba9a7f13f469f4d4f89e639d22c8c5911a9d21be0c3886e9dd316345ed456d8a4615b2747c03f0a463a3a2b6c03f07da15b2262c19309893b9e0b8866b1025)))) (q (q (ReplayFast.packedGroup 6 0x157452b891c8abb15747c54b179cae2c5a7c9c9170aba24aa58bc5410ab200cc00f8b170abe158c4a88d19984208fa58bc559003e009c456855d0ab6229c68c88ae8a8316f42a08bf11f0124862b185651241150629c8b170b0216ec2de8541076e0ed47c98e25163e206c40f8279104d3e4e59b85d7109e212c7c8c6bb108d3e3e42588470d9220aa465c8d711952c5e1d883b31642150c58b4f8d9f1a22c27c0cf81102d2fc6019801f17e13e2e2ad892091833e2c4ac48a3918623042b188a29f1b229436488ae9f17255c364890a9f1306d46984f8785f2003a7c2c2e914613e0e23888369f03158c4234d1997d601f47394c0b80ba346243cc01f17bd0cae208803110f20cac605891086533e0445c832911f53e0618a831911893dfe00f8bdf0696026a7bec62908c13cfe2a188429c6f00cc00f8027006220e2020c1590081034e1d8801f031e213422e40418082034a679c01f004e38da673c3b1003e0ed4018812119cd31b620883b1076a117423086211df11ec643c88ef063a2442119c08b09221ec2113c227046600d208cc0f905be04643194c5f858a31b224ec5f70939314625e80e709812086076882101d1129e23e84f1094d2b8e5718c511561021e2a180869573373c65e46df8dbe33ca50cc49118ad1a5650c83ef157116c61ab8694895b317c5fb843f0a4216c42564e4b9c962022763c5bf0db61a5a631c41f18c50e06177838091032b8c440469589761a5275cc37704020e726d7c0cd1e9930be17481ec91af236436488d6805f3ae40178ec6854b1b3c1524269985e09a26d3c4931e7d307e219845a8c6b0ddc1ba8c728c1f181c31a42ab8c1e0aac6d3826295370b44064860f0656307a08bc0f9022d1e9e25d851c823f05041be811e88db121c26041779ca205dc39b876a857f0afc3d3846c95333dc46d74a4d9536055c526417982ee055c0bc49d993b2055c54c41bb826606ea7a6c2d11cb53d1e2528a9a9e73033c06588569e5f184c7a34a6b951629aa757c2e1068a0e7a64bc7731d5d1d061b1824705aa1d02227c44f08ae325a4edc4f113b53cb61438b129e3f01241e54381849e0e024f1c7ff13c632fa726c48b0c9e130a286c50d1c993c1e35b86ec8aab155460c825d17cd3b5e2a18f1f1add055e0ab8acc9d6311345de8eb09d931a3c34385ec8a9b15347674d0d977a113463a8d0c95c7055c0b88ae295332aec0af8a989c830b1416081e2855b033c1564e0f80a611547834c1b85c20ba411f4c0b9ae6302a390c28f148d1a06310845a8ceb19d43408c408d1719f43458c4082e71e0c5ea87850f3a05cc33984ad081a16a2069c0b70902111c680877d0f062eb43908bd501a52276327889c8e730b1c160827689bf137c70742fb8496171c2a241bb86d20bec0dd87390ed51dde1b187768be3182c32285150be11c5e33585b11835172e1fa83e480ef33dc38b87e10b2a0a6421380770b9538f620180609bcb058c3e94ce98c8e20124f9c1311bfd27ae3148ce893d337a40db8485016e3ce438849e3817e01440cf82b7089e03c24f0c48f0835271e21489c693bf27a44f089e30d82277a4f4c9eb13e61b144f449eb8d861b344f54d9987e6340a6bbc3f501e5328679e81de8a5711342954c858b1e0a1c65044b3896e12cc25d8c8498f3114c63c43e59e9a0f925b6cbbf07411e8e3038b6d0f4618ca679c2ed0c711c9615b80511dad0e061c08ec88743183c19182aa8687186c73c42af855e1c9408b411b81f2046a13ac347074109b630e8e40821b04346f2411f868635da030c11f00c6018413a411f80fe0204136811e99bb12d422d4baf87de0f621afc595083e0d7a580c58d084e0d7a56dcbaf0e9d2ab66ad8f2d0e391dfe10380ac80ef00ec1f98cf70e221c4c3bf802b00ee0f023c9c3ab083e1e4a539c2a118e501de2af8076920b19cc4824a6d87ea2fda52cc6c3108d295e2b089509367065466749af935e0c344d944e389c60e1408586b30bf611e2529c9c713921aec4e54a3380c60202378c28914b10f0e01f86f10785265e35d899694630dd41d249ed85ba15ac31a47278d76269a36bc3790dae0e922f7c5ef14a63cbc51c414f8e4e27b45268a3f029e295a4f7ca4914da056c51c49ed93da2ab451949ed82ce055451845ef8bde2ac40b18b008bdf05ac0b88a9e88931fdc3f887b50f3e14a42f78448883310646cc4489891a122406249db836e12a24bfc42519e50946128897e93b328f4440ce3d14e520161b4880486e313341b88cdc907b220441e803493af275c4ed89ee93af27b44eb855b13b127b62b1856913d92a4e56d8a9313d127c636089f0974b261c4c486bb13092b6e36386bd13e527e64fc8a6093e318bc4f3c1f50c9109460a689e704a104f6142813c81af0b9406b89f095271aec4f54a37843a08f23acc759146e2a4c0b88ada946f1d6451b4093884e16340494b6d899e2e925a2cb6d168a2d4a5b6c66f0cda2db27bdc37718e53de61438a668eb33de43ac8a3102c228fa3acc1590eb13de60b78a9293e30af42fb80c493b727c42af89da9eef1294251892893cf129425189c093cb279c4f284cf13d5279e26684cb13cd3dd603480ac969f12845a7497f84a225fc24f897c84a3261c4e184a113910936128824c9e5b0fac79647318e621bea666c12119993dce2eb82a08f63) (ReplayFast.packedGroup 6 0x22c2309c3b1003e184a37bc3b1076a1a040168697031a05341d8801f0aba194c294861386a602645714529829a007c01880f10a5115760168697031a0534019801f00621a44624862301e214a41a082408a530ec40a68411003e00c40a484b9813627ba13cc14d08220ec400f80311506251c3268c410c42188c25f80f1125e23a42508263819e2ac20c6c34f005a2cdc20883b7076200cc00f83b5102221e44578b47162e063413184b909762a0c326867f1852184c12042638ab200cc00f8567096e098c7c6823f0ade230412488470d9224c43038c3084c715641db83b30afa15d446082630f861e6c37b87f104f223a41d0895c84f31b246db88ea84c7098c364893112a6144c303852884c725444ae860b1169063658b8b47115e21e4408834f005a2cdc1db83b10aba14fc2f9861f0ace1ed4474895d17fa0b3c1d0866d1ec61d5446088d70e8a098c7c6822d118609e447c87eb06fe0634184426384c610a449047b5805a0ec459b855d076e14fc30f890a8abb2c5c5a388af10f220441a78b37076e0ec4019801f076608fc626855d0d92255c46087b512a5255e36683b7076631341d884b914de250c3dac55b1639157658b8033003e09044578879102200b459b84110762157425c84bb06ae184e4588db9052915761db83b3003e2c5c019823f189a2d1c4ab89510a2623a430988af166e159c4ae83a10eaa10a43da855d0a512fe61db83b11d012c5e4578b17168f00b4019801f1cae3bc458dc3b7076218642bc853e962f21e4408802d166e211c364884b166e12e41aa8623186a2a0a571cf5b11852a0e541894d0d86251a541c6cd0d8a2582537c9410d9a2542485c8af118b1b2442548bf92120edc019801f0766237411f8e550aea1d5448587b50ab622d62898528915f0d3c41543518066007c2bc858506a121e64428878914722bc59b44d9876a0ecc26c4885966e00b41d88b1a90f32044425802d0d2e0d5c1d888791eb6206a43cc02d0d2e0d5c43c48838706175c63d457785e20ec41da83b30c7e37cc6308577127a248c66e8958909b186c22d46f1966e10441d8801f076a00c444284c30d92220c1a18d090c363e7a36bc62108c1177600f809a869f177445185dd005a0d3c1d18b37082200c44268e3514dd0d3e2ee88a3004e0bb45188be7069e16142b98579005a0ec45b28033003e0e8c36b8e250de22a0c60b88b491473dfc1d145dd869e007c2ee858311463dfc04d8c6b0855228e451802d0bba0a54019834f0af2007c2c28c1691470d3c2ee858517e1177601685dd10f2213640d83b11eb5177601685dd11461a5c00f884d05290abe07b82ae914717741a7802d003e228c105809b0529228e59b8033003e3e741bc839f085615ec60d45dd882200c41a2834b066e0d340a48391069e2cdc20883b1003e0ed401885e3051a3be42ee8f9d118a1ac44f785f31e6d17762088ef9166e0ec400f80310a0a083435a80e913de221444186bb110d0d3e0168b3708220ec400f80310bba3dfc5fc8b6515c60d3c45f8345066e0d340a48ef9162e083407488a2962f104477c83b1085623144f78ce71ce5231644288830d8e21fa45fc02d0bba0ec45b28f7f162d0d3e1d8834b069e082c37888c3118a1b1c45f4ae3805a0ec45b285dd1efe2b8c1a58b1695c700b41d88b6517f217747bf8b3715c62c5e378881a95c73dfc208803114df0d1419b834d02920ec400f8031108e212c40886bb14d6213c074894b85d607b2459c4dd0dfd228e4f788108cdb0edc1d988b28bbb0ec458e802d0bda17742eb8edf05da19b457183b70766256c2a983b1052a29bc451466d87462cdc00f809b109a31ac34b8f9c8bbb0edc1d9895b0aa600b42f68ae3082617744a5866d1f02210a336c02d003e104c2f683b70766256c2a985dd06f20e7c1d88b65166e00cc5a3866d109619346148c1a95c70edc1d98c4d162e17b2537ca6f05123de24f7cae313dd3e7e07484609f3b3e747cf894d0d7625227cfc6c10d8e258a7cec95d12c21af44a3477f804e1dfa7cdc62108c5155e1db83b30baa155a7cbc13315b13e567ca89630d8a25227cac6cb0d7e25322b3c56712ba1b344a44cdd87a62d6a653c62119b92ff64b086bf12b92c8659b85670d921afc4ff896096232cdc488890f0d761b1c48a89ff120d2a0e5908299150522c6588838915dd22be3648846805b179c016468b8d8e241a2b3c6c90d96251a2a0c8690d92216a016c02d07622d8a016c3b7076615642a08f95115e16fc2dd868b1f2e00b42b48567123e3134453468b876e00cc00f83b312ae313411e402d915e16ec2df85410ab2104c1db8033003e00b47cb856911621934653868b18460902459c5d30a9d22c659b88b30d861b047cc88b1076e0ecc2a9868b12b70b0c5fe48b3876e0ecc4ad8c4d11653e661db83b3121631344524f978b762cdc1db83b3129e153c2a985d30d160b0c1638955073e1b0c48448af9f2a15042ac83b7076622bc7cb85df0a9d3e5e59b895712b215ac363891f116310a44a148af9f2a15042ac8b3710860edc1d9854f076e0ecc62685d3115e22c435d88b29f2b15641db83b31f2a154c161863e9f2b150442144d989b211c27c5c64d1881342e487855b12110e8616783a0962f342c61b8e248a83150458b883f0ab6211a52bc413185e0ba451885dc8abb)) (q (ReplayFast.packedGroup 6 0x34244514263829a10441d883b504f1033e193814d166e1b241c38411076e0ec41da83b3019e130426182350bba23a430782cf01921504081893b08c217cc7b188cb06c6079c7c6857505de23041258b6d025703d407d812b040a226a0f3c363059e091c1d087510ea61be43ba80f501f60e2c44d81e5070a367a067cb370066007c06780df18ee05e20c6ce571751033e36483b111d2033c22e892e82f33ce447080c910bd037e1d8845c805b2cdc1d8802d031a053406f81e702f2098c156823516ca0bcc4b1866b156211743e142f3805a037c59b82ad115e2c6c0c681790d7e0d9c4758953059e0c84179886b03e20324528832b8ea61dd41c542f381be0ab4019801f05e615dc5d442fd9f2a245448886bd120d0ab615680df0c2e098c0c6814d08220edc1d8801f076a00c404d8c410cfe194c0a482fd02ae299c0ac8a4885fb2aac54a815d14710ab606f861704c606340a6802d08260ec400f86970d221d7c25c426382f2037c0c6814d003e00c413141e782f2037c0c6814d003e00c40f3826381e20d0c07441e7869e0ab40f388dd1222037c0c6814d005a2cdc1db83b1076a08d45a2835b163e186c48084a504c50ab606f86171f15079e06f818d029a10440f38343098622140c6814d003e05e401880df03ce0d0c078841109860ec44758931019e2ac425089490c1e1faa0f3c1e7031a053406f8179003e00c40748885046b10441d883b50986186c23041e7831a05340bc801f006203a41a783b110d623ac0f880c906422aac54f835b0dfe39ec1c687ea82f3342406fc84702f2037c0f3832b05fa188c7c541e782f2231459b417981be00c40c6814d0822079c0a48235069e00b459b83b707620ecc48782ad12221ec45b2866d0c06198c33586c71182241c0bc888f16220e1427184dd0b86175c48186b3119617cc125853f1212342c289854516ba2dc43e384690f650ab61a7890f01be08d47c5861f0c46242415685690ab63e62195c0df031a053400f80310a0203c43108f8a81bf00c40c6814d0822079c0a4834f166e0ec4294890f122a1aec48884490aba037c19589ee81bf0d3c294855d11ba243c59b89150d76244415c818d029a007c01884b501e2037a2aecb37069e14a4224890f122a1aec48885010dad1126224818c8a532cdc0c681e70762177429486c311fa0c442ae86f7168515762ae832b05f91576018818d029a10440f381490762112428089ee8a532cdc2ee834f057206340a681e7005a23e4188855d0dee184c1d883b50d0214a22aec18d029a00b41d8801f00621a5c3da84b511d203c449780cf1555079e0c6814d069e00b459b83b1003e00c40f382b90bde1774329833d140203c417e892f11d2033c190855d0dee2aaa2f7cb37069e079c15c818d029a00b400f8031121e245435d89110ca60cf450088dd01e2182406f869718920c2c45f42b995061f7a0f3c34f166e0edc1da8b1f0dfe079c15c8567121e1a2c48842b9831a053401684110762007c018833d0c4203c425f8697068202644f78e7b0bdd079e0c6814d0c1e2e8a0bcc8ef029a10441d883b50266201456c8adf0ed60d6c261873702f2079c3b8885a846b2cdc11a834f1f1d08c61db83b504620ae458f460f882200c40a488b3028d17765fe86c90d86258a13ccf7d098508d62ac818d029a00b459b8411076200c413c82ad0c460cf40a48f8b0a0208d43618a83089227bc37284b510da24cc0658aae889305342ee42358c463e2c0c6814d069e00b459b801f122a1b0448386d7013208a41a988a50d2e0b7424d84b5046a2404484860f0c0e112236bc34f166e188c7c589150d82241c018818d029a1044016833d02920ec44f7850b14d51406016833d031a05341a78b370762007c36b869706a6140404c8f5b0d8622ea36bc82b0c463e2c018814d082205241d8801f0d862a0c47e84b501d6140443c879b114114063118f8b0762007c1a980991eb6231a156c18d029a0d3c59b801f00620ab40788621065612d42808f8b1505140648386c11f162452195c18d029a007c01880f1062f18841d883b508b50ab60c6834f005a0ec41da82fd11ba0b4c30480df0d2e0c2c6db87f10ea60ab47cd890081bf2cdc1a7818d029a0ec406f89150d82241c25a8901019e1bdc5558317065623ba06fc64d029a10441db83b1076a00c433f8c410c42240425f80cf01be2aac0a38317046223ba17ecb3707620ed436186d7031a053401683b1003e140434b82fd0f8622c404d85ee916306340a6841100621fac0a48e7b0dfd0bf60c6814d0762007c25c802d07622acc34b818d029a104400f803102920bf41a080990bde28e473d82891b5a231a3f5c3b1029a007c25c4501831a053459b8411076212fc37b87eb15560e241908311153e23b446d85010dfd1fae0a68411076200c43e180df028e08c43f5887911b6033c479487986223e5a3f5c889019e22423e1c933019e23b237bc3b7076a19fa13cc18d029a0d3c59b83b70762007c1da8031121e09e437b84b5125e1ed447480f10642033c3e147b5966e06341a7890f04f212d4497802d076e0ec41da833d11f20c443da86e510d2032c3e1c67f15551b9631183b7076a19fc37247b5829a007c01887b501d50cf63118653067a1a4a3dac279029a10441d88031029223e4188861315b204cc44d879b840a) (q (ReplayFast.packedGroup 6 0x5e60918e16826700f4773412b80d2319a07bc28b102503c61d58eda81cb05b40fe40cb909602ce59b80e5016600cc00f80270062211c3638838816710a406780cb01e210441da802700620ecc07b82e9185e28c462f83a506ee0dcc45080b3029613b453f40f781ca033c06580f7102e20bc4a588470c0604ac1238729101904ae2b581ed07460b84185812b184e2322095c1ed05860de47b9410f81f6040e21480f9907e20bc1dd883281cb03e406740cb819e040c208818d01ca082c261812b019603de078884e81970e44185820b006203941068411040e051c176802709b2043c1668245187e209c6848031003e03ac208814701ee222442b887511c204cc0658f4681ef00c400f80eb013610440a381bb02f2079c252885f11220b4407b8f4d06d22efa0f3ca4d026620520ddc87d10e221441b482d101ee2efc6d7412b841600c400f820d01d6026c2088207028e13bc3ac812a831b040c010842a82ef05dc439831d117105de196831b10ed033e067882a8207033c4158b37108e1b1c0788033003e009c0188839166e1b1c095814d03ca10440188207041a051c40a884f101a05dc081882682ef03dc1bc8647063a0da440281bb0ed2131c3778ed91b62175c421824b103d04ae71b820b1021045e1b982e1066a0e7a081c379187d03c6078884b1f222cda078c0f101f30bb4019801f031903c634e80cf005a2cdc17e80e5120203ec2148909077623fa067c02d166e0e1c067869d0d7e0bf42ee842901ca03ec49189310776254a067c0cf109503961d8801f076a00c41a1861b0c7603c41738f9e81bf160c31b40cf966e0edc1d986cb019e228c06f80e510fe3e542ed8f6301f6250c2f986591282207447b88ab022e0c4c16a82490abe160c48d82ad0686218c0398f2f11ca0b9c07383510579039606f80cf114600b40f480fb0852155c0bb84d90706175c7b189ff0d6a17cc3208659098e39e440e810301ca0d9409588a9125a217c07c892682570eec456894f10ca24dc07cc2d5049203e41e982be8207229c48b891d10ba2464478891f05aa092430680f9085a0d8411d40df819e228c0168103025607a40f380df085203ec0bb40df805a13644ff80df0be6190473c842901f6170c0f588a7122e247448c85d30c1a10b476a891e83d7174c0f883bb11aa22b44a78865126e15940f541f1919e22a4496885f1f26249c0f5c07301f21d020f3c02d0b0231840bb80df0be620720bbc92512aa0eec499412b966e1b2c1d98f9511a6138c49a8e571156045c16a82470ab215cc2bc85831286250448d82ad07a60d0c2a388630f9a1d1c133410391462cdc365810311a6225472b88ab02ee045e095894101f703ec08b41778ab2160c48d82ad0686218c07b80730e8104ae2908033003e3462081c8a31cae033c45181e902060a0c08b8325085200b409585590ae605dc46a88ad05aa0aac68488e682ef182c2d381770776079a0f4c3b1076a186c07886f108b505de45388cd02ee247a0f3c8cf115224b40bbc2d5048e144c3a1412b82060a0c4518117085200b400f802707662fac6108637010604ac5148325124a229c46688df0cda0b54155855f123d04ae495889710ca239c0f582ae822f16045f84103819e228c01683b10066007c1da8027006210a408186f110e621ec07d883d0776213443e4103914610a441780f1005a206c41983bb107e03ee2de8b1a81e30ec41da84b71099039644b83bb1121033e59b86c9070e007c018814d064e033c06381170ace177430780e501d221a468e80eb046207c447c836101e2226c1c284dd1b6203ea078c3b1076a04cc0bb849b08b503960a68b37022e159c2ee860f018e0c9c3648103113607a4078836501ca23a4167832b1cb503c60f480c7064e053400f803101e224bc11884a511f20d840998176822f053400f8031022e0d0c68480f0822f053400f80311ecd03ee46080fb029a2cdc2b385dd0c1e0e1c06383270d920edc1da849b08ae2c7c47c8361022e039443482d703e205dc099889b16421d842eb893b119603e41258722822f031c193814d003e00c447480e9059e396c3a8876519d2226c081c385040a376207dcb370bba159c1c386c907620ed422d8bf50c5236cc7b188e91276232c1678e5b06c6092c3a886f901f6226c06fc3851cdd033e0678117046a2cdc36480df0206098c4744103829a2cdc2b385dd0c1e0e1c19386c9076e0ec41da83b3059e396c3a882790a82040c49d84610be63d8c465836303ce3e342ba82ef118204ac12586f884f32cdc36485670bba0ec41da81f108c236cc49d80f9153508d60a68b370d921044261892f094a2a9a08bc0cf04f2045c2ac8d09029a08d406f8327166e15cc2bc82f30cd619a425288e1125a24ac1678e5b0a26149c3aa42f3803e026c51f42ad805a24a42bc83bb1281045e13c80cf1a12053411a80df005a0ecc1798117055a29046918694855b0fb41f98a3b1a46285213cc0cf1a12053411a80df005a0ecc13c82ad156e2b0c1f6811705e733cc7394117864e2cdc365891b11be245c4928beb059e396c26c885d0eae24640f886f5022d0ab60a6802d07663ddc252815f126610a43078917152e0fb454e4279819e053411a80df076609e47bb84a502be24cc2b985830c1e13644968917152e0f4c4934279829a08d455d40cf819e) (ReplayFast.packedGroup 6 0xcc00f8b2316322ccc5988b350ac615a4753894f05062fe411c40b3876e0ec41d9884b016617ac2f485e50a9e210c0e78b27163a28841f78e73105d073e03d88170abe3e0458d883e82ef131c26482d1106d050603d8816823700fc6a541198c32007c013808100fa15fc5f4410b899a205203dc07b1095033e71381a480f7033c1db83b30aea02cc03d84290dce14242878503108e210c41783b1003e0ecc2b08b8716c62ddc5c08b091af20f4c1ea84d1046a2a2207ac2c5059609da066c475021613a203dc0f5016617a4067811b028202cc07a817705561b64174807b0822009c01880cd073a0ddc79e837309d2052c53f8814819b03d40bb82ab01660e4c06785e90bca01ec1db83b30aea1ba436c81f5042201c415e82e90d7210441d88033003e009c018826b04522f9c0fe81f3068e0ce41208bff097a03bc76581a302963a4c0e780cd109e20dc1578832819b251c49a892911ca033408c41f3907607cc408422981660e4c15042118db21ba41748413082208441ce834b066e130432f83b70762007c1da8031045a08a4074845d0c5508461c9829483eb0ba4208801f004e026c5ef8f7f1a8e0e7405684e906ea0dcc16782ad045a08a453f82bf04c6225445084c916a105de03d80b30bca17a406782610762007c1d98b09161a2c0c57f8b0b0ada3a9c7038a54828302cc35c83b7076615d4421882b101a0ba437486d904ee0af4423884f049e0b7c319864303ea207a08dc0f500f602cc2f280cf076e0ecc2ba838705560ecc5848b0d1e7e2c0a07ac42b019e099a069c2d31bde380a03dc42b019e0ecc1d880d300f61012069c1e5016617942f480cf076e0ecc2ba8411004e03d417486e90db20e541cc82bd02ee02b427482a7059e034c5a88275127e24d4266889281a7033c07a82e9082202cc36c817709d20b3c2f28395004e02b41538211028217a437482bd073207941db83b30aea046c06982bf045a22f2069c2bd01660e6417481e504ea09e441682d501a60a5216ac329116d046e00f8283162a0c6c5ef8a5f10b2046c47a417781ea0ba40598399028217a400f8eb901360ba405983991d720a540bb8b1285a30ed41d9810b08f10ab6208803102963ae40a44141816603d41cc839502820c0a0fac1f505590b3e1da83b308e1050605980f50732050436c86e90bd2033c1db83b30aea0ec400f83b50be614fc1678cb705a211c414a8939127622f449b855b13f10b4620881c309d10b3e05980f5072a0e6418042bf927224fc49a893b11a224dc44985c70ab613345cd4141819e02cc2f480f50dd20af41ca85e518f6050215ec3b707621804301860b0a7e25420a0c411016603d436c846709ca0e6437482e903ca17a41db83b30aea0ec41da827516a209e40a083050be62fd477a846084f3104425e8b7f0ce62e220a0c41101ea0ec41da8141105a18a4260845a84eb046c43684c910c5046e13a80b30d72046c3f787f9106a1ee413c8943129a234c32182ac84f302cc35c84c9099613ec45084a31d72221a13ac9610992251a0a0c3b1028206040bd845c83fb219c436886303fa21a20a0c0311bc231b208dc2df0c6503d60f280b30bca0edc1da8027042a03d437683850236131c6ca86a903860a9c2ff8601061202cc35c814104f2211c31987f90f7213e441d411b816617940f280f50dda085413a8837085617a406783b7076233e46d485f30a7e220c0a082790236180c305895084f30b7c16b890e823707940a080b30d72046c3198846823707941d883b30ff21bd408d81e180e210120a0c85b10d2216442a83130eed03d60f2842b01661ae4067841308220edc1da83b305e2162436a84bd0282197c2ff86010c3a03d416487b708ea07844198033003e009c018884f055e20e207ac42b1ce601c410a81e501661ae41358ecb1d2603d413c41e1927e2184481892711c6033419181e0855f132424f8b7e84f300cc00f8027006220ac427880d107220dc16b84c90d49050610a821706fa050418482f11cb107f630180b30d7207f440387f30c5e380c2ad8857045e21920fec64301661ae40fe8853055a215413c8c9d0b86218426486a2855b171c1b742ab8066007c0138031105620e40fb880c819f033c42582ab01661b6442742ab819e212c05985e10d720ab41b9857d0ab20edc1d985750c860aac1538843107e207c17d85c70f920dba156c0cf05d215f42c28559076e0ecc2ba80cb0d721bac36c884f055a25644ae895311f625246df87ef0f8a20d417d864917722364264889f193a24f2156c5590b0a15f406782e901961bac36c884f0d72190c1db83b30aea00cc00f80270062210c423883f104e20e41b58dbf0fde1f1441a82fb0d4e07f440f84c9102a327441b42ab804e2f9c79e85e318f509e61278f5684eb0ed41d98c80819f16142ac80cf045220ac4258823184a211a067c57d0b0a15641db83b30aea033c35c884b1086211c41f882b1036180c16c85a70a263b44318426780f639ca131c88b0632222210dc415043508d611a8a86849700ec6fe424783321432122c3b513c108ee1d5835e846b22342154231864a0c7a07bc03d01ed082e01f83c083fb1af41b840fd840209d206bc0fd01ad07c630389ec83db185c36f41eb88023c7a0f4c43709bd079e1bc86d28167198405941bb806e21120c6c2871b89))))) (q (q (q (ReplayFast.packedGroup 6 0xd0e08a80590e290266025818301310cee1c28dac867319bc0728389035a3c9c1974337994202b219ac73d0e761cb438787e6823b01146eb811c865b111c55c432b82e20b56278847d1b9106060c082d4865312040af8bd6864f010458941e3884201740f14325807a34aa190c4f70cca12aa08cc1bf0231072e0e58c5283c706bc0f1431f87da340a18ec08d017a00d2013c02716c90c6e21d80c48633057c50e43178eda3942188cd1503f90c367af8be68617115c6a4430788aa383c621430588aa09d44f142fd811a12340fe42fb89023b8a179c4871b1d0bc600d8dea82c3166c0b042e7886e11c216fc48b03f90b763818e3285b318a422f42d782ea3c2a16ac48d19b10b4e0c58b9c85a33c3c6b94039822a00e45a441e78a86079a167c17d1a25058624881fc826b058409a42bf87460ab44da42bd851e3a3215cc4910b3e07f2157c09d171d003e396874b001d0ab659b838916250aae0c182a7817a1854112429f822a2d2213ccf851ef60e920f3c05d03cd089e1178498803f007c1134233803e08ca13ac01f1c9909ae00f8a9884d3007c44e4267803e337a12cc01f04b1043600f810c83ab007c0ea424d803e0932132c01f1501098e00f83de84bb007c6974257803e3cd2120c01f1a1d08be00f864e8457007c6d54229803e1942112c01f1a81085600f8bca8423007c2e7420d803e08920fec01f0835035600f80d483eb007c1154035803e00d20f9c38503e3138405941e78532165463140cb8196154a0f1ccdb198d063632e830682b310242074141803e32ac04583cd079614bc2598c791d6104d62ca848105f204d411d411f82b227a208cc17b1cc5043e12985711839042e0db842502be34c2084c6251921040e7898bc71cfe07ac28b8c091d8903ee0ce8da10112123407140f982a60632071c01f017a012c6a181470c2a078c72080ff0212347419d80e881c31afc36189ce800701742108d3b000634ca069cc430d1e39d2065c01f04ae097401a40b3803e328c7b886b280f7054467f8bd280df0fd41f1806f07c100ce1f88d88806300dc14f8f48805b05ac7c440279de62af200fc01f004e01ec087807b0066009c018802c80f7050400f40338852007a018c0f903ea009c59b8a5900f6187c0f34027803e1b8403d401f816620ac019801f004e00c441c80cb00f607c4366811881972cdc03d80cb0cee1a0c62040cb80f6007c0698bdf01360d5c2088033076a009c01883b3107216fc76381cf108e1ae436780e11046032c7018653023e1fbc3d3881509d230444198e5f1f050386069807b003e026c5ef81cf0d9e213c059882b06ae3b1c42386b90b7e00cc01880271072188c07080fb0d322034419864103e6390a069c10b166e034c081807b076e0ecc36d86cf03ea07f42ba8211016601ec20883b50196047c10a84e901c62e7c423884f102a20cc1068836819700cc00f8027006220e4423884f104e032c41189e71c050846059807b01c20854117811f0066007c01380311072211c4278827019620fc42186050ab627c20fec1fd02162cdc03d83b7076200cc00f82110c4608f42dd85eb0a7d08460fe8e94841b0b643d141fd80f6040c1ab8c2a81f7039c07d41f386ce1fbc41a80cb0d4d042e05981f31056042c41d41f380f6185c0f941cf86ae30f2069c0d3039e07ce0f8883a839f2cdc0e7807b0db6211a0e7c0d300f6073c59b81f301a6073c59b81fd00f6083440d8c2b00f508365278b130cea0a2c57d41cf8c5a073a0fec07b020602cc15580e301c220ec41586b900f60b640f7883310462d6440a87f1023e1d4c413830d1ca9034e03d861701a6211c41d8b3701661b3441540d38206034c03d86231045034e03d86850356185c42380c70d72180406941f5816620aa0e7c0b300f63e2c15c4103820600cc018801f004e20e40e781f1166e01ec0f9c3b7076a19e20f8c0b3105601ec36281e79f16213a0e7c0b3105601ec3428617166e042e3668846820701ec20880311ae6042c08141778bd6179c34b410b816601ec019801f004e00c41098c9f104e20ac408883906220c5c5a788328207290c40840b380f61b8c03d80b30c423e2c427810b00f62cdc36081028217042c41d414180f60ec41da8ca6821701ec1d883b5194e02ca071c0e3021502ce05988328217188407dc3b1076a12ec23140b3816601ec07d810b03cd046630b88468217170c03d864d04c20edc1da85d30bfe210c30f86170c463e0441f884710461f5c3e58db681f703ec42741039ca6211a07dc43f021603ec41d802d016601ec1db83b1021e211c16e81030c3e16ec29f85590af615bc417884303e209243f787f70f8a1d1413283ef00e6152440685c705d60834518881e820710fc08580fb1076040c016410f821e00b207dc02d166e01ec360884701f607b42c180f882171b8c03d40cb82ee042a059c43f102e02cc03d81e7109e1b8c62380cb166e00b442380f90d8210a441d40b3902e01ec1db83b30aea1b8c6238a57166e211c08c80b31f1504664278e250d82312c3bf883a819715f42dd85ec816701ec311861f0066007c61b834d048101ee065807b003e009c05980810232160c42341198196211c059807b0066007c08c8b07047d032e03d80b30196212c35c80710c06050416e81cf0ab209a20e7c5e90bca0ecc1db854f0762) (ReplayFast.packedGroup 6 0x137e0d6815c89a3142c26844dd9bbe012478681091e2513662c78289106113562c782890cd620c2268c08d1b4a127617e859d09310ace0c882b2886710cc66a42ff938e2842075c2ff07f603aa227c66b0b51095e27e808904ae121c691880303421794108817909ca12742188d3e883f348c0ce8802876f2bec6968aee84c70fec1d38262844f089c0fe42639e26098c5e340d3891a02340fe830b01a50cf61fd8ce285ff02246e68bc71e2613542e68df885a3178c2028cb2844b0b4411242ab994a3034236417989fa121c6418e2a80db0fe40bc8cd700da0edc782841e844b02342468187017a22645648615044a0bfc743844f055603b473a850906790b4627e808d05a10e4e1178392879f179459b41e385f2078a1a3c59f0b3a33141e742d185720aae246808d089e3d4a13fc2891815083615c8cc4828f083404140eb8856179428840e39eda359204cc5e9166d001604c818317f6066c6918147017a060c02580e301d637c4743800484fb13f4718818b05a209fa0a3c19b0555024e14c89d4800b060c05e8147068e3512000c4270532024c1448005000209f2266c29901260a240028a911c6504261fa8e0d02120f321fbc55907ee02144c88e390ac2264a261c3eb03cd12ee65f8b4a83f307e43fe44b39b061c446c6406f8a6a01bc25b4387808e0e1c25944b980ba3da2259c3fb00ca3c4c5e38e1d096601fa250c19513b906f60c785050386124c0be81bd180d0e4e02a839281c7060c071439180e20f0a0aec15d07210ce61f684a083e3105c0f8416d82da0ce2187c6ed061d12662298d0c81c70234071414180aa050206ec43501b911be2828dcc88c708bc348445f8c6e2f844fd406f8a6a01541fa806f1c1a2d2c237853d08bd0a9e769842a82cb0704030410d8516025a005ca8516620594086804d1632002c0c58e2f1a420a0c50f8cb91665002e7188b19054e36841418291143e0fcc00542a79632287c55284b91599002e589800b14362b5401d8c3880172ccc213858d00150596086804d0112170c399809d09320a0c25d8b30821b2cc40b281e50b8604345fd8a1f1646358455241658b86130c5fd81e5054e38c45938aa9162638647a7816515a62cf42318c6e8987170c0f282a7009a2c8c70c8f4f080239fc2a1810f03ba29fc151829913e912ee5998b191d4e2c8a25cc3f31ab512de1fa8b4b00aa01bc706852f086211cc16585511bc512d62848e2c82a73574546400b82a6002a236c4fd08d912ce7ac8ba089333c4c5e383fb074e32cc131427f89fa3294134846c83033a146d2868908c210d40c040a58b1a109c14c828705f209fc05243f787d609842b58565010a38e44e643e7965a0f9c579410d811229b4027806f07ea383431283a7089a043423984fd045616cc28c85ed1c6232fc6b586a90cee062c7158773192e18f437643e798ba296a153c0650086022465a83f7093214bc116820d17420a9c1f3410397c6040a252ca6d00de013c70681099eda0422251c50b0d35128629187dc830b2c4c5028b36805f06140174305833e0c1224fc089073912666ab8cb51d8a14bc1fb8ddb1cc20b0c2a88840891f022c2478ebe892b324c664448f9e760d445f28f2888ff04c422f85a1086607f223cc07312c911c624981fc854f36847178c9282f3152c66b8de308e504de056801702f1003e2468187054d002e17c81af001e1c446c6800b001204dc14044699ada0cda233c47d0f25118e14c8b3e864b0a2c192427d84fa02921cec2b90739115e2c782891b0910ee1658ecc86030dec180439d887627f465f8459073a3312224c49b110228d221ecce107d1107e3ad8473092a051a181c65b083d0c06181865b060110ee228843c88732d540ac8aea8557124c155443788fa3dba0acc28702b110b62a18a0e883f19740fe402f856e00bc5f6861519623a7c166441b9aea104e3818e3e882320a42068bd881af035c17840eb9a3a307c075440f9c2232f21f1c1710cd6330c0998709081a3bf21b5c36b00390d461f183a706a110262d783ce82ff05fc10943fd8a46046a1e9c12107a50f866758e1a81531c6405443df9afa02521eac16516250f4e0c8821687872bcc50f811515490b460c5848d1b46130434182d08783148c1e143b7886e10e40a443b58e061c2477f8bd50b4a39b21d9c06b176e33847708cc88763355423b410f983a043c51943a189de37720b9c44702e634021cecc750a9904260988108872b2c1c602823e87271a6428e853d079d0e461428f868717109c6ac4389958e1abc32b81fc870f0ff45d9436395b62122138c61704e20d8a180c347060202340fe437d8c6e33ea190c47f0641078e0aa81e286f3107c76b41f3811208442f285d703e631ca1bbc08b0965075604681d486eb382427342719a122f14138801c84db0bc406c826c84f30ba413c43738b7e206216cc38318e5037617880dd05b10dc61788de086df268c39389a486d712f46288e4886d32a8457f4367891e28621b2cc9b1e023d0436689d086c73084638801c86c30fcc5e7435f92f22614361898886a3324c01a40e19d1603847a189ba869f26544cb899286970e140594315807e3aaa187c30f06290c8e5498986862b2d5c189cf011d150c3e4d589af06260c8c4d44231861e27dc1188a09062a282a187c387061e27da1a3c65d0605)) (q (ReplayFast.packedGroup 6 0x30207cca1f165e016407c410b95e600e403681eb089a39fc2908acf19560a242c7810b0b5608543ec8a8b1dd1042e03681eb089a2b3c2008e7f00aa042c78980650eb62e7c00c814682172cbc07c805d164503e67258aa480271c3c01b80591976042c3a78013075e0eb40dc8317050103ae50b831f144901ee512807b143900e62d1806d00aa00e424d80eb14b602241468cb7072606345898905159903ae01c8a5b0b1e01b429a8b3115e603ac50f80f9165e04340ea849f1bf62b340f18b22821b287c57980890936168c0368129154a0f0c5568acd1c460e4c4b98b1281f310dc1a187a9154a1d746fd8b1281d714d402a8e7f080207ac0758733021e1794713822d07ee0afa01cc03914b6023662e8b2c807301b401c808d021a0fac1fa840115e62cb450f80f9154a2c8c24381a0821b10ac046c03909fa2cb201cc0f900da02341f58401007103e652d8bfb165900e65528b2f15e600e450f408d80da01541e683cb0a5e296c5968089093101b60018b18805b2cbc6f48acc80070394001803f0bc62cc42c782891dd61c2c3ce8bda800701b4016800314b62bcc0468acd143e01b42f18b3117ba1e143be8dfb0e9a2eb407c8b12811b000c52d806d014202345968a1f15e6163c08681d5165d000e0018a5b01d7107c075410d884a3a9412b4003963203945918003021a0a243dd81dc821b0fb40ee40e58bbe2cca003c3eb07de0fb450f80071661000e0368003005b063c52d4007808a0594666400381ca00b40868007044a055402e842100da05b45b28add035e000c6c68b5f0e223d2c396874b02ba2d0a0b6c03f1a660b72003c10d005a03945918af3000e1b440b68b5f00062b720b6c03f1a6a34cc2f18ae6800f001c0d782ab15b90436016825d16662bcc59180e5014201b4046802d092604340cd8b4305162d0c07280a100da02345af802d092602f4719870b0e121dbc39f816d032d0436050806d011a01b4249803f033601742108b1302d20a2c0868d310e1606b43b78cf505ee0cd40de8673065e07bc20841bd8bca2e120cdcbed035a0a2413f402d833605540cd80e5005a06f40508a7f17a21c44382833d1bee0b762ef8ae8805b066c072806d0142023401682258bbe2de2016c33d007e177c02e8421171200b45c1408d811a0894246859703f9066e57980a1033629fc0728007037b06f45ad400788422f4438887051762001c56e419b83362bca13fc3df17a205ac3888d1716bd066e072806d0b460284112819b162605a414580950e061c243878bd5165e06d43ae8bd116e5066e03685a301420894072819b164605ac1d5842104fe11ec1448d7505b909fe02e84210b46023c5f681ad07be34c401f8f5a83372d7c5bf827f16e503961da80e502ab177c58540e587a201b45fd83b7076a01b45998b23165a2b340cd848102aa039458943d1876a10321dbc3b5076e01b412e81d514f10ed6579806d076e296c0ea8bfb16322c8c5968acd0752108402e83b4876f0f4422783b700da02845998af316462cb4002819b159a078e0f18b12889f0f44206c5df14f10f465918b1914b60edc02e842115e62cbc5968d370b1e0f0638c8256876f2fec03643b58b1e12ca19ec5df16c90cd60b48f14865b313c206844e864f108402e8c5881cb06bc21085e5066a039459b42578752332a0e5c47d084a35d475e8b1280db177c03641bd96ea1fa457041a18e623c5a036c06d1631065e2f28b6880db2ccc55281a10bc601b412b8b3080db178c03681a100e20c9c0cb81cb0a46296c0de85e5159a2cdc240815b0cd60cb20e5c44714ee387c0de85e507d62b9c5c98d010902056c3358dce832f141452d8089165a065c0e543278bc606845988bdd07e61e1c3808f1715e50a7e579871d1599095e7778bdc80db2a940368b2e820f0fcc6b4406d80da06842f18b2d088e179401d8b31166e0fcc083406d954a06840368257053e2eac597429f8a16178c14f8da5087e2cc414483c0853f055c56983f31a51095e03681a100b2095c2f18b3d15ee0fcc6824257834201b402c8e4b0bc62be41f983b680db068412b8aa5165e296c5918c5d007602845798e77053e1c441f9872d166234f4566818b00d9095e0d08aa5165e0f44038825700760fbc14f8af2863f3d9440442ab867a32ca0d0c1a1143d095e63285e3080906860d08b188267163c144813283432a940d082ab064e2c8c5998257076a2cb418f81dc876b2bcc632833d87d61eb212bc25707522cb46a88b2f02e20cf212bc03f04ae05340ab848d15e63be433084d8867b347c6e1847d07690c9e1558b2303422ccc0b182579a6a07762f18b3083432a9459982ab14b6178c0d081dd165a010c5988b2315e60fb44d8828d064e2b320eec7330506348c0a68b2d088e179459b866b1ae21ebc3ce8c128343068452d8c0115e5068605081e514b6348c3998e190342095c0ee8a7f03ca179471a82ad13190aae50f8b19067a11bc5998ddf1b762a9459882ab165911be599833d1b762a945988af30a4637921c3c5e5145d0cf650f833d0936296c0e180ea867b296c59681c3083d0ae61448c5a85570a247ae420988de0e1a0e5c4870556084470041c38086348c19e82091b990636269818d03f9041e33584a6803714140468d970386124c63f82b903963c6c268801b0212041a271c5f71df5) (q (ReplayFast.packedGroup 6 0x6dc2428af31e1a2c8c14c80a90475006e0038acd00320ee40018b350122006c0178f0d1c3e2c8c2f383eb03ce2cc2017c3b900062cd42138af31bee06bc381870f014d001e00c83b900062cd4048800709263ccc3e08b13050600ba003c0190772000c59a8091008a00fc597803d164601740318af3199a1fb400381c1087e0efc3be87891d1238f45984063965e00f4591805d00320ee40018b35003634dc389878d1d1201862f38b30807b00641dc8003166a024400d803f1e1a2bcc0698061165900a601480c3092e0c4200dc0190772000c0b28b348033006c031806d00322f8c5c580130bbe2e2200cc03d0036018c00c406d80da2d9a00ccb2f16322a945798b350032004c29b8b3280c7006c01e8063165e2c645528af3159e00645968537099a2cca031c095003700f42638b19154a100473f81eb159e148421f8b2d003611f426e8bbb1646399c08e806301d629a459940eb81ca2cd401e8aa51dba1f447098155166e2c4c287839b07a5021e55f8013157901d650f810b00ca03ac03280870216024401b8059084e00f4099810f1952202c73283eb00022e3c5bc8d6f0816150c03a413382160194043810f00ca042c2e18535096e00045c18b8f08ce2de2085c5e7010e042c58c4075864e1e440da87010e3201d2085c0f300ca2cc41f581e70219021e0328b2f010e2cb42138595078233da075c0011711021e5978087035a06dc04888991599024601e8aa4810f01940488b1306c60a0c2e180870e2205943478b050bce3912048cf3300cb039459a40619b3603ac381403d82de058c01e8425036a09ec01e80e502de01940a38a2c807b019450f810b007a024401e805902de018468283eb07e632cc5c34061821603940998b66807b00f41fc80e502de04540ae87030e1e0184659836c80c3042c0308065018e04a422e8d5112d50576404816e821705740b6810b0a6a2e1a0b6c15d01ca00f42ac84b68217042c02c8e4b02dd057601e83f519660572099c13302dd0576072803d018e01ba085c0e500ca28b40b68d770079020e11785a080cb020c0ae80651669020e032803d07f603cc0854065807a031c03081650bce05bc03285c3008e00641314065978e0fec2f385c3008e01940418f5100320d42041c5990a362e847888082807b00f40b7c06115e505b60008a2a81d71e64387842701d505562c6828b179104ce14c8132807b03940aa803d166a2c8c59687671b3505960008b3281cb004c0724155807a05540b2859705fa2c8c6998acc82cb05540aec013166505560ae801902aa2cd458c800116660bcc67d415d964601747258b2e82ab2024381870f16460ee40018bb51669051e40487030e1e0a646bf4133884e30cc3fd40eb89e611f40da84370b8a35fa03bc3a916010186030800101d6018603b8b2d00c2370c381870f1666177c67b8b3481831204572409196322cb46cc8b3080ef01dc63240878ffa1d3c2138b8a80ef021c03b83ff01822e3c0098001172101de03b80c100da2d940008b66810f10a403b80c100c2021c5998013007a2cb459a81710121021e2ac80c1010e055c0b78e8516662c4c0098ec8810f030404380eb1665021e06083eb00c204cc1fa808700022de2099c0770182043e0008b648123024438187891ade2c64086c3f5164501de06083eb00c20ee4001810d0a16043c03b8d2d1681043e1dc8003166a043459883eb07f22ccc59181bb01e211ec776410d87d6340c596410b80da2cd2060c0c10bbe2cd2081c5df172103061f580c107ea0ffc59881e7164503062f38061163201dc5984061943e03040308a69163103e66d486ec8183030400980f9166903060308a2b16ca100406040f99666018450f858d0b8600f407c8c651632040c04a8b2d164639c40b8841281f3100458c40eb80262cd2060cc6517062d945f181eb08562e2421f83a0812b2c645f18b2e80c3287c04a80eb080617ac06083b90752031c5998b370b1a03dc589804704e601847b08145159a25fc5978cb3165a354414483e281d703045988b330a4603ac5918ddf05722cb2075c4b91d1d03061dc800301822cb42f38b3101f217a470f8b3701d62cba07cc3eb07f634041f08b2281d72cc419583ed04122c8a060c3b9018e377c28585e7018203e40c080ea81f3121c6598e4707d63aec1b980a281d72c8c02e8b31165e2b34744872f1a21030628583b900061a3c74881991d6a164c2f484c102ae18dc20b838906462cda04ac3b900062cd203dc3ed065500e619f8e3b034500b62d18a071e422e1200dc0eb15e5004e01c807b005a030403682890b1e004c00d80f9144e0c641c38095174e334a009ca1f0b1e0a24424870b0e9a1e7460a8703165e004c59640c1805a01ec01c806d09ba39fc5f185210512163c59785ab0fa22c8c7388b2c805b01b403d84a300aa00e404785a30512163c285802d090e287c424870b0f3a102460a8661071a066414a8819190d00b650f828910921c2c381879d0e1e30543308e850059004e41486670ce2004a03dc07b018200e450f80f9806e2cb426a83ce818301ec0368e7f0a5e2bcc01c806d03d610fc06080eb00320832075cb2d1abe2cba060c5e5165a2a940998b3680f72bcc01c810b00da0a242c780c11cca0c1c3ff807b0a42361a060c03900da03e427e8cb3090e0fac1fa80eb0786) (ReplayFast.packedGroup 6 0x502075c00100d603ac79d41419d3a000209fcb151e5a298a09ec1d708e904ee000813b0926174404b413b9e56000209bcb0b0512293a002c08b0bf6001201ec08b000200f427e801901ca1684002811902f234fc35582a4807f0004142803e8117022c000413387f6287a08fc489097d047630b863c823317f42fa8460821f0fcc01b8d9b02d6346a085cf3d04522f9a081c103037e05ec09b8800821306fc0bf41038232371c0df8ec281f717cc09d40f989fa17ac07240f386060c2204bc08b03f900fe01f8097027a1c2c38182970e9a2eb426f8c7281e32edc24a806481d7022c23885d91e510306060800081cb121c0018019000a039423a82c90d61039665985ed07f205e2060c0c106e9033601d83ef19d903060668e0903ae24343db8e9703923dd406082a0819b365428381c909d61aac0608e211d2d030e174838f046103062f28374816f013404583b2815710546e381bf004631cc0a5837b1e35020e04580a30979013e0458453089a013c12080830a3d02a671d81d31b4e0dfc6398f750541029e2f58020814b0b2c033830c8143074c71d8189060231ca04fc6b103b20b6204ac3ef1a05006e17c801a8127009460d839f04ee323c1a28d3881230504084408987ea01ac02a848f169500860cc850b0bda3b2412384ff0732122c215802101f2084a043c41d08462caa010c1990042085c5f58e391bcd020e0128221061901de6b680ab066e0c3409f8255006901d61c180b280df11a45f3406d9b520b6435b406580d610f2031c30d00ce077c5394007845e1bb432b800680bb1a3429940118022353202cc70d1d51013e312852a807b022c115401b8b1e3214240867a802717dc17882bb01890036011801701d100060008a8480170fe46e54003803607f2000c003165a01940068e310016004c04a8b13165e13f401e8a1f000201640ea80a515990006006800300020194044806300262cbc04a85a304fa2b345528b1907ce079450f829f1ab60e2c21f83bb0e2234fc0ed86611ded004e006804f00062cb403684c7012a004c050818f012203ec59a8e77159a018c38c848500ba2c62036c04f00062cb4006819d1a46287a031c5350015017603b8094809f013c02e800d00ca17ac005405d800600041f381b500ba013c0068aa5084a2cdc27a80631a46287c1e181f91c620f52031c09500c6109455280650b1a0ea475b804f001a062c566406380ca013c006800b0a6a2c6202ec00d18ba013e0018b2c805f16342a183390b91002e00180010142002c1f3402788c608bc09d401b8436002427240198bf6124400480cd09c9002624880078caa07f2002c5fd0b420912001c00d013a001c0018b3300262b340048b348007000c58c800501ca14d4598849b00de2cd45918019098603ca00cc49b00de2c8c59a85351662006c59940059c520032001c00d1c4638a400283b909361174050800305460ea4003800d01122cd45998d5116260a640e58673165e280c0178470800b02841dc8003001a0a8c00381e509360a44002873308ba04a459a8d51143e0e4404940078032001c0138b0b0bce2c22013c04f0a6a00340038083004e2ba4016c04d196d009e003802d01062d941d4800d031e126c0138abd08ba109c2e180a10902056c05b82991af612845a9404f801a001c00c82ae805b001c00c802d02062e3a016c5e3001a001c04e8b94800f0064006801315e601745c8802d090211f45758007171500b60068013005a28b471385a3001a063c043801316aa018c02783ff196e387c575811f1715018e2d1800d031e021c0098b550ce6126c036845d088e05dc4e1402d8b4600340c780870026126c3998d23136217ac2018283029a06545758b99005a387c2568b8b13b601b202ec427001a2bcc020ce271626013465b81591599006604a809f15e60174210800d003201d402083eb07e2387c0538a2316c2348c0a6819500c62d0a053c00d0842006403a804107d6387c2c6804f12be0f3465b82830a42354c3e88edd1ce2030203ac00d002601b402789b3196e10e2020c00d00ba32643c581db008219cc03a8b128083163453e85ac803300340c7805d0842004c2d183ed0032021c0538d2313620654575804116a9029e00980c3145900661f680191d11027e04a8013001a029c579818f01522dec55a8b5b0b1a148c20787810ce60a0c04f8b4c815300340c781c301522c64061c00d031e004c29183f300762cd45528c3902e60a0c589809f832a027a054c013001a28b45118a170b1a148c53e8780814f02540098559001a126c0538b0301221292053c00d009e004c2ac849b031e32dc14684a516f62b845a6842702b102560418b328123063c5794083813a003203ace270019018e2a1847d0b1a19cc76e80f10f521e2c3ed84ab19160f7201ec403085500360008a5a801300240068427007a0026240858d084e12cc58080090e6a3c2201ec0111a7500be2fc808280370a640a98bb480330ef43c5400782fa37541674001803200dc000806519ee1c443828091000e39ac596400780022cb400c806519ee1c44382800700ea36745798d97159900060008019800e287a000c0190e221c140038075000201940488f4b1c8e1f047a4814d194a115458c401999ee0192000cb3300020192003c0190772000c0488b35000e2b3400d8b2f0fd2)))) (q (q (ReplayFast.packedGroup 6 0x2033c067000102be04581fc815b022c06a40a9811607d202fc05f000100d60458034814b31cc00040a1815a000204bcbe70001024e0df8000812307140004087838e0002035c06b0001010602c8b2e803714d400d809d1666000404885cb0126179400d8bc101822cb459780870081024e04880c1000a006c4af8ccf029a0a0c5e0809d0a422cdc5968b2f0e2e2cca00dc049143e006c52d40918092287c00d813b14a9018e000813d07610126200804880ab0564509404f800201541fa80911be9006e00d801f8a6a2cc200dc01b006e0014579804f166a14ec00f404f800a14842ef84571665007e0008d6f0f1e1f840608165166606fc6c88a8c8037007c00d8b30803f000400283ff0ade3cec591401b800215642e58b22800b00142148b4a800f15540004005803610ac1fa80050bd2007c0038b36803f022c00083890032027a003c08b0002001421583ff00360fd42aa89fb009e17a41be80551cfe001c05080dd00ae007c2df8069062618d40494057812e0002003c01b000a01b42f4842b07fe0df402a8e7f0e7200c402b838f012636f42df8312800b000400d842b07fe17b402a89fb000a001c03680631806028415b80a5014e01a464782cd068a0d4c76086ed070a31ca053c0010116042a052c0dd086a12d406240a1800208fc69c821d0619018e00082c3056234e41864007800200144fd805508560ffc00d83f50aaa001c036806301360a5404bca37191e0c32031c00100c63cf44f58d3880db029400040638002022c16680691eea097c0828228800f000400289fb00aa006c21583ff0bda0fd42aa8e7f05860b0418680251a72323c0958395025e18a414a8ccf185a1bb400380e318ba0282003c001012e3b3c2194005811627ec02a801b08560ffc2f683f51cfe03d439c8c0500620e3c13b82e9000a015c6de8295000e000466789fb003610ac1ff85ed1cfe1e9c376806d0182028202bc0010062006c1864031800201a41278be6800b00040458e27085603d4602873904c217b41f58a1f05860ba417182ef05420c34639802300ae36f414180a700c602a400280f300623b241ab80e71c1500c604586ed06b61a74270814d03fa162c0188b3114f60de453840638002022c03184b519123db4098847f0d6e188437640a78182029c10b82b306ae04c4783401b8116000473f80cb01b6178c00d80b1053a179405785df016604244a280f50faa0e3c13b805513f6119417481bf042e04141bb80f301860acc0988cad03fa17445f38dbd0b6205b2061c08b05d209a414a831301862d5a084c0010116036c05885df003601544fd880102122bf472e829518d20ad41708c951b8e3b9410b849903510426000808b00aa02c42f280db0bc6117c4fd85df053a032c40082b1072e08fc69c810905ea087c0568be701e607fc24c85d106b6138c11341379342263c4d18569166104be02a8c1a82530b0c16383a48163022c000801b01b6178c0658e7f0bca177c0588129198211647b5846300ea04dc080812f02d904de045800100ea177c660845908c63dac0aa8261166e0c4c5298635074a0b84734813706de38d41b84155966e00041898279069d01d60458001069601d463941298bc6179422f80011cfe287c2f185cb072204a405880af13f63db42a980df966225c44b6855b12dd02c64fd8e7f143e006c3ff839101be02c4065843f143e055452a8a4b147a1cac53a415582522a2c4b240df811602c406d848d093a12fa058c9fb06ee000200dc0011bfe333c1bb8001199e036c2f2895f003638d40a68dff087e032c5368bf701be07cc04e81cf06262e345cb8b7d170a2c3c1d5841d1ac5006e0458001199e05346ff8bf701b6179406f81f312be0a0c04e80cb02fa2f044d9818f072627cc65680b104020c4c5ab8b9715da006c5c2413b9c4e028206dc5e501b5039e3ea838f1bc1036e00080cb08520f341e4801700a62f9c2e88097096204c42888dc71959032e29a80db0276032c02984290799032e28189fb09fa01545a583f50195036e4fd808b0bca321c000808b16960f1c1fa85e30276030431b80cb08b2036c04e809b12be37ec23180e71c6a07cc0c6830e81b739fc060815518be04bc1d180db0276178c5a583f5078e032c0b78e35068a0dc20b7c13b0bc62d2c1fa83c7019603040aa83a301b63a320aac08b000204ec2f18b4b07ea0f1c06584590c6e05542ef846314b6291418982110bae1ab40f88c7282ab39fc21f8a5b143e2cdc01b813b01821b447a4870917aa2cb4045813b01822bcc27b8d711c0a0ca423d87a515a9036e000808b1cfe04ec2f18b4b07ea0f1c065845908a218dc119815501b6177c126846304ee0ba41a385ff1d9e2fcc0b6c313166d055600080c11cfe178c07a87790e722d2c1fa8233068e17fc7678253071e00340008c1917cd032e31b80c1019e3db44ec81a31662032c6268983130a156c4c040cb8116275c06e80ca80930004024823481432e743e7809d029a0a0c0b68b3315e62c4c59680010b1e05544128acd01422cba0b6c08b05a606345fd8129159a0f0c4b48b1282cb0fc402d8acd165e362c599415d87ca0002091c1230565000e04584fd090e000a0acc2ff0d8628320aac2870035054e04586b70caa0b7a02cc03700b1052e4bd847912e9033e5ce80010182028406741478276) (q (ReplayFast.packedGroup 6 0x18f4008802b181e364c23980c10722037a015c05100ae08fc15b8294802b041416180b300ca07a4035813101aa31ec036803707722e7402680b70282036c06180f101f6036417880118a3214fa004c009013d001e00a8007009e012c5ef82831bf62c4c7148011165a2c8c5668135166900562f18007009e012c3798dfb031e004403880370772177c20285e5145210ac59b81850d2e0e8c0bf84ef00aa2c1c31b8beb1e8a395c13680ee800f001c52d4011800e013c5fd8a5a800f013c00881e50082004400a85e9166e030403a803700e20ee401584051452177c59a8007164610b4598402b8bce005600a8011006e00ec1d48b23165a2ccc20e847d00022b340af841a802b00440608071006e0ee463284050bce2cbc591801118ca038c2858037011e00ec03883b9159a2ccc20284850bd6178c2c3857b166a3b743be8dd1032605dc262872500ba1a4a008cb23002a126c01b801107de016c579802f159a05446fb880f1a4e1c0c3838611175a1e240158243049600fc16d811308d637041eb83db080e09243eb87c70f9a1e7c3b1844b036210bc09c402f802a004406982fd0b1602f40c3810b093600dc01d805116662cbc67e805b07de00ec1d48cd10416315437d8789005d00565918011002a2cb401b8b2307de014c589817517de203c69387070056092c579811300920262029cb2315e600dc1f78d9d02d61c1c693802b0a42090c13082bc802b2cb4579805b006e0fbc01d83a91b3a05ac38187070e12203c69387890f3200ac5ea8441088a090c12582db0226014c20e84f3021e39c46a78baf0a2a169432285f104923b5410c87970ec61a8400a81b30171014e01b8d9d0e0e00ac125824307de05ac693880f087e2cbc1308d9d0e122f54385876f022214840b58b331bda0aa415b8b13051219cc198833305ee07dc09782fb1599013e0088aa4809305ac6ce870917aa0c84381878900b60fbc16b877b175e0f5c2898bc2807f2eb4308841d1ace3a841eb85150c961e82017c61100b610741ec83d70e36144c24187a0802300440178b23007e031c01b8b3901822bd479280cf14b9010659780c115e500fe0178071165e32cc01f8037077210142f38b32807f00bc01b8b2f196601c41dc85a305a203e4202402f964600bc0208b370bd200fc2f585e5009d00fe0088b2d00822cdc02485e9006e0fbc2f580e30bca055c0108b1300a600fc56a40539626055c01b83a905120c9408d831507fa1c0c2928443167e16445694049805e0122027c03714c229947518a62808300bc0208049806e296c7928af2808301040088071006e0ee42028c651659010635c802f083a131c00880370752296c5968f2515e6142c07185e3032e01d42f38acd02ae2cd459980f70b1a2c4c678819913c900be02d803707de00440178af31a4a1bf43968d3d165a0b4c566402f811a004601b802f008200441f78048802301040178037088e00ec5788107022a059c6778b270f521eac2f3871f0bc62ca40688011165501060178b230936031c01b8095195e293c0678af6805f03045978b23009e00b423e80c1006e111c01d83ef00b6107466880cd0efa010416a8dc9166e132c26485e90bca31f456a85eb15ae00bc569404f806e2c8c04a8a5a809300dc680878317aa3acc5794041806e031c1d4844902b62b2c568809d083a11f46ba8ad4806f001458c403383d2019200fc19f0d0e11b200dc1590339001600d800514b5006e00d81e5009204ea002c01f006611545968049003600cc21f8a1f00b22cbc00d8049003e00cc22a80050a7600dc3818bad0c4a114402983c5008201ac6c085ff027a14d4075818d09220e9c3de80af0832039c05a81ad1c2a2b32020c01f006611542288005078a10fc00d8049143e14d4027853b006e1c0c3c48b31165a35bc02084bb02f22cd2027c01f006611542288005078a10fc29a801b0092287c59284bb008214ec0bc82a68067007c02983cb021a006c0248a1f0a6a001429080330a7600dc38587030e121e743c48bd516622cb45998d6f02d60cb41e78b348067001429d852f0a7a012450f801f0036023c290818b177a2c4c05781690b1604fc7a4870b0f3a16ac599401f954a013c00f801b02c6001429d85210fa62ca200fc049143e007c019801a809f14d40278088806f287c01b8d9b1dd62cea05dc023017605ea045c48705cd0006081800080ef0004045807680df01bc000406580ca00020d0c08b0605027e04f80008017002c000419d861a0002078c08b01e200020cdce99000102ae05580008113022400040b7816e00020b0c08b02c1020e041800081cb022c07240f9811603e200cc08b003100260458008804f022c01341978762000201cc03900010656045822a831b022c1ce418b81160c120c4c08b07110606670800082ff07cc000417d900200020bdc337000105e6119800082ef022c13a4173811609aa0b8c635000105be045826682db022c12c41659b8e00020acc2650001028e04580a282ab11dc000414d9eea0002080c101000104f679d800082633cf4000412f9e460002095c1d70001042e437800082130a6c0004105976e000207ac1cd000103ce547800081cf1fd400040e39d36000206ec1d10001036e0458df881ab36d400040cb811608ba061c08b045102ce3f1800081632b14000406980d2) (ReplayFast.packedGroup 6 0x16e001800508ba35444be40558006001422e86b900560d5c1a980550a2202c4552814f12ee25e44c486dd0d86261202ac003000a3544001800508ba27144db86c5138100ae00186b900561444024c049137e26f435e89b8809301244e986cb1395012635f86c5139100ae001801f0162053c4c489790d7e261a009c01b0d7238d40b883a3005e3abc1a682ed05d600fc009802b00923782020c293005900ae001800508ba1ae4288832314a60944734836901522a8a009c0030d72006c01f802f05da0e8c1a68e3501622e9400980cf029d004e00186b9003638d4015802f05d602c40b88eaf18be001400940398d72175c0c4401b8082269c00d89990d7e1b1436189a5133e268c62386dd085200e200dc041134e006c35c802f00560bac176803913461b04214899e80831ae401fc00900e900e64b3898f133601cc03f400980121ab40b985d709c2029200dc6b90182006c03a89a68037000c00080c1000a1a7401f899f003600e45b585e30d3e2dba01fc00300020304002803f13461b0c4cc820702aa262c4ce84cf16c100fe35c8d091cae3d1400e403980060004060800509e22d8200fc003018200e200dc99f134e1b0436286bd134626640f689a4802b02e41ae40038016000c008c021006d003e5f58e570065000e00180530262026402c85e3033a31ec03f808d1e21000e02981310132004408080030856021400a805b001e0674037801984aa0c7478840118022000e28484fd00a604c40508099000610a402085ed0ba20bf2008c09900a604c4050800308560214007819700ee004402380b70066005463d4011809e267c4ce89a709922cba007c003009e00b40ca80190ba2027c63d801f0b42028c14a8519026d001e023805e8007000c00385e7002200fa001c00300aa00da001c0030bce0212001c0530bbe003c34785e9013204c40ce800318f63c6417e8e7d061610a4788807e801f018424680530036003c01880b280c3014c2f480038bbe028403780610005010678e80470081018626d808b00c610c4041404d80d2014c6de8c8f05c6020200ac015000a078407980990ba2065417e817a805f05c41d2402b82e200ba010c02100160132010c0550002319400580590042001401540558016014c09880990bbe31ec000850b0bbe002c02980a101220264071819d04aa011c019803500aa07fc672811e800301940058001008e014c0b285df013204c463d809f014202440b6803300aa0c6c01ec5b3015d00065968001007a03040308b89157a00b423e8a5b00d602840b281ad15d2013c3df406b80d6014c04a8b7880c3000404e8a5b00da0594029806107e6340c552406d80da179c005808480db000400585e900a602840d6807b158201b4576407b80a602840d6805d1662027452d8aa5018201b4572807b15c101b663e874909510006028800100ca177c03680a7056e0644390828f1b7a04c43ca40a78bbe01b40568131012e027c63d80a701ae002c01940ad8016014a032cb33007b019401e8b3080cb168c29180ad0b460192056c02d14b6013c1b0804d809a05f2054c9ad019225aa04dc5b9015d01f6018808080cb01b400580530132011c0268165026231ec019816d00aa0c6c0628d93015d00ae0168295018203cc04b8131033a31ec10e802b03c2011c019808f04720154313402b812e067412d80a100da0194798802a80f331ec00e404d808e013203bc5d702a5013603e805e807731ec01d404380ee042201ec00b00b900b60028e27005a2fec06e8c5d009a1f3c00580530132028409880b703be065465985d1026600f2016c00b00a6026402180a10262026c5ef80b7005a033c03b8109033a31ec12a80ad006501de03c805f80be00ca016c0530142010c5ef80b7013600b40c7818302f500b602980a100862f7c71380b7013604c404c8077005a07fc0198c7b0152174418d80ae80ef026402980a1034a01dc0a180bb8ba202ba027c2830f9e296c1448b32803f065427e80050032013c2d08687003e046469f40b98342066a05bc0ff02de088c01940b58062067200ac01501a902ce78880470065028e08e8c031a7d004e02880ed01d220843128012813f0b0c16082a080bb011c02e8059007502660298096811f31ec02b408d80a601140508097011300ec1c08040810b04cc0ae407180e204b2040c07104ed01060208a1e807700ec50f40338066287a03fc085143d01f60938a1e80f3049450f405f84de287a02ec273143d016e03c8a1e80b3100c50f40558242287a021c043143d01160228a1e808f011c50f405380be287a027c4fd01c900e601c81aa809302f405d400980120622020c05f00fd00ee02f80808067017c03e402f85d20e92015c06b005500562e8802e8017001c00580b30bbe00cc003800b007600fc2f48b370bbe179c0ae83eb016606b4035813101aa006c06d817318f60b0c10e85b70b6616d411e863f192a0074028831301fa045c0a48014807f177c035813101aa00dc1dc803f0146036c0328c7b0b6e16cc1b5403f806602ca01dc00b000e179c008c42902b9002e003806b00221f9400540118022001c06a85d1000e0044017c0d5016601ac2ea802b87d207a406d4015965a00dc5528c7d159900460038015020a087416180b300ca07a4035813101aa31ec036818100e200dc1dc80db01f6))) (q (ReplayFast.packedGroup 5 0x262000c001166d000e00186d0800f17940298131033a31ec00c8032800b296c04e802c8003000c00380090506001435c87cf001a005c000804f0bbe17042f3803f0b3602ac026800f012e02840988031011e00740238051184227bc0098014802f006c00f8017012e001c00486b9009e177c01f809f005e038200fc00d00120a0c02785df0bce015c018800e8037003400482830d72395c7814015800e0c4c2148203040a052a009c0030142001c002800102ca081c10089ef064500360048283000e1ae402785df0a7214c401f800d002e08dc04b80a1033a027c009812912b608040b2801480271ae431c8012801b002402785df001a02b40ce4013800e0382006c0030012013c296853900d2087401a8029001a053421d83670079001e004800705061f3c52d400f8bbe01340ce4007801600dc009800f15e6198435c84f702d63a0c0b58053014206b439f8bd51d5a12bc21f8447000e04440fd82ad159a341c552400780a602840238033000e00c407a8acc8027000c596400f8d720024007801302ca024c0118069014a013c0a285df0541004e004804f0b76000c00482830d7229f4007804f0026025c05081310036024400080c100be00142ef8271011e027c63d804700a201c400e89ef188a277c214814a80370d542ef85bb00f1004e35c800914fa003c027867d0182017c141801f0036004c1aa85bb1b79006e0298025002e008c6e98a470246006a00fc05306920e5c6de8c8d003714c403e40138006001400089ef00120a0c35c8013010e0c241ac8d0906bd004e0298067014a083c5e6807105ca0d62007c00305061a5c0658c231876177c00e8dbd016900260018009001b000401b40098006006c35c8013001a010461e8003004e033c35c8009003e012c00586b900a6026400780a100aa00ea00fc0410d72007a013c00300821ae42888075003f009c024400d8026006c35c800d003e009c00580030d72144401c802b001e0c4a013c0031879007e0018147034e002c02d8099008a009c05f801f00a604c404c829518f605840198c5701ad009e030801f8bbe0a52006c0130036007c006800b0d72002404c812b004e011402140558626135c05d40278d72003c022802700760c4a007c045001e0164046403b80a604c404c84290075009e02980a10d72015426b809b0006009c05740558d7216fc2f680590855003600f805500061ae4288800506ca012430b89131a122f141ab8341058a03b4006817b1eaa116a030c053008a00d412a819c80ab1ae403a40398072026200fc0550d72018400f807480c3015435c807500b7000c058814f00b5017e727833b0149) (q (ReplayFast.packedGroup 1 0x440008047000d000e005805d001e2cc4599800f009e0014004800b001a011c01b80210a46000c08d83eb0111003e2f48000801b02b405040098016) (ReplayFast.packedGroup 0 0x180090016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20396 : (runProg 6 (evenMask 217) (s20396,get4 s20396 0) p20396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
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
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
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
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h44 h72 h82 h85 h88 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u89 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u59 := (R (R (R (R Z6467 u24 24) u44 44) u88 88) u108 108)
  have u123 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z806,Z5462,Z806,Z806⟩,(R u104 Z1857 104),Z2946⟩,⟨⟨(R Z190 u72 72),Z4168,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z7075 u44 44) u108 108),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u37 Z2285 37),Z3195⟩,⟨⟨(R u91 Z546 91),Z4520,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1494 u85 85) u89 89),Z7447,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2465,Z3359⟩,⟨⟨Z701,(R (R Z4762 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1596 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2688,Z3635⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3998 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z872 65),(R (R Z6825 u24 24) u88 88),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u37 Z1971 37),(R u121 Z2978 121)⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R (R Z1196 u85 85) u88 88),(R (R Z7195 u44 44) u108 108),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,Z2342,Z3231⟩,⟨⟨Z602,Z4580,Z602,Z602⟩,⟨Z1512,(R (R Z7650 u24 24) u88 88),Z1512,Z1512⟩,Z2541,Z3417⟩,⟨⟨Z717,(R (R Z4807 u8 8) u72 72),Z717,Z717⟩,Z1655,(R Z2748 u85 85),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4030 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z934 82),Z6913,(R u82 Z934 82),(R u82 Z934 82)⟩,Z2122,Z3105⟩,⟨⟨(R u65 Z443 65),Z4352,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R (R Z7277 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2379 u102 102),Z3270⟩,⟨⟨Z647,Z4652,Z647,Z647⟩,⟨Z1535,(R (R Z7685 u24 24) u88 88),Z1535,Z1535⟩,Z2594,Z3508⟩,⟨⟨Z753,(R (R Z4869 u8 8) u72 72),Z753,Z753⟩,(R Z1735 u38 38),(R Z2804 u102 102),Z3780⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z989,(R (R Z6978 u24 24) u88 88),Z989,Z989⟩,(R Z2167 u108 108),Z3158⟩,⟨⟨Z497,Z4436,Z497,Z497⟩,⟨(R u91 Z1421 91),(R (R Z7363 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2424,(R u120 Z3304 120)⟩,⟨⟨Z681,Z4728,Z681,Z681⟩,⟨(R u27 Z1554 27),(R (R Z7749 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2655,Z3578⟩,⟨⟨Z774,Z5145,Z774,Z774⟩,(R Z1812 u103 103),(R u120 Z2890 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z816,Z5606,Z816,Z816⟩,(R u37 Z1882 37),(R u57 Z2950 57)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4204,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 Z1105 21),(R (R Z7138 u44 44) u108 108),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u101 Z2307 101),Z3201⟩,⟨⟨(R u91 Z555 91),Z4532,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7470 u44 44) u108 108),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u104 Z2475 104),Z3376⟩,⟨⟨Z705,(R (R Z4767 u8 8) u72 72),Z705,Z705⟩,⟨Z1622,(R (R Z7824 u44 44) u108 108),Z1622,Z1622⟩,Z2693,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4006 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z920 82),(R (R Z6865 u44 44) u108 108),(R u82 Z920 82),(R u82 Z920 82)⟩,(R u120 (R u104 Z2054 104) 120),(R u121 Z2982 121)⟩,⟨⟨(R Z326 u5 5),Z4280,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1307,(R (R Z7234 u24 24) u88 88),Z1307,Z1307⟩,(R Z2351 u38 38),Z3240⟩,⟨⟨(R Z613 u108 108),Z4596,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1518,(R (R Z7657 u24 24) u88 88),Z1518,Z1518⟩,(R Z2565 u18 18),Z3439⟩,⟨⟨Z722,(R (R Z4826 u8 8) u72 72),Z722,Z722⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2774 u38 38) u56 56),Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4042 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z945 27),Z6922,(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2138 u44 44),(R u57 Z3118 57)⟩,⟨⟨Z471,Z4372,Z471,Z471⟩,⟨(R u91 Z1388 91),Z7301,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2388,Z3277⟩,⟨⟨Z669,Z4668,Z669,Z669⟩,⟨Z1539,Z7694,Z1539,Z1539⟩,(R Z2619 u59 59),Z3517⟩,⟨⟨Z759,(R (R Z4887 u8 8) u72 72),Z759,Z759⟩,(R Z1759 u102 102),(R Z2827 u56 56),Z3787⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4112,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1015 u18 18) u24 24),Z6986,(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,Z2181,Z3170⟩,⟨⟨Z506,Z4460,Z506,Z506⟩,⟨(R u91 Z1425 91),(R (R Z7380 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R Z2432 u103 103),(R u120 Z3308 120)⟩,⟨⟨Z685,(R (R Z4739 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1565 27),(R (R Z7753 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2662,Z3593⟩,⟨⟨Z780,Z5175,Z780,Z780⟩,(R Z1817 u103 103),(R u120 (R u104 Z2899 104) 120),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3980 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z825 u72 72),Z5786,(R Z825 u72 72),(R Z825 u72 72)⟩,(R u101 Z1898 101),(R u57 Z2954 57)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4220,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u82 Z1140 82),(R (R Z7176 u24 24) u88 88),(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u101 Z2316 101),Z3205⟩,⟨⟨Z565,Z4548,Z565,Z565⟩,⟨Z1503,(R (R Z7633 u24 24) u88 88),Z1503,Z1503⟩,(R Z2484 u108 108),Z3384⟩,⟨⟨Z709,(R (R Z4794 u8 8) u72 72),Z709,Z709⟩,⟨Z1635,(R (R Z7828 u44 44) u108 108),Z1635,Z1635⟩,(R u37 Z2712 37),Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4014 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z925 82),Z6901,(R u82 Z925 82),(R u82 Z925 82)⟩,(R u121 Z2093 121),(R Z3074 u59 59)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4308,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u82 Z1344 82),Z7251,(R u82 Z1344 82),(R u82 Z1344 82)⟩,Z2356,(R Z3259 u123 123)⟩,⟨⟨(R Z617 u108 108),Z4616,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1525,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),Z1525,Z1525⟩,(R u82 Z2580 82),Z3446⟩,⟨⟨Z727,(R (R Z4838 u8 8) u72 72),Z727,Z727⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2779 u38 38) u56 56),Z3749⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4052,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z970 91),Z6935,(R u91 Z970 91),(R u91 Z970 91)⟩,Z2152,(R u121 Z3137 121)⟩,⟨⟨Z481,Z4392,Z481,Z481⟩,⟨(R u27 Z1397 27),(R (R Z7338 u24 24) u88 88),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2404,Z3293⟩,⟨⟨Z673,Z4684,Z673,Z673⟩,⟨Z1543,(R (R Z7713 u44 44) u108 108),Z1543,Z1543⟩,(R Z2642 u123 123),Z3563⟩,⟨⟨Z764,(R (R Z4902 u8 8) u72 72),Z764,Z764⟩,Z1765,(R u120 Z2836 120),Z3810⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨(R u82 Z1030 82),(R (R Z7002 u44 44) u108 108),(R u82 Z1030 82),(R u82 Z1030 82)⟩,(R (R Z2217 u108 108) u123 123),Z3175⟩,⟨⟨Z510,Z4476,Z510,Z510⟩,⟨(R u91 Z1429 91),(R (R Z7425 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2438,Z3322⟩,⟨⟨Z689,(R (R Z4748 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1572 27),Z7759,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2677,Z3613⟩,⟨⟨Z789,Z5184,Z789,Z789⟩,Z1828,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3990 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z6760,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z1903 101),(R u121 Z2974 121)⟩,⟨⟨(R Z294 u72 72),Z4242,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u21 Z1164 21),(R (R Z7181 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2325,Z3209⟩,⟨⟨(R Z589 u44 44),Z4560,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1507,(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),Z1507,Z1507⟩,(R u121 Z2519 121),Z3390⟩,⟨⟨Z713,(R (R Z4802 u8 8) u72 72),Z713,Z713⟩,⟨Z1648,(R (R Z7832 u44 44) u108 108),Z1648,Z1648⟩,(R u101 Z2732 101),Z3666⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4022 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z930 82),Z6907,(R u82 Z930 82),(R u82 Z930 82)⟩,(R u121 Z2106 121),(R Z3100 u123 123)⟩,⟨⟨(R Z429 u25 25),Z4324,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨Z1352,Z7261,Z1352,Z1352⟩,Z2371,Z3264⟩,⟨⟨(R Z640 u5 5),Z4632,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1529,(R (R Z7673 u24 24) u88 88),Z1529,Z1529⟩,(R u82 Z2585 82),Z3465⟩,⟨⟨Z744,(R (R Z4852 u8 8) u72 72),Z744,Z744⟩,Z1712,Z2788,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z979 91),(R (R Z6972 u24 24) u88 88),(R u91 Z979 91),(R u91 Z979 91)⟩,Z2163,(R u121 Z3144 121)⟩,⟨⟨Z491,Z4416,Z491,Z491⟩,⟨(R u27 Z1401 27),Z7343,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2414,(R u120 Z3299 120)⟩,⟨⟨Z677,Z4704,Z677,Z677⟩,⟨Z1547,Z7727,Z1547,Z1547⟩,Z2647,Z3570⟩,⟨⟨Z770,Z5083,Z770,Z770⟩,Z1788,Z2845,Z3817⟩⟩,⟨⟨⟨Z182,Z4148,Z182,Z182⟩,⟨(R u21 Z1044 21),(R (R Z7019 u44 44) u108 108),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R Z2222 u123 123),Z3188⟩,⟨⟨(R u27 Z522 27),Z4504,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1455 21),(R (R Z7430 u24 24) u88 88),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R (R Z2460 u40 40) u44 44),Z3341⟩,⟨⟨Z695,(R (R Z4757 u8 8) u72 72),Z695,Z695⟩,⟨(R u91 Z1586 91),(R (R Z7779 u44 44) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u120 Z2684 120),Z3619⟩,⟨⟨(R Z799 u8 8),Z5432,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u104 Z1850 104),(R u121 Z2939 121),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z5557,Z807,Z807⟩,(R u104 Z1863 104),(R u57 Z2947 57)⟩,⟨⟨Z191,Z4180,Z191,Z191⟩,⟨Z1095,(R (R Z7108 u24 24) u88 88),Z1095,Z1095⟩,(R u37 Z2290 37),Z3196⟩,⟨⟨(R u91 Z548 91),Z4524,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7454 u44 44) u108 108),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u104 Z2469 104),Z3372⟩,⟨⟨Z702,(R (R Z4763 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1597 91),(R (R Z7820 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u120 Z2690 120),Z3637⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4000 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z910 82),(R (R Z6841 u44 44) u108 108),(R u82 Z910 82),(R u82 Z910 82)⟩,(R u37 Z1972 37),(R u121 Z2979 121)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4256,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z7196,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,Z2345,(R Z3232 u59 59)⟩,⟨⟨Z603,Z4584,Z603,Z603⟩,⟨Z1513,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),Z1513,Z1513⟩,Z2553,Z3432⟩,⟨⟨Z719,(R (R Z4810 u8 8) u72 72),Z719,Z719⟩,(R Z1656 u88 88),Z2753,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4032 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z935 82),Z6917,(R u82 Z935 82),(R u82 Z935 82)⟩,Z2126,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z450 65),Z4360,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1380 91),Z7279,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2380 u102 102),Z3271⟩,⟨⟨Z648,Z4656,Z648,Z648⟩,⟨Z1536,(R (R Z7690 u44 44) u108 108),Z1536,Z1536⟩,Z2600,Z3509⟩,⟨⟨Z754,(R (R Z4874 u8 8) u72 72),Z754,Z754⟩,(R Z1737 u38 38),Z2806,Z3783⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1011 u18 18) u24 24),(R (R Z6979 u24 24) u88 88),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,Z2168,Z3160⟩,⟨⟨Z498,Z4440,Z498,Z498⟩,⟨(R u91 Z1422 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2427,(R u120 Z3305 120)⟩,⟨⟨Z682,Z4732,Z682,Z682⟩,⟨(R u27 Z1558 27),(R (R Z7750 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2656,Z3579⟩,⟨⟨Z775,Z5147,Z775,Z775⟩,(R Z1813 u103 103),(R u120 (R u104 Z2891 104) 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3974 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z819,Z5661,Z819,Z819⟩,(R u37 Z1883 37),(R u57 Z2951 57)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4208,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1115,(R (R Z7153 u44 44) u108 108),Z1115,Z1115⟩,(R u101 Z2310 101),Z3202⟩,⟨⟨(R u91 Z557 91),Z4536,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,(R (R Z7471 u44 44) u108 108),Z1500,Z1500⟩,(R u104 Z2476 104),Z3378⟩,⟨⟨Z706,(R (R Z4769 u8 8) u72 72),Z706,Z706⟩,⟨(R Z1627 u24 24),(R (R Z7825 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2700,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4008 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z921 82),(R (R Z6866 u44 44) u108 108),(R u82 Z921 82),(R u82 Z921 82)⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z2998⟩,⟨⟨Z343,Z4288,Z343,Z343⟩,⟨(R (R Z1329 u18 18) u25 25),Z7238,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,(R Z2353 u38 38),Z3247⟩,⟨⟨(R Z614 u108 108),Z4600,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1519,(R (R Z7658 u24 24) u88 88),Z1519,Z1519⟩,Z2573,Z3441⟩,⟨⟨Z723,(R (R Z4827 u8 8) u72 72),Z723,Z723⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2776 u38 38) u56 56),Z3745⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4044 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z954 27),(R (R Z6925 u44 44) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2140 u44 44),(R u57 Z3123 57)⟩,⟨⟨Z472,Z4380,Z472,Z472⟩,⟨(R u91 Z1390 91),(R (R Z7334 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2389,Z3280⟩,⟨⟨Z670,Z4670,Z670,Z670⟩,⟨Z1540,Z7696,Z1540,Z1540⟩,Z2626,Z3519⟩,⟨⟨Z760,(R (R Z4888 u8 8) u72 72),Z760,Z760⟩,(R Z1760 u102 102),(R Z2829 u56 56),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1018 82),(R (R Z6994 u44 44) u108 108),(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R (R Z2193 u44 44) u59 59),Z3172⟩,⟨⟨Z507,Z4464,Z507,Z507⟩,⟨(R u91 Z1426 91),(R (R Z7381 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2433 u103 103),(R u120 Z3310 120)⟩,⟨⟨Z686,(R (R Z4742 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1566 27),Z7754,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2667,Z3595⟩,⟨⟨Z783,Z5177,Z783,Z783⟩,Z1818,(R u120 (R u104 Z2902 104) 120),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3982 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z827 u72 72),Z5788,(R Z827 u72 72),(R Z827 u72 72)⟩,(R u101 Z1899 101),(R u57 Z2955 57)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4224,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1141,Z7177,Z1141,Z1141⟩,(R u101 Z2317 101),Z3206⟩,⟨⟨Z570,Z4550,Z570,Z570⟩,⟨Z1504,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),Z1504,Z1504⟩,(R u57 Z2490 57),Z3385⟩,⟨⟨Z710,(R (R Z4796 u8 8) u72 72),Z710,Z710⟩,⟨Z1636,(R (R Z7829 u44 44) u108 108),Z1636,Z1636⟩,(R u37 Z2714 37),Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4016 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z926 82),Z6902,(R u82 Z926 82),(R u82 Z926 82)⟩,(R u121 Z2096 121),(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R Z352 u103 103),Z4312,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,Z7254,Z1345,Z1345⟩,Z2362,(R Z3260 u123 123)⟩,⟨⟨Z621,Z4620,Z621,Z621⟩,⟨Z1526,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),Z1526,Z1526⟩,(R u82 Z2582 82),Z3447⟩,⟨⟨Z728,(R (R Z4847 u8 8) u72 72),Z728,Z728⟩,(R u101 (R u65 Z1698 65) 101),(R u120 Z2780 120),Z3750⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z971 91),Z6936,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2160,(R u121 Z3138 121)⟩,⟨⟨Z484,Z4396,Z484,Z484⟩,⟨(R u27 Z1398 27),(R (R Z7339 u24 24) u88 88),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2406,Z3294⟩,⟨⟨Z674,Z4688,Z674,Z674⟩,⟨Z1544,(R (R Z7715 u44 44) u108 108),Z1544,Z1544⟩,(R Z2644 u123 123),Z3564⟩,⟨⟨Z765,(R (R Z4903 u8 8) u72 72),Z765,Z765⟩,Z1773,(R u120 Z2837 120),Z3811⟩⟩,⟨⟨⟨Z161,Z4132,Z161,Z161⟩,⟨(R u82 Z1031 82),(R (R Z7016 u44 44) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,(R (R Z2219 u108 108) u123 123),Z3178⟩,⟨⟨Z511,Z4480,Z511,Z511⟩,⟨(R u91 Z1430 91),(R (R (R (R Z7427 u24 24) u44 44) u88 88) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2439,Z3326⟩,⟨⟨Z690,(R (R Z4749 u8 8) u72 72),Z690,Z690⟩,⟨(R u91 Z1580 91),(R (R Z7776 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u120 Z2678 120),Z3614⟩,⟨⟨Z790,Z5191,Z790,Z790⟩,Z1834,(R u121 Z2931 121),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3992 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z6767 u24 24) u88 88),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),(R u121 Z2975 121)⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4244,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1193,Z7182,Z1193,Z1193⟩,Z2329,Z3210⟩,⟨⟨(R Z590 u44 44),Z4564,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1509,(R (R Z7646 u24 24) u88 88),Z1509,Z1509⟩,(R u121 Z2525 121),Z3408⟩,⟨⟨Z714,(R (R Z4803 u8 8) u72 72),Z714,Z714⟩,⟨Z1651,Z7844,Z1651,Z1651⟩,(R u101 Z2734 101),Z3668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4024 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z931 82),Z6908,(R u82 Z931 82),(R u82 Z931 82)⟩,(R u121 Z2109 121),(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1353 82),(R (R Z7272 u44 44) u108 108),(R u82 Z1353 82),(R u82 Z1353 82)⟩,Z2374,Z3265⟩,⟨⟨(R Z642 u5 5),Z4640,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1531,(R (R Z7675 u24 24) u88 88),Z1531,Z1531⟩,(R u82 Z2586 82),Z3469⟩,⟨⟨Z747,(R (R Z4856 u8 8) u72 72),Z747,Z747⟩,Z1726,(R u120 Z2790 120),Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z980 91),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2164 u108 108),(R u121 Z3149 121)⟩,⟨⟨Z492,Z4424,Z492,Z492⟩,⟨(R u27 Z1402 27),Z7347,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2415,(R u120 Z3301 120)⟩,⟨⟨Z678,Z4708,Z678,Z678⟩,⟨Z1549,(R (R Z7734 u44 44) u108 108),Z1549,Z1549⟩,Z2649,Z3572⟩,⟨⟨Z771,Z5085,Z771,Z771⟩,Z1789,Z2850,Z3820⟩⟩,⟨⟨⟨Z187,Z4152,Z187,Z187⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z7020 u44 44) u108 108),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,Z2276,Z3192⟩,⟨⟨(R u27 Z531 27),Z4508,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1470 u25 25),(R (R Z7431 u24 24) u88 88),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R Z2461 u40 40) u44 44),Z3351⟩,⟨⟨Z698,(R (R Z4758 u8 8) u72 72),Z698,Z698⟩,⟨(R u91 Z1590 91),(R (R Z7780 u44 44) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u120 Z2685 120),Z3620⟩,⟨⟨Z800,Z5441,Z800,Z800⟩,(R u104 Z1851 104),(R u121 Z2940 121),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z810,Z5587,Z810,Z810⟩,(R Z1868 u108 108),(R u57 Z2948 57)⟩,⟨⟨(R Z192 u72 72),Z4184,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1103 21),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u37 Z2291 37),Z3197⟩,⟨⟨(R u91 Z550 91),Z4526,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1496 u89 89),(R (R Z7468 u44 44) u108 108),(R Z1496 u89 89),(R Z1496 u89 89)⟩,(R u104 Z2470 104),Z3373⟩,⟨⟨Z703,(R (R Z4765 u8 8) u72 72),Z703,Z703⟩,⟨(R u91 Z1598 91),(R (R Z7822 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u120 Z2691 120),Z3639⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4002 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z913 82),(R (R Z6849 u44 44) u108 108),(R u82 Z913 82),(R u82 Z913 82)⟩,(R u37 Z1973 37),(R u121 Z2980 121)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4272,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2348,(R Z3233 u59 59)⟩,⟨⟨Z605,Z4588,Z605,Z605⟩,⟨Z1515,(R (R Z7654 u24 24) u88 88),Z1515,Z1515⟩,Z2558,Z3433⟩,⟨⟨Z720,(R (R Z4811 u8 8) u72 72),Z720,Z720⟩,(R Z1657 u88 88),Z2758,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4038 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,(R (R Z6920 u24 24) u88 88),Z936,Z936⟩,Z2134,(R u57 Z3110 57)⟩,⟨⟨(R Z455 u89 89),Z4364,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1381 91),Z7296,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2381 u102 102),Z3274⟩,⟨⟨Z665,Z4662,Z665,Z665⟩,⟨Z1537,Z7691,Z1537,Z1537⟩,(R Z2616 u59 59),Z3512⟩,⟨⟨Z755,(R (R Z4875 u8 8) u72 72),Z755,Z755⟩,Z1752,Z2821,Z3784⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1013 u18 18),(R (R Z6980 u24 24) u88 88),(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R Z2169 u108 108),Z3161⟩,⟨⟨Z501,Z4444,Z501,Z501⟩,⟨(R u91 Z1423 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2429 u103 103),Z3306⟩,⟨⟨Z683,(R (R Z4733 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1559 27),(R (R Z7751 u44 44) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2657,Z3589⟩,⟨⟨Z777,Z5165,Z777,Z777⟩,(R Z1814 u103 103),(R u120 (R u104 Z2893 104) 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3976 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z822,Z5715,Z822,Z822⟩,(R u37 Z1885 37),(R u57 Z2952 57)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4210,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u82 Z1138 82),(R (R Z7154 u44 44) u108 108),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u101 Z2311 101),Z3203⟩,⟨⟨(R u91 Z558 91),Z4542,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1501,(R (R Z7472 u44 44) u108 108),Z1501,Z1501⟩,Z2477,Z3380⟩,⟨⟨Z707,(R (R Z4773 u8 8) u72 72),Z707,Z707⟩,⟨(R Z1628 u24 24),(R (R Z7826 u44 44) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u37 Z2703 37),Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4010 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z922 82),(R (R Z6867 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,(R u57 Z2067 57),Z3052⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4292,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1330 u25 25),Z7242,(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R Z2354 u38 38),Z3257⟩,⟨⟨(R Z615 u108 108),Z4604,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1520,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),Z1520,Z1520⟩,(R u82 Z2574 82),Z3443⟩,⟨⟨Z724,(R (R Z4829 u8 8) u72 72),Z724,Z724⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2777 u38 38) u56 56),Z3746⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4046 u8 8) u72 72),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u91 Z964 91),Z6926,(R u91 Z964 91),(R u91 Z964 91)⟩,Z2148,(R u121 Z3132 121)⟩,⟨⟨Z475,Z4384,Z475,Z475⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2392,Z3283⟩,⟨⟨Z671,Z4672,Z671,Z671⟩,⟨Z1541,(R (R Z7698 u44 44) u108 108),Z1541,Z1541⟩,Z2632,Z3524⟩,⟨⟨Z761,(R (R Z4895 u8 8) u72 72),Z761,Z761⟩,(R Z1761 u102 102),(R u120 Z2833 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1025,Z6995,Z1025,Z1025⟩,(R (R Z2195 u44 44) u59 59),Z3173⟩,⟨⟨Z508,Z4468,Z508,Z508⟩,⟨(R u91 Z1427 91),(R (R Z7382 u44 44) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2434 u103 103),Z3313⟩,⟨⟨Z687,(R (R Z4745 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1570 27),Z7756,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2670 u56 56),Z3596⟩,⟨⟨Z784,Z5178,Z784,Z784⟩,Z1821,(R u120 (R Z2907 u88 88) 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3984 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z828 u72 72),Z6755,(R Z828 u72 72),(R Z828 u72 72)⟩,(R u101 Z1901 101),(R u57 Z2956 57)⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4228,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1145 u85 85) u88 88),Z7178,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,(R u101 Z2320 101),Z3207⟩,⟨⟨Z576,Z4552,Z576,Z576⟩,⟨Z1505,(R (R Z7640 u24 24) u88 88),Z1505,Z1505⟩,(R u57 Z2493 57),Z3386⟩,⟨⟨Z711,(R (R Z4797 u8 8) u72 72),Z711,Z711⟩,⟨Z1642,(R (R Z7830 u44 44) u108 108),Z1642,Z1642⟩,(R u37 (R u21 Z2716 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4018 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z927 82),(R (R Z6905 u24 24) u88 88),(R u82 Z927 82),(R u82 Z927 82)⟩,(R u121 Z2100 121),(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z406,Z4316,Z406,Z406⟩,⟨(R u82 Z1347 82),(R (R Z7258 u44 44) u108 108),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2367,(R Z3262 u123 123)⟩,⟨⟨Z628,Z4624,Z628,Z628⟩,⟨Z1527,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z1527,Z1527⟩,(R u82 Z2583 82),Z3449⟩,⟨⟨Z733,(R (R Z4849 u8 8) u72 72),Z733,Z733⟩,(R u101 (R u65 Z1703 65) 101),(R u120 Z2781 120),Z3756⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4068,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z973 91),(R (R Z6939 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2161,(R u121 Z3142 121)⟩,⟨⟨Z486,Z4400,Z486,Z486⟩,⟨(R u27 Z1399 27),(R (R Z7340 u24 24) u88 88),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2409,(R u120 Z3295 120)⟩,⟨⟨Z675,Z4692,Z675,Z675⟩,⟨Z1545,(R (R Z7716 u44 44) u108 108),Z1545,Z1545⟩,(R Z2645 u123 123),Z3568⟩,⟨⟨Z766,Z4970,Z766,Z766⟩,Z1775,(R u120 Z2839 120),Z3813⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4140,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1035,(R (R Z7017 u44 44) u108 108),Z1035,Z1035⟩,(R (R Z2220 u108 108) u123 123),Z3186⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨Z1446,(R (R Z7428 u24 24) u88 88),Z1446,Z1446⟩,Z2445,Z3337⟩,⟨⟨Z691,(R (R Z4752 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1584 91),(R (R Z7777 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u120 Z2680 120),Z3615⟩,⟨⟨Z793,Z5230,Z793,Z793⟩,(R u104 Z1845 104),(R u121 Z2932 121),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3994 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z6772 u44 44) u108 108),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u37 Z1969 37),(R u121 Z2976 121)⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4246,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1194,Z7184,Z1194,Z1194⟩,Z2335,Z3211⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨Z1510,(R (R Z7648 u24 24) u88 88),Z1510,Z1510⟩,(R u121 Z2529 121),Z3412⟩,⟨⟨Z715,(R (R Z4805 u8 8) u72 72),Z715,Z715⟩,(R Z1653 u88 88),(R u101 Z2738 101),Z3670⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4026 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z932 82),(R (R Z6910 u44 44) u108 108),(R u82 Z932 82),(R u82 Z932 82)⟩,Z2112,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u65 Z437 65),Z4340,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1356 u89 89),(R (R Z7275 u44 44) u108 108),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R Z2376 u102 102),Z3267⟩,⟨⟨(R Z643 u5 5),Z4644,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1533,(R (R Z7678 u24 24) u88 88),Z1533,Z1533⟩,(R u82 Z2587 82),Z3470⟩,⟨⟨Z751,(R (R Z4857 u8 8) u72 72),Z751,Z751⟩,(R Z1733 u38 38),(R u120 Z2792 120),Z3764⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4084,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R (R Z6976 u24 24) u88 88),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2165 u108 108),(R u121 Z3150 121)⟩,⟨⟨Z495,Z4428,Z495,Z495⟩,⟨(R u27 Z1403 27),(R (R Z7355 u44 44) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2418,Z3302⟩,⟨⟨Z679,Z4724,Z679,Z679⟩,⟨Z1551,Z7737,Z1551,Z1551⟩,Z2650,Z3574⟩,⟨⟨Z772,Z5106,Z772,Z772⟩,Z1791,(R Z2858 u103 103),Z3821⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4156,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z7056 u24 24) u88 88),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u37 Z2278 37),Z3193⟩,⟨⟨(R u91 Z541 91),Z4512,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,Z7438,Z1476,Z1476⟩,(R u104 Z2463 104),Z3352⟩,⟨⟨Z699,(R (R Z4759 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1591 91),(R (R Z7781 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u120 Z2686 120),Z3632⟩,⟨⟨(R Z801 u8 8),Z5443,(R Z801 u8 8),(R Z801 u8 8)⟩,Z1854,(R u121 Z2942 121),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z813,Z5596,Z813,Z813⟩,(R u37 Z1879 37),(R u57 Z2949 57)⟩,⟨⟨(R Z193 u72 72),Z4188,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1104 21),(R (R Z7113 u24 24) u88 88),(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R u101 Z2304 101),Z3200⟩,⟨⟨(R u91 Z554 91),Z4528,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7469 u44 44) u108 108),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2471,Z3375⟩,⟨⟨Z704,(R (R Z4766 u8 8) u72 72),Z704,Z704⟩,⟨Z1606,(R (R Z7823 u44 44) u108 108),Z1606,Z1606⟩,(R u120 Z2692 120),Z3641⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4004 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z914 82),(R (R Z6863 u44 44) u108 108),(R u82 Z914 82),(R u82 Z914 82)⟩,(R u37 Z1974 37),(R u121 Z2981 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4276,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1199 u88 88),(R (R Z7232 u24 24) u88 88),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R Z2350 u38 38),(R Z3234 u59 59)⟩,⟨⟨Z608,Z4592,Z608,Z608⟩,⟨Z1516,(R (R Z7656 u24 24) u88 88),Z1516,Z1516⟩,(R Z2563 u18 18),Z3437⟩,⟨⟨Z721,(R (R Z4812 u8 8) u72 72),Z721,Z721⟩,(R Z1658 u88 88),Z2771,Z3722⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4040 u8 8) u72 72),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u27 Z941 27),Z6921,(R u27 Z941 27),(R u27 Z941 27)⟩,Z2135,(R u57 Z3112 57)⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨(R u91 Z1387 91),(R (R Z7300 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2382,Z3276⟩,⟨⟨Z666,Z4664,Z666,Z666⟩,⟨Z1538,Z7693,Z1538,Z1538⟩,(R Z2618 u59 59),Z3515⟩,⟨⟨Z758,(R (R Z4886 u8 8) u72 72),Z758,Z758⟩,Z1753,Z2824,Z3786⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4104,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1014 u24 24),Z6982,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z2170,Z3166⟩,⟨⟨Z504,Z4448,Z504,Z504⟩,⟨(R u91 Z1424 91),(R (R Z7379 u44 44) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2430 u103 103),(R u120 Z3307 120)⟩,⟨⟨Z684,(R (R Z4736 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1560 27),(R (R Z7752 u44 44) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2661,Z3591⟩,⟨⟨Z778,Z5171,Z778,Z778⟩,Z1815,(R u120 (R u104 Z2897 104) 120),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3978 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z824 u72 72),Z5782,(R Z824 u72 72),(R Z824 u72 72)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R u57 Z2953 57)⟩,⟨⟨Z247,Z4212,Z247,Z247⟩,⟨(R u82 Z1139 82),Z7173,(R u82 Z1139 82),(R u82 Z1139 82)⟩,(R u101 Z2313 101),Z3204⟩,⟨⟨Z560,Z4544,Z560,Z560⟩,⟨Z1502,(R (R Z7473 u44 44) u108 108),Z1502,Z1502⟩,(R u104 Z2481 104),Z3382⟩,⟨⟨Z708,(R (R Z4784 u8 8) u72 72),Z708,Z708⟩,⟨Z1629,(R (R Z7827 u44 44) u108 108),Z1629,Z1629⟩,(R u37 (R u21 Z2710 21) 37),Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4012 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z924 82),(R (R Z6868 u44 44) u108 108),(R u82 Z924 82),(R u82 Z924 82)⟩,(R u57 Z2074 57),(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4304,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1331 u18 18) u25 25),(R (R Z7250 u44 44) u108 108),(R (R Z1331 u18 18) u25 25),(R (R Z1331 u18 18) u25 25)⟩,(R Z2355 u38 38),(R Z3258 u123 123)⟩,⟨⟨(R Z616 u108 108),Z4612,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1524,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),Z1524,Z1524⟩,(R u82 Z2577 82),Z3445⟩,⟨⟨Z726,(R (R Z4836 u8 8) u72 72),Z726,Z726⟩,(R u37 (R u1 Z1678 1) 37),(R Z2778 u38 38),Z3747⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4048 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z967 91),(R (R Z6934 u24 24) u88 88),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2150,(R u121 Z3136 121)⟩,⟨⟨Z478,Z4388,Z478,Z478⟩,⟨(R u27 Z1395 27),(R (R Z7337 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2401,(R u120 Z3292 120)⟩,⟨⟨Z672,Z4676,Z672,Z672⟩,⟨Z1542,(R (R Z7712 u44 44) u108 108),Z1542,Z1542⟩,(R Z2641 u123 123),Z3525⟩,⟨⟨Z763,(R (R Z4901 u8 8) u72 72),Z763,Z763⟩,(R Z1763 u102 102),(R u120 Z2834 120),Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1029 82),Z6998,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z2207,Z3174⟩,⟨⟨Z509,Z4472,Z509,Z509⟩,⟨(R u91 Z1428 91),(R (R Z7424 u24 24) u88 88),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2435,Z3317⟩,⟨⟨Z688,(R (R Z4746 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1571 27),Z7757,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u120 Z2674 120),Z3603⟩,⟨⟨Z787,Z5180,Z787,Z787⟩,Z1822,(R u57 Z2926 57),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3988 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z829 u72 72),(R (R Z6757 u44 44) u108 108),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u101 Z1902 101),(R u121 Z2973 121)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4232,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1148,Z7179,Z1148,Z1148⟩,(R u101 Z2322 101),Z3208⟩,⟨⟨(R Z588 u44 44),Z4556,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1506,(R (R Z7643 u24 24) u88 88),Z1506,Z1506⟩,(R u121 Z2516 121),Z3388⟩,⟨⟨Z712,(R (R Z4798 u8 8) u72 72),Z712,Z712⟩,⟨Z1644,(R (R Z7831 u44 44) u108 108),Z1644,Z1644⟩,(R u101 Z2729 101),Z3665⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4020 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z929 82),Z6906,(R u82 Z929 82),(R u82 Z929 82)⟩,(R u121 Z2102 121),(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u1 Z411 1),Z4320,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u82 Z1350 82),Z7259,(R u82 Z1350 82),(R u82 Z1350 82)⟩,Z2368,(R Z3263 u123 123)⟩,⟨⟨(R Z639 u5 5),Z4628,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1528,(R (R (R (R Z7672 u24 24) u44 44) u88 88) u108 108),Z1528,Z1528⟩,Z2584,Z3456⟩,⟨⟨Z739,(R (R Z4850 u8 8) u72 72),Z739,Z739⟩,(R u101 (R u65 Z1704 65) 101),(R u120 Z2783 120),Z3757⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,⟨(R u91 Z977 91),Z6940,(R u91 Z977 91),(R u91 Z977 91)⟩,Z2162,(R u121 Z3143 121)⟩,⟨⟨Z488,Z4412,Z488,Z488⟩,⟨(R u27 Z1400 27),(R (R Z7341 u24 24) u88 88),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2412,Z3297⟩,⟨⟨Z676,Z4700,Z676,Z676⟩,⟨Z1546,(R (R Z7717 u44 44) u108 108),Z1546,Z1546⟩,(R Z2646 u123 123),Z3569⟩,⟨⟨Z768,Z5082,Z768,Z768⟩,Z1787,(R u120 Z2841 120),Z3816⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4144,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1040 u88 88),(R (R Z7018 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R (R Z2221 u108 108) u123 123),Z3187⟩,⟨⟨(R u27 Z518 27),Z4488,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1447,(R (R Z7429 u24 24) u88 88),Z1447,Z1447⟩,Z2451,Z3339⟩,⟨⟨Z694,(R (R Z4755 u8 8) u72 72),Z694,Z694⟩,⟨(R u91 Z1585 91),(R (R Z7778 u44 44) u108 108),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2682,Z3616⟩,⟨⟨Z796,Z5431,Z796,Z796⟩,Z1848,(R u121 Z2933 121),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3996 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R u37 Z1970 37),(R u121 Z2977 121)⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4248,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R (R Z1195 u85 85) u88 88),Z7192,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,Z2341,Z3219⟩,⟨⟨Z596,Z4572,Z596,Z596⟩,⟨Z1511,(R (R Z7649 u24 24) u88 88),Z1511,Z1511⟩,Z2537,Z3415⟩,⟨⟨Z716,(R (R Z4806 u8 8) u72 72),Z716,Z716⟩,(R Z1654 u88 88),(R u101 Z2740 101),Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4028 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z933 82),Z6911,(R u82 Z933 82),(R u82 Z933 82)⟩,Z2117,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z441 65),Z4344,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7276 u44 44) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R Z2377 u102 102),Z3268⟩,⟨⟨Z645,Z4648,Z645,Z645⟩,⟨Z1534,(R (R Z7683 u24 24) u88 88),Z1534,Z1534⟩,Z2588,Z3472⟩,⟨⟨Z752,(R (R Z4858 u8 8) u72 72),Z752,Z752⟩,(R Z1734 u38 38),(R u120 Z2794 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z985,(R (R Z6977 u24 24) u88 88),Z985,Z985⟩,(R Z2166 u108 108),Z3155⟩,⟨⟨Z496,Z4432,Z496,Z496⟩,⟨(R u27 Z1404 27),Z7356,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2421,Z3303⟩,⟨⟨Z680,Z4726,Z680,Z680⟩,⟨Z1553,(R (R Z7748 u44 44) u108 108),Z1553,Z1553⟩,Z2651,Z3575⟩,⟨⟨Z773,Z5141,Z773,Z773⟩,Z1811,(R u120 (R u104 Z2888 104) 120),Z3823⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4164,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7061 u44 44) u108 108),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u37 Z2284 37),Z3194⟩,⟨⟨(R u91 Z544 91),Z4516,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1483,(R (R Z7446 u44 44) u108 108),Z1483,Z1483⟩,Z2464,Z3353⟩,⟨⟨Z700,(R (R Z4761 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1592 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2687,Z3633⟩,⟨⟨Z804,Z5452,Z804,Z804⟩,(R u104 Z1856 104),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20396 ok20396)
