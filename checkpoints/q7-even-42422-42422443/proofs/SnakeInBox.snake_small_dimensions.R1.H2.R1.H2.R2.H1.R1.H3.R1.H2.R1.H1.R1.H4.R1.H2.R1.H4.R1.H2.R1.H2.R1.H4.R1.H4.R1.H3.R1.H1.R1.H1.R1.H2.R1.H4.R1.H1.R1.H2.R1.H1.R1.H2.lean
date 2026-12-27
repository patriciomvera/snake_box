import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s34631 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482770506747171700928) (lf 57349) (lf 57349)) (node (lf 1017911383462019235) (lf 878307491728326696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325103) (lf 8486403086197690269736) (lf 12819325103) (lf 12819325103)) (node (lf 827491) (lf 7305604284502109274124) (lf 827491) (lf 827491))) (node (node (lf 9740205152083657170950) (lf 3211569) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1342130966965370914) (lf 1144024269602144328) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 181426532859982) (lf 9371981927318366765128) (lf 181426532859982) (lf 181426532859982)) (node (lf 16175177957) (lf 7305703364793423233038) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801122323) (lf 3408225) (lf 46732801122323) (lf 46732801122323)) (node (lf 434227) (lf 1026913083681701928) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 12013928496) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 96768029491236) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073885339) (lf 123154967126112) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622809) (lf 8412471988117571960860) (lf 16711622809) (lf 16711622809)) (node (lf 68725718556701) (lf 6051225685288554807304) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 990900775847329862) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335435) (lf 3178761) (lf 1335435) (lf 1335435)) (node (lf 15369314469) (lf 1008913530592428078) (lf 15369314469) (lf 15369314469)) (node (lf 11806492703664705568816) (lf 1080973873409228846) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 3506491) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877964951692) (lf 1026943873429831776) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 15906611405) (lf 1144050660901109880) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735783) (lf 693635711844433940) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 1008908580776837178) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101255881) (lf 16577708126) (lf 15101255881) (lf 15101255881)) (node (lf 974951) (lf 140749300564016) (lf 974951) (lf 974951))) (node (node (lf 51131384569883) (lf 878300893584719896) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026781) (lf 9298023790048298139676) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701915) (lf 130851011411976) (lf 69825498701915) (lf 69825498701915)) (lf 115457138711704186634747998))) (node (node (node (lf 303109) (lf 3391763) (lf 303109) (lf 303109)) (node (lf 15503581351) (lf 1116999922052169780) (lf 15503581351) (lf 15503581351)) (node (lf 6778691657) (lf 1080989266974900276) (lf 6778691657) (lf 6778691657)) (node (lf 8121016393) (lf 81373390077966) (lf 8121016393) (lf 8121016393))) (node (node (lf 1216014783430647814) (lf 3162439) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 855780697969049742) (lf 136355549110392) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 13893165199) (lf 1112497969007476748) (lf 13893165199) (lf 13893165199)) (node (lf 140753663541484) (lf 8781388850795878055956) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671546515) (lf 3375485) (lf 10671546515) (lf 10671546515)) (node (lf 1515671) (lf 1008923973939626070) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227720) (lf 999895880608145456) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615675) (lf 15838576720) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 878300893853155356) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107381) (lf 8412724189696705167388) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099679) (lf 891787498379329544) (lf 122610245099679) (lf 122610245099679)) (lf 9445881518900173848766))) (node (node (node (lf 9597689991) (lf 3440927) (lf 9597689991) (lf 9597689991)) (node (lf 92919941079177) (lf 1008913531800387648) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 9298185939426093072448) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 3391829) (lf 79724123619464) (lf 79724123619464)) (node (lf 97318524493969) (lf 1116978479159509020) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134419) (lf 990890333842407438) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 103364428267546) (lf 2023603) (lf 2023603))) (node (node (lf 101715094446217) (lf 86871083409438) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639541) (lf 9298023787849274884120) (lf 8120639541) (lf 8120639541)) (node (lf 14832853203) (lf 630578719991365640) (lf 14832853203) (lf 14832853203)) (node (lf 70926889492541) (lf 891802891542118436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606218076311) (lf 878294296917508126) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401697948) (lf 9372080982320913285148) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1585337444088922192) (lf 6936615359831718608908) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 141304359002305)))) (node (node (node (node (lf 286727) (lf 9482761497348356702400) (lf 286727) (lf 286727)) (node (lf 10773132748219717271556) (lf 1008913530189774888) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 9371846801737359360040) (lf 17114325167) (lf 17114325167)) (node (lf 7315693605) (lf 90169349013516) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 3375413) (lf 110511187370119) (lf 110511187370119)) (node (lf 12685025421) (lf 1035944475614822484) (lf 12685025421) (lf 12685025421)) (node (lf 1925325) (lf 9372081006510169096264) (lf 1925325) (lf 1925325)) (node (lf 16980484325) (lf 8117459183229922230286) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 3309923) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532083) (lf 810743600102408238) (lf 1532083) (lf 1532083)) (node (lf 12618104419007622332438) (lf 16577429564) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 120957285662756) (lf 16712114405) (lf 16712114405))) (node (node (lf 120409073868947) (lf 126456924602470) (lf 120409073868947) (lf 120409073868947)) (node (lf 4094124059) (lf 9297915703657241051164) (lf 4094124059) (lf 4094124059)) (node (lf 12839492372788973043740) (lf 8117261021547782684680) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224522429) (lf 1153030364848586822) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 1116999921649516590) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728441) (lf 8264979113515059462196) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029808365639) (lf 8781496932788888633356) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155085) (lf 3375425) (lf 1155085) (lf 1155085)) (node (lf 61026184060943) (lf 1135030264486920288) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465223) (lf 12013600776) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485287) (lf 96766955749396) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7822230220957885309074) (lf 3391859) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1008911879311720512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430052505) (lf 16577822828) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 122058407919676) (lf 2023655) (lf 2023655))) (node (node (lf 51131384569869) (lf 954870333587488792) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 8412616103305648078876) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825364451415) (lf 7305649318299359805448) (lf 69825364451415) (lf 69825364451415)) (lf 141304358985967))) (node (node (node (lf 10000375941) (lf 3408153) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 900827140340645946) (lf 22542605918217) (lf 22542605918217)) (node (lf 178127595274244) (lf 1080969476167958586) (lf 178127595274244) (lf 178127595274244)) (node (lf 8120999977) (lf 7305577264003856629774) (lf 8120999977) (lf 8120999977))) (node (node (lf 96217938927759) (lf 3342663) (lf 96217938927759) (lf 96217938927759)) (node (lf 8781505959783715618958) (lf 1135043458626453624) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 135799081926668) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663525040) (lf 7305757411287486660628) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 1466519) (lf 1144037460319125600) (lf 1466519) (lf 1466519)) (node (lf 1117015867253129368) (lf 1112511167039520838) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980599019) (lf 129757136912476) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 900827138327379996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091067) (lf 9371954881531346681884) (lf 16980091067) (lf 16980091067)) (node (lf 9371954918371161194702) (lf 8781541966586139164680) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023841377))) (node (node (node (lf 10134610055) (lf 3227941) (lf 10134610055) (lf 10134610055)) (node (lf 101716168319113) (lf 1116999922857476160) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436416071) (lf 9372081002112122585152) (lf 5436416071) (lf 5436416071)) (node (lf 16846282987) (lf 120955809267726) (lf 16846282987) (lf 16846282987))) (node (node (lf 96766755176584) (lf 3424599) (lf 96766755176584) (lf 96766755176584)) (node (lf 132503030849681) (lf 900806796556959774) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241820755) (lf 16577101844) (lf 6241820755) (lf 6241820755)) (node (lf 1859795) (lf 122056126218266) (lf 1859795) (lf 1859795))) (node (node (lf 828746454143238280) (lf 95667176431662) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825541145) (lf 7895918118056491204636) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 78074452492296) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658419772) (lf 1071946878650286116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122606218043535) (lf 900827138461597726) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592287) (lf 1080989265498505246) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 8190993956846249820172) (lf 17248821471) (lf 17248821471)) (lf 141304358904001)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 10773348927599102173188) (lf 1116999921246863400) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 35738356260913) (lf 1080990365681238056) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564517) (lf 9395896332) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 3522869) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906349221) (lf 1144030866671910996) (lf 15906349221) (lf 15906349221)) (node (lf 1925327) (lf 1135039062526099552) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 999877188910710798) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 963865987433283630) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967038151) (lf 16577511494) (lf 14967038151) (lf 14967038151)) (node (lf 16980549845) (lf 140748495257636) (lf 16980549845) (lf 16980549845))) (node (node (lf 8043618171440365453450) (lf 136352529252472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 9150395794262824747036) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053717661) (lf 90169080578056) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104127525053) (lf 1071977664975962192) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409359877) (lf 3293453) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 878307492533633076) (lf 6912598055) (lf 6912598055)) (node (lf 9445602264933595545776) (lf 8412580087702768582708) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846534) (lf 990868890010124300) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 147336437276676) (lf 3522881) (lf 147336437276676) (lf 147336437276676)) (node (lf 91277957943850287122137102) (lf 131956697751652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6375989319) (lf 1112497968739041288) (lf 6375989319) (lf 6375989319)) (node (lf 8855513644349823500462) (lf 120956211920916) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 1144019868133081152) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239449) (lf 16577839214) (lf 15101239449) (lf 15101239449)) (node (lf 17249018101) (lf 13288210502) (lf 17249018101) (lf 17249018101))) (node (node (lf 86322065875085) (lf 131954482806808) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810909) (lf 9298059818845317169180) (lf 68723570810909) (lf 68723570810909)) (node (lf 105784551419033653416149022) (lf 8707601867903835865096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304358887615))) (node (node (node (lf 1006706695) (lf 3162395) (lf 1006706695) (lf 1006706695)) (node (lf 26940786647049) (lf 1026927929907249210) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027664488512367419398) (lf 9371846811632964010042) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1621361843396739112) (lf 84671925010446) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 7600770206283894702214) (lf 3260747) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 167129056133160) (lf 756690508969213980) (lf 167129056133160) (lf 167129056133160)) (node (lf 184724396580942) (lf 9529876494) (lf 184724396580942) (lf 184724396580942)) (node (lf 111830139851395718072385586) (lf 990873288056635412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261021641035644936) (lf 3441023) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1368215) (lf 131956831551590) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 129754385449040) (lf 6241869851) (lf 6241869851)) (node (lf 17114816731) (lf 130856782774366) (lf 17114816731) (lf 17114816731))) (node (node (lf 17044242358287) (lf 1026927927893983260) (lf 17044242358287) (lf 17044242358287)) (node (lf 139101174472885) (lf 9298185919634883772444) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 1062924286098538504) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023611969))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (node (lf 792726454291169416) (lf 963880284506996808) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436416009) (lf 9371954905720602493000) (lf 5436416009) (lf 5436416009)) (node (lf 200118431989860) (lf 140747018862606) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 10134659219) (lf 3178845) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 131951999713310) (lf 12953460881) (lf 12953460881)) (node (lf 7852433429) (lf 990873288056397844) (lf 7852433429) (lf 7852433429)) (node (lf 2007157) (lf 792718202181648410) (lf 2007157) (lf 2007157))) (node (node (lf 10404224882845128286226) (lf 102264246198330) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 639585919246123016) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 891809488611885104) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581552459926) (lf 1026927928028200990) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341883) (lf 7379508369780556333096) (lf 8523341883) (lf 8523341883)) (node (lf 7181475939) (lf 81373255860236) (lf 7181475939) (lf 7181475939)) (lf 141304224686305)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 878304193596047406) (lf 12148056227) (lf 12148056227)) (node (lf 11806208975238779568176) (lf 1080962878292787246) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 129757741858980) (lf 130851279847436) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 7379382255801213173892) (lf 3506487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129754989985956) (lf 131955758227542) (lf 129754989985956) (lf 129754989985956)) (node (lf 1925339) (lf 1117024664285020260) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 84672327663636) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 86321931657349) (lf 3309933) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337380) (lf 1008905282241953844) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101255893) (lf 2023504) (lf 15101255893) (lf 15101255893)) (node (lf 16443416757) (lf 120958090969136) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025429) (lf 139651064135806) (lf 33537051025429) (lf 33537051025429)) (node (lf 1126003273486450842) (lf 9297996768450533867548) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976811278492) (lf 9127460872) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9335178535360133824700) (lf 1153052355081388112) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 2483134469) (lf 2483134469)) (node (lf 15503532199) (lf 1008913530995081268) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620096901296) (lf 9371810779537410097204) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870067985174806694) (lf 8191345237617185357836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758603405) (lf 3227973) (lf 13758603405) (lf 13758603405)) (node (lf 131404458762415) (lf 131956831969382) (lf 131404458762415) (lf 131404458762415)) (node (lf 6375989263) (lf 12013633548) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363565) (lf 140747421515796) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5838725143) (lf 3506553) (lf 5838725143) (lf 5838725143)) (node (lf 93696104730989123072213014) (lf 1135017066924834888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 135800692539428) (lf 16711950537) (lf 16711950537)) (node (lf 2056315) (lf 130855172161606) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 878288799225069596) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 8265105201110486532124) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 8117360100739585015816) (lf 140202833862871) (lf 140202833862871)) (lf 140203773386943))) (node (node (node (lf 1543626759) (lf 3293467) (lf 1543626759) (lf 1543626759)) (node (lf 2751766537) (lf 1144021520219095098) (lf 2751766537) (lf 2751766537)) (node (lf 7896134315035445444742) (lf 9298059838636526469184) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255299691) (lf 693632413309550606) (lf 8255299691) (lf 8255299691))) (node (node (lf 79724190736521) (lf 3211601) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460911) (lf 1008892088102420508) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 806234502782550030) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 8707854076080038838292) (lf 2007251) (lf 2007251))) (node (node (lf 1261038683667202056) (lf 83572548526104) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1515577) (lf 1135043455203901560) (lf 1515577) (lf 1515577)) (node (lf 6107586587) (lf 5682227753418909384712) (lf 6107586587) (lf 6107586587)) (node (lf 9372081034554964132026) (lf 140753461313646) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52231030431759) (lf 1116978478823964700) (lf 52231030431759) (lf 52231030431759)) (node (lf 12685058205) (lf 1117024659453181980) (lf 12685058205) (lf 12685058205)) (node (lf 70925010329693) (lf 8707863076682223829000) (lf 70925010329693) (lf 70925010329693)) (lf 70926620958785))) (node (node (node (lf 40134926082057) (lf 3326251) (lf 40134926082057) (lf 40134926082057)) (node (lf 163831125229602) (lf 131954818244680) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490503816) (lf 9298185943824139583560) (lf 13490503816) (lf 13490503816)) (node (lf 139104396091627) (lf 8191093037137563779086) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161240211) (lf 3211615) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607913) (lf 837761899331797032) (lf 132504104607913) (lf 132504104607913)) (node (lf 16443482325) (lf 12013830180) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 891797393983979546) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404369013426501148690) (lf 109964250185800) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12953526425) (lf 7379454319987958022172) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 7305577260705321746440) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 990888681219424304) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 303139) (lf 1135014319085289502) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 1080966176425066536) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (lf 141303956250817))))) (node (node (node (node (node (lf 155653) (lf 9482770506747171569856) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 900827139132686376) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 1080973873006575656) (lf 12819325087) (lf 12819325087)) (node (lf 7315693667) (lf 693631313797922828) (lf 7315693667) (lf 7315693667))) (node (node (lf 9740205152083657170948) (lf 3244337) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12685025445) (lf 963886881576763476) (lf 12685025445) (lf 12685025445)) (node (lf 1695949) (lf 1117024662405972040) (lf 1695949) (lf 1695949)) (node (lf 139104396091597) (lf 8191147080333092323342) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 3440993) (lf 29139004497941) (lf 29139004497941)) (node (lf 483379) (lf 131952670801960) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 11812134960) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 103365099356196) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008776339) (lf 123158389719136) (lf 102815008776339) (lf 102815008776339)) (node (lf 9150449853405299277976) (lf 8486258964412544385052) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 6493947543058389352456) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719037) (lf 999907975236288582) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3211529) (lf 1597579) (lf 1597579)) (node (lf 125906229469349) (lf 1026927929101942830) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806492703664571351088) (lf 9371846805035894243374) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 6913024071) (lf 792710505600253964) (lf 6913024071) (lf 6913024071))) (node (node (lf 1155211) (lf 3195197) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 1035951072684589152) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1144052859924365436) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 8117261028144852451348) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136348821) (lf 3309935) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025317) (lf 1026922979286351930) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711950551) (lf 15838576691) (lf 16711950551) (lf 16711950551)) (node (lf 974935) (lf 108864268189756) (lf 974935) (lf 974935))) (node (node (lf 33537050976269) (lf 878304192119652376) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 9371810766343270563868) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825498701911) (lf 140746616209416) (lf 69825498701911) (lf 69825498701911)) (lf 115457138711704186634747966))) (node (node (node (lf 9463472261) (lf 3227925) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 1135014320561684532) (lf 15503515783) (lf 15503515783)) (node (lf 178127595274312) (lf 7379562422871689527354) (lf 178127595274312) (lf 178127595274312)) (node (lf 8121016361) (lf 6051198666989325418510) (lf 8121016361) (lf 8121016361))) (node (node (lf 1216014783430770703) (lf 3211591) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1071961176731410598) (lf 136355549569144) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040845519) (lf 76971183071244) (lf 16040845519) (lf 16040845519)) (node (lf 132507124990128) (lf 792714903646765076) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14429642899) (lf 3391869) (lf 14429642899) (lf 14429642899)) (node (lf 2023609) (lf 1144031962760986710) (lf 2023609) (lf 2023609)) (node (lf 1008923978503880856) (lf 891816092325429308) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523833435) (lf 15972810832) (lf 8523833435) (lf 8523833435))) (node (node (lf 846763051944411276) (lf 878304192388087836) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916399665309) (lf 1080987066340999196) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699612319) (lf 8117459179931387346952) (lf 140202699612319) (lf 140202699612319)) (lf 9408965512754617893054))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 97318121824393) (lf 1026927930309902400) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436416071) (lf 1117024661869101120) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 103363622961166) (lf 15906726115) (lf 15906726115))) (node (node (lf 792713258540826760) (lf 3490133) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849705) (lf 1134992877669023772) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569875) (lf 1112510063769780238) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 108861986488346) (lf 2056419) (lf 2056419))) (node (node (lf 10268876937) (lf 107212988088350) (lf 10268876937) (lf 10268876937)) (node (lf 4362543145) (lf 9371846792941266337816) (lf 4362543145) (lf 4362543145)) (node (lf 16846135515) (lf 8117197971152999383048) (lf 16846135515) (lf 16846135515)) (node (lf 70926889361469) (lf 990882084149657636) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 105014032031887) (lf 878297595452440606) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 1080959578684112926) (lf 1564735) (lf 1564735)) (node (lf 1585337444088905808) (lf 7305550241306580729868) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 141304358969585)))) (node (node (node (node (lf 286739) (lf 3162371) (lf 286739) (lf 286739)) (node (lf 10773348927599102173218) (lf 1026927928699289640) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17114325151) (lf 8486529186987256873000) (lf 17114325151) (lf 17114325151)) (node (lf 827429) (lf 96766418878476) (lf 827429) (lf 827429))) (node (node (lf 92919001325701) (lf 3391797) (lf 92919001325701) (lf 92919001325701)) (node (lf 15906349233) (lf 131955624009812) (lf 15906349233) (lf 15906349233)) (node (lf 1679499) (lf 9150621006130030886998) (lf 1679499) (lf 1679499)) (node (lf 15906676941) (lf 8707754993589701623822) (lf 15906676941) (lf 15906676941))) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466531) (lf 837765197866680366) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248573974) (lf 13288128563) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114389) (lf 122056797306916) (lf 16712114389) (lf 16712114389))) (node (node (lf 6862900449933387776138) (lf 16107307147) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8254890043) (lf 6862999529118679597084) (lf 8254890043) (lf 8254890043)) (node (lf 12839492374438441811996) (lf 8191047997842755108872) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139104664527069) (lf 8191345269503022563398) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 1080966177230372916) (lf 141300197728433) (lf 141300197728433)) (node (lf 108203214782563297027211302) (lf 891789697402585100) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 147336437276676) (lf 3408193) (lf 147336437276676) (lf 147336437276676)) (node (lf 7449468967) (lf 1144037463741677664) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 9127780360) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 103364025614356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230218758660702340) (lf 3506547) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 131954281414720) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711868569) (lf 15972810803) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 129754989428796) (lf 2023639) (lf 2023639))) (node (node (lf 10478164998020038606868) (lf 963877532842246168) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738221977629) (lf 8486403079600620503068) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 738665111048454152) (lf 69825364451359) (lf 69825364451359)) (lf 141304358985951))) (node (node (node (lf 11074117765) (lf 3424537) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 954870335869190202) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 9150449853951027707962) (lf 1630279) (lf 1630279)) (node (lf 6778593321) (lf 666610815545278478) (lf 6778593321) (lf 6778593321))) (node (node (lf 113810124972175) (lf 3162443) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664227982) (lf 1144050657881211000) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 1112518859728715788) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007733) (lf 8117414150532183326740) (lf 1007733) (lf 1007733))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 1035953268285292644) (lf 1564839) (lf 1564839)) (node (lf 1117015867118911640) (lf 120958292295760) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980599003) (lf 130856648556636) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414155484147122316) (lf 954870333855924252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 8486529180390187106332) (lf 139100906021021) (lf 139100906021021)) (node (lf 8265145767599913156766) (lf 9445624753240890982408) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023841345))) (node (node (node (lf 11208351879) (lf 3309861) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 1135014321366990912) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 9371900862525073948744) (lf 44535120453641) (lf 44535120453641)) (node (lf 1126030764565946594) (lf 122055320911886) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1204243) (lf 3490135) (lf 1204243) (lf 1204243)) (node (lf 12953460905) (lf 963857191340261406) (lf 12953460905) (lf 12953460905)) (node (lf 5704933397) (lf 792714901700608020) (lf 5704933397) (lf 5704933397)) (node (lf 1859763) (lf 129752707727386) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 107214061830190) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 8264852999531353325596) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 6051171642093026263048) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 1153011673150914596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122608365592719) (lf 954870333990141982) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523358271) (lf 1080990365010149406) (lf 8523358271) (lf 8523358271)) (node (lf 17248821469) (lf 8707502790911056789516) (lf 17248821469) (lf 17248821469)) (lf 141304358772929)))) (node (node (node (node (lf 1335429) (lf 3260675) (lf 1335429) (lf 1335429)) (node (lf 11342749859) (lf 1135014319756378152) (lf 11342749859) (lf 11342749859)) (node (lf 35738222010417) (lf 9150620980841263448104) (lf 35738222010417) (lf 35738222010417)) (node (lf 130307497681061) (lf 120955675049996) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 110512261177481) (lf 3359031) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906152589) (lf 1008923977362178134) (lf 15906152589) (lf 15906152589)) (node (lf 1695883) (lf 1144046261780856928) (lf 1695883) (lf 1695883)) (node (lf 69826438291503) (lf 1071934784022380558) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (node (lf 33538661720085) (lf 131953073455150) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038103) (lf 655411) (lf 14967038103) (lf 14967038103)) (node (lf 16980549813) (lf 103365904662576) (lf 16980549813) (lf 16980549813))) (node (node (lf 8043618172539877081226) (lf 138548129915004) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 855787295844221082) (lf 9297969746852769595420) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344076) (lf 96766150443016) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513900345131196) (lf 1153042459476590672) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3326221) (lf 2483101701) (lf 2483101701)) (node (lf 11342766243) (lf 900827139937992756) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620231151800) (lf 1080969475765305396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720846502) (lf 999876089399083020) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940485) (lf 3547567) (lf 9731940485) (lf 9731940485)) (node (lf 97318524477583) (lf 1117018065000661092) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731143) (lf 98415418146824) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762365821102) (lf 122055723565076) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (node (lf 516153) (lf 1026930675867746376) (lf 516153) (lf 516153)) (node (lf 16711852233) (lf 17181335680) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 120959567364166) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914386186389) (lf 1116999920173121560) (lf 103914386186389) (lf 103914386186389)) (node (lf 11658630518499585720348) (lf 9371846795140289593372) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105785658228184424664121374) (lf 8781388844198808289288) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304358756543))) (node (node (node (lf 1543577607) (lf 3195163) (lf 1543577607) (lf 1543577607)) (node (lf 3288670245) (lf 131954483085370) (lf 3288670245) (lf 3288670245)) (node (lf 12027736546106405347334) (lf 9298167921729048674362) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925227) (lf 6051225688587089690638) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3293515) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 167130062790702) (lf 810733704497758236) (lf 167130062790702) (lf 167130062790702)) (node (lf 184724396580936) (lf 12013649934) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023669) (lf 999880487445594132) (lf 2023669) (lf 2023669))) (node (node (lf 1261038683667218452) (lf 3506559) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 2023591) (lf 136355549151352) (lf 2023591) (lf 2023591)) (node (lf 6376087635) (lf 135805524607056) (lf 6376087635) (lf 6376087635)) (node (lf 17114816699) (lf 140752387571806) (lf 17114816699) (lf 17114816699))) (node (node (lf 34636696870927) (lf 1035935127148740636) (lf 34636696870927) (lf 34636696870927)) (node (lf 12953559197) (lf 9371972895929856196636) (lf 12953559197) (lf 12953559197)) (node (lf 9371950412022486253726) (lf 8191345235418162102280) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889590881))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 828755251310133384) (lf 1008916280780783688) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 598025) (lf 8486529204579442917448) (lf 598025) (lf 598025)) (node (lf 200119438647402) (lf 6493992582353198022670) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 10403094675) (lf 3195229) (lf 10403094675) (lf 10403094675)) (node (lf 16174817457) (lf 1144001176435408926) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509879316) (lf 990873289868673044) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389599349) (lf 8191147086930162090010) (lf 8389599349) (lf 8389599349))) (node (node (lf 10404368998033204142098) (lf 107214867136570) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 1810525) (lf 8117206978352254140424) (lf 1810525) (lf 1810525)) (node (lf 141304224768237) (lf 8191246178216592326704) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999903581552459918) (lf 1035935127282958366) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 1080962877890134056) (lf 4228243487) (lf 4228243487)) (node (lf 13060772241828668530722) (lf 6936642381429482881036) (lf 13060772241828668530722) (lf 13060772241828668530722)) (lf 141304224686273)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 878307492130979886) (lf 15369281699) (lf 15369281699)) (node (lf 96718788228421268288241712) (lf 9150422825756193669166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 134155788370084) (lf 140746884644876) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 7379454313395251101828) (lf 3522871) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129754184581260) (lf 1117010368419266646) (lf 129754184581260) (lf 129754184581260)) (node (lf 1794187) (lf 1117024664419237990) (lf 1794187) (lf 1794187)) (node (lf 13503584176538181550126) (lf 6493947549655459119124) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 99516339658901) (lf 3342701) (lf 99516339658901) (lf 99516339658901)) (node (lf 93091568025198314593337364) (lf 1135006071808557108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150857) (lf 14765416540) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040562678857908) (lf 122057602613296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51129237069845) (lf 878287699444989976) (lf 51129237069845) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 7379562406379015110684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298154428528259072156) (lf 120955406614536) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872510601273245884) (lf 8707863122861712195676) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 106501) (lf 3260687) (lf 106501) (lf 106501)) (node (lf 11745419427) (lf 1026927929504596020) (lf 11745419427) (lf 11745419427)) (node (lf 1630403) (lf 8412616116499787612212) (lf 1630403) (lf 1630403)) (node (lf 8121016421) (lf 9445723834631716569100) (lf 8121016421) (lf 8121016421))) (node (node (lf 7526974222789667537028) (lf 3260741) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403519221903) (lf 1117019164512288870) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731087) (lf 16577036300) (lf 7449731087) (lf 7449731087)) (node (lf 132507192107185) (lf 6493992585651732906004) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10671562903) (lf 3539321) (lf 10671562903) (lf 10671562903)) (node (lf 1515699) (lf 1144024266179592264) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 999889285216452644) (lf 15101141145) (lf 15101141145)) (node (lf 8523849851) (lf 140750776959046) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719730843) (lf 756690508633669660) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559227) (lf 8412679153700431380508) (lf 12953559227) (lf 12953559227)) (node (lf 123710025162911) (lf 7305757404690416893960) (lf 123710025162911) (lf 123710025162911)) (lf 9445881521099734106334))) (node (node (node (lf 2617368583) (lf 3326235) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 900827140743299136) (lf 31339370061833) (lf 31339370061833)) (node (lf 8486430125394151096454) (lf 9371846814931498893376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909419) (lf 8117261024846317568014) (lf 909419) (lf 909419))) (node (node (lf 97316511015053) (lf 3244369) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 1026906486611935260) (lf 11879702673) (lf 11879702673)) (node (lf 14698586323) (lf 1112479277443743758) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 9445723839029763080212) (lf 2007219) (lf 2007219))) (node (node (lf 84122774184073) (lf 107212585435160) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362543157) (lf 1144050654458658936) (lf 4362543157) (lf 4362543157)) (node (lf 8255135771) (lf 76974940848136) (lf 8255135771) (lf 8255135771)) (node (lf 2072701) (lf 792723699739787300) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 1116999920441557020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980091061) (lf 1144046257217454108) (lf 16980091061) (lf 16980091061)) (node (lf 70925010329681) (lf 9445732839631948070920) (lf 70925010329681) (lf 70925010329681)) (lf 14167680481138641207360))) (node (node (node (lf 9740061028098481635332) (lf 3440943) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 163834346455074) (lf 131954818703432) (lf 163834346455074) (lf 163834346455074)) (node (lf 745551) (lf 9371972920119112007752) (lf 745551) (lf 745551)) (node (lf 16175177963) (lf 8707601871202370748430) (lf 16175177963) (lf 16175177963))) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030800529) (lf 864783497096069160) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832803989) (lf 11006828580) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 990876586591518746) (lf 8389566565) (lf 8389566565))) (node (node (lf 87421711769747) (lf 116557897359444) (lf 87421711769747) (lf 87421711769747)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 68725987057749) (lf 666607517010395144) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180221) (lf 8191345257408394657840) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 811043) (lf 1144021518340046878) (lf 811043) (lf 811043)) (node (lf 12953575599) (lf 7379562412976084877352) (lf 12953575599) (lf 12953575599)) (node (lf 15772442787) (lf 9445399575458545303564) (lf 15772442787) (lf 15772442787)) (lf 141303956119745))))) (node (node (node (node (node (lf 286725) (lf 9482770506746634698944) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 954870334661230632) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325179) (lf 9150485872852442087464) (lf 17114325179) (lf 17114325179)) (node (lf 6778806309) (lf 8117261023746805940236) (lf 6778806309) (lf 6778806309))) (node (node (lf 84122371432583) (lf 3309873) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879620749) (lf 1008922877850550356) (lf 11879620749) (lf 11879620749)) (node (lf 1679555) (lf 1135039060915486792) (lf 1679555) (lf 1679555)) (node (lf 16980517101) (lf 8781442890692871716878) (lf 16980517101) (lf 16980517101))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 417827) (lf 1116985076229275688) (lf 417827) (lf 417827)) (node (lf 52232641372183) (lf 16577331248) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 108862657576996) (lf 7852433461) (lf 7852433461))) (node (node (lf 120407194820755) (lf 125353990381668) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1080956280014962716) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 7305604282303086018568) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224653533) (lf 1062958370958999622) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 1035935128356700206) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744829) (lf 1080987067548958766) (lf 141300197744829) (lf 141300197744829)) (node (lf 6913024039) (lf 7305757406889440149516) (lf 6913024039) (lf 6913024039))) (node (node (lf 1171595) (lf 3277117) (lf 1171595) (lf 1171595)) (node (lf 3288719375) (lf 131956429316192) (lf 3288719375) (lf 3288719375)) (node (lf 15906480269) (lf 806222407751811080) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735759) (lf 9445426601454356086804) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6641530511650192507012) (lf 3342703) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 1135009370343440442) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101255833) (lf 15839158380) (lf 15101255833) (lf 15101255833)) (node (lf 2040055) (lf 12617121852) (lf 2040055) (lf 2040055))) (node (node (lf 51129237020685) (lf 878307490654584856) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 7822320292945868685340) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001951) (lf 6493992579054663139336) (lf 53332690001951) (lf 53332690001951)) (lf 115457138711704186634616894))) (node (node (node (lf 10000343173) (lf 3277077) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1144021519816441908) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 178126521434116) (lf 8265006138411358617658) (lf 178126521434116) (lf 178126521434116)) (node (lf 6912811049) (lf 6493920524759159963662) (lf 6912811049) (lf 6912811049))) (node (node (lf 9961593105864873598982) (lf 3227975) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071953480082833550) (lf 138554572824700) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14966972559) (lf 98415686582284) (lf 14966972559) (lf 14966972559)) (node (lf 1153054011731837104) (lf 8117360107336654782484) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671546503) (lf 3416479) (lf 10671546503) (lf 10671546503)) (node (lf 1564851) (lf 1117015862554853472) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 108863664291910) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8523833403) (lf 17180917840) (lf 8523833403) (lf 8523833403))) (node (node (lf 990878240020267148) (lf 878307490923020316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 139100906021045) (lf 9150593952646429409308) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 8191246156226359771144) (lf 140202699579551) (lf 140202699579551)) (lf 2105473))) (node (node (node (lf 11208302727) (lf 3178789) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222821) (lf 1035935129564659776) (lf 101716705222821) (lf 101716705222821)) (node (lf 598087) (lf 1135039060378615872) (lf 598087) (lf 598087)) (node (lf 16846266603) (lf 108861181181966) (lf 16846266603) (lf 16846266603))) (node (node (lf 96766755192972) (lf 3359063) (lf 96766755192972) (lf 96766755192972)) (node (lf 106114751783057) (lf 1144000076923781148) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 1062947927880466446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 10335420442) (lf 2056403) (lf 2056403))) (node (node (lf 12416393365) (lf 92368641548328) (lf 12416393365) (lf 12416393365)) (node (lf 4362543129) (lf 6198817663272125448220) (lf 4362543129) (lf 4362543129)) (node (lf 14832853147) (lf 8190984947447971807240) (lf 14832853147) (lf 14832853147)) (node (lf 68726792364093) (lf 999889283538616356) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218076303) (lf 878304192522305566) (lf 122606218076303) (lf 122606218076303)) (node (lf 4362592315) (lf 8412616104405159706654) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 639588118269378572) (lf 15101321437) (lf 15101321437)) (lf 141304358969537)))) (node (node (node (node (lf 1161947396767268868) (lf 3195139) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 10773348921001831055364) (lf 1035935127954047016) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9371810785588751483038) (lf 1080989266169593896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7852630117) (lf 103363488743436) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111941) (lf 3424565) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906250893) (lf 1117009268907638868) (lf 15906250893) (lf 15906250893)) (node (lf 1695939) (lf 9298185957018279116896) (lf 1695939) (lf 1695939)) (node (lf 16980484301) (lf 8781541969884674048014) (lf 16980484301) (lf 16980484301))) (node (node (lf 83418980840616371454885892) (lf 3178857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466515) (lf 864786795630952494) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 13289021510) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 129753378816036) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043492070650799079562) (lf 16107724944) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94905178124558541550665754) (lf 7084360458003596869660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 8707556831907562078216) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527037) (lf 999920069864292432) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 3154452519) (lf 1144021519413788718) (lf 3154452519) (lf 3154452519)) (node (lf 141300197695665) (lf 7379562419573154644020) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526599) (lf 8707754992490189996044) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 17985282052) (lf 3440961) (lf 17985282052) (lf 17985282052)) (node (lf 7449600047) (lf 1035953271707844708) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 806234502379896840) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017742) (lf 108861583835156) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 7822230220957683957892) (lf 3539315) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 1116998270368809024) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239497) (lf 15973376110) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 130854501072956) (lf 2039929) (lf 2039929))) (node (node (lf 10478164998020038606860) (lf 1008913529116033048) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 68723839311925) (lf 1080973872201269276) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 8117306057544056471560) (lf 69825364418591) (lf 69825364418591)) (lf 141304358985919))) (node (node (node (lf 11074183301) (lf 3490073) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 963877535123947578) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630687899719) (lf 9298023806540972556346) (lf 56630687899719) (lf 56630687899719)) (node (lf 8120770601) (lf 8117234003248553295886) (lf 8120770601) (lf 8120770601))) (node (node (lf 113811198828687) (lf 3195211) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 1144052856904466556) (lf 1450033) (lf 1450033)) (node (lf 1513262256791076936) (lf 1071955127001006092) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 958547) (lf 891794095449096212) (lf 958547) (lf 958547))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 131956697333860) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 135804450734160) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 140752253354076) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282651824268) (lf 963877533110681628) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953559221) (lf 1080989265364287516) (lf 12953559221) (lf 12953559221)) (node (lf 9371954918371161194654) (lf 990866690986868744) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023808609))) (node (node (node (lf 13355835527) (lf 3326245) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 1144021520621748288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 4899528713) (lf 9371909869724328706120) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 129751902421006) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 3539287) (lf 1812111379) (lf 1812111379)) (node (lf 11879653521) (lf 1008893187614048286) (lf 11879653521) (lf 11879653521)) (node (lf 7852499029) (lf 792714906264010772) (lf 7852499029) (lf 7852499029)) (node (lf 1728691) (lf 130852219371546) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 98965711314996) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 8412426952121298173980) (lf 8120639513) (lf 8120639513)) (node (lf 14698569883) (lf 6493893499862860808200) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672121417788) (lf 8191345250811324891172) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 855771350710796430) (lf 963877533244899358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228341807) (lf 6862999535715749363752) (lf 4228341807) (lf 4228341807)) (node (lf 140752589668572) (lf 8781289767206029213708) (lf 140752589668572) (lf 140752589668572)) (lf 141304224751857)))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 1144021519011135528) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 1117024660258488360) (lf 70922862567473) (lf 70922862567473)) (node (lf 134706081079461) (lf 122055186694156) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 110512261243017) (lf 3408183) (lf 110512261243017) (lf 110512261243017)) (node (lf 15906349197) (lf 1026938375871692886) (lf 15906349197) (lf 15906349197)) (node (lf 1794243) (lf 1080990369707769956) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182222) (lf 8191345238716696985614) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 837768496401563700) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430036119) (lf 1466448) (lf 14430036119) (lf 14430036119)) (node (lf 16443547861) (lf 108863462883376) (lf 16443547861) (lf 16443547861))) (node (node (lf 1286173) (lf 138551552508028) (lf 1286173) (lf 1286173)) (node (lf 1126004373065261234) (lf 7084387479601361141788) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265136760400524181660) (lf 103363220307976) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445872513900345000124) (lf 1071978764487606352) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (node (lf 11745435815) (lf 954870335466537012) (lf 11745435815) (lf 11745435815)) (node (lf 1153027620231151792) (lf 9150449850652492824628) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1108012517094375590) (lf 1062926485121794060) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10537279629) (lf 3178821) (lf 10537279629) (lf 10537279629)) (node (lf 131403519221927) (lf 1135032463510175844) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302181903) (lf 135798813491208) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762097385646) (lf 129752305074196) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838675991) (lf 3424633) (lf 5838675991) (lf 5838675991)) (node (lf 466967) (lf 131954818285640) (lf 466967) (lf 466967)) (node (lf 14295834777) (lf 846775147242684452) (lf 14295834777) (lf 14295834777)) (node (lf 17249018041) (lf 122059079008326) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506572230805) (lf 1135014318682636312) (lf 121506572230805) (lf 121506572230805)) (node (lf 11658900736126696767516) (lf 8412670146501176623132) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 105785658228184424395685918) (lf 9445471630853560107016) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 140204578824415))) (node (node (node (lf 2617319431) (lf 3244315) (lf 2617319431) (lf 2617319431)) (node (lf 31338833158153) (lf 1116999922454822970) (lf 31338833158153) (lf 31338833158153)) (node (lf 127007083520135) (lf 8412616123096857378880) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 6936669404126758780942) (lf 7449976939) (lf 7449976939))) (node (node (lf 7600842271574581174410) (lf 3342667) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 167130062790696) (lf 837755302262030364) (lf 167130062790696) (lf 167130062790696)) (node (lf 5839167571) (lf 9530433550) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1071938082557263892) (lf 2056437) (lf 2056437))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023575) (lf 138554572406908) (lf 2023575) (lf 2023575)) (node (lf 8255168603) (lf 135805658841168) (lf 8255168603) (lf 8255168603)) (node (lf 16846250171) (lf 130857722298476) (lf 16846250171) (lf 16846250171))) (node (node (lf 52228882915343) (lf 131951865454620) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980123837) (lf 1080990364875931676) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 8707854069482969071624) (lf 1843297) (lf 1843297)) (lf 70926889590849))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 828759099802173576) (lf 1026930679290298440) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 1080989268317077576) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517284) (lf 6936714440123032567822) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 783718703803252776) (lf 16174686353) (lf 16174686353)) (node (lf 14832804051) (lf 12013748250) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 8781442897289941483546) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404369013426501156891) (lf 105562781081664) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622837) (lf 6862945485923151052828) (lf 16711622837) (lf 16711622837)) (node (lf 53332555817045) (lf 81372987424776) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224768221) (lf 8707755012281399296048) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 999903581552427150) (lf 131954482855966) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8523341871) (lf 7084387486198430908456) (lf 8523341871) (lf 8523341871)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (lf 141304224555201)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 12148088997) (lf 900827139535339566) (lf 12148088997) (lf 12148088997)) (node (lf 11806492703664705601592) (lf 1080969475362652206) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260004) (lf 7305649320498383061004) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 7379454317793297612932) (lf 3359035) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129754989985932) (lf 1135024766928781398) (lf 129754989985932) (lf 129754989985932)) (node (lf 1925259) (lf 1144046262183510118) (lf 1925259) (lf 1925259)) (node (lf 110621361574202983892762670) (lf 6936669407425293664276) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 117108525703317) (lf 3162479) (lf 117108525703317) (lf 117108525703317)) (node (lf 93091568007182266614972436) (lf 864793392700719162) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868629) (lf 16577691740) (lf 16711868629) (lf 16711868629)) (node (lf 991351) (lf 129754184122416) (lf 991351) (lf 991351))) (node (node (lf 33537051025421) (lf 878288798956634136) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548349) (lf 8265006121918684200988) (lf 1548349) (lf 1548349)) (node (lf 9298167940976408625308) (lf 122054918258696) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 2089087))) (node (node (node (lf 2483200005) (lf 3293455) (lf 2483200005) (lf 2483200005)) (node (lf 15503515811) (lf 1035935128759353396) (lf 15503515811) (lf 15503515811)) (node (lf 1728707) (lf 9371846808334429126708) (lf 1728707) (lf 1728707)) (node (lf 6913040457) (lf 8781650055176219508748) (lf 6913040457) (lf 6913040457))) (node (node (lf 1171471) (lf 3293509) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1135033563021803622) (lf 131403384938639) (lf 131403384938639)) (node (lf 14966972615) (lf 806234502648332300) (lf 14966972615) (lf 14966972615)) (node (lf 141303419363505) (lf 738671708118220820) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268893319) (lf 3187075) (lf 10268893319) (lf 10268893319)) (node (lf 1564857) (lf 1008922874427998292) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 1112511164757819428) (lf 16711950489) (lf 16711950489)) (node (lf 8389615723) (lf 14764703824) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572181645) (lf 878294296783290396) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187741) (lf 9150548916650155622428) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025097375) (lf 8117414143935113560072) (lf 123710025097375) (lf 123710025097375)) (lf 9445881521099734106302))) (node (node (node (lf 4764852231) (lf 3490077) (lf 4764852231) (lf 4764852231)) (node (lf 3288670217) (lf 954870336271843392) (lf 3288670217) (lf 3288670217)) (node (lf 8486466154191170060422) (lf 1080987068756918336) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876643) (lf 8781343811501069385742) (lf 876643) (lf 876643))) (node (node (lf 97316511015049) (lf 3293521) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686383) (lf 1035913685866692636) (lf 16174686383) (lf 16174686383)) (node (lf 14295916691) (lf 846775145766289422) (lf 14295916691) (lf 14295916691)) (node (lf 2056439) (lf 90170288537626) (lf 2056439) (lf 2056439))) (node (node (lf 10268893333) (lf 85771571781660) (lf 10268893333) (lf 10268893333)) (node (lf 3825639465) (lf 1144052853481914492) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 6936606350433440595976) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889607261) (lf 8117360116132747804708) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 10551960982613777367054) (lf 1135014318951071772) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 139100905971869) (lf 9298275991627431346204) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313297) (lf 8781713103371979554824) (lf 70925010313297) (lf 70925010313297)) (lf 141304359002361))) (node (node (node (lf 9740205143286557491204) (lf 3457327) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 163834346553390) (lf 1117002671837872200) (lf 163834346553390) (lf 163834346553390)) (node (lf 876623) (lf 1080990367828721736) (lf 876623) (lf 876623)) (node (lf 16980484331) (lf 8781388847497343172622) (lf 16980484331) (lf 16980484331))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 900812294115098664) (lf 132504104607889) (lf 132504104607889)) (node (lf 16443416725) (lf 16577232932) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 1062934181703188506) (lf 8389566549) (lf 8389566549))) (node (node (lf 102815008792731) (lf 116561319952468) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416524441) (lf 7895963154052764991516) (lf 12416524441) (lf 12416524441)) (node (lf 53332555767837) (lf 8707529810309797806088) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067049149) (lf 8781650074967428808752) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11208532131) (lf 878300894658461736) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 1080969474959999016) (lf 12953575583) (lf 12953575583)) (node (lf 8634112179769926238370) (lf 84671790792716) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141303419248833))))) (node (node (node (node (node (lf 155655) (lf 9482770504547611443392) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 963877533915988008) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 9298059825442386935848) (lf 12819226783) (lf 12819226783)) (node (lf 893029) (lf 9445426597056309575692) (lf 893029) (lf 893029))) (node (node (lf 92919001325703) (lf 3326257) (lf 92919001325703) (lf 92919001325703)) (node (lf 15906250917) (lf 1026937276360065108) (lf 15906250917) (lf 15906250917)) (node (lf 1794253) (lf 1144046260170244168) (lf 1794253) (lf 1794253)) (node (lf 16175177933) (lf 7305757407988951777294) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482931) (lf 1134999474738790440) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 12617932860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 11006509092) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 125357412974692) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228358203) (lf 9150341751067296202780) (lf 4228358203) (lf 4228358203)) (node (lf 12839492374438441861148) (lf 693629114774667272) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 1071965570347958342) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597587) (lf 3326217) (lf 1597587) (lf 1597587)) (node (lf 15369412773) (lf 131954482987054) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744817) (lf 1144046258425413678) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 8117414146134136815628) (lf 7449927751) (lf 7449927751))) (node (node (lf 1269899) (lf 3350935) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1117015865977405536) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 9127223304) (lf 1695823) (lf 1695823)) (node (lf 140203907735727) (lf 90169885884436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 900825488254632000) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711868617) (lf 15838666860) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 120958896275516) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569877) (lf 900827138058944536) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 8265042150715703230492) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701855) (lf 6936714436824497684488) (lf 69825498701855) (lf 69825498701855)) (lf 115457138711701987074490430))) (node (node (node (lf 11074084997) (lf 3375385) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 878307492936286266) (lf 1384489) (lf 1384489)) (node (lf 178127595175940) (lf 8412580091001303466042) (lf 178127595175940) (lf 178127595175940)) (node (lf 8121000009) (lf 6936642382528994508814) (lf 8121000009) (lf 8121000009))) (node (node (lf 87420906365063) (lf 3293511) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071961176731410574) (lf 139654084452478) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16040714383) (lf 76973800554508) (lf 16040714383) (lf 16040714383)) (node (lf 140753663541424) (lf 8191147083631627206676) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14429708439) (lf 3441021) (lf 14429708439) (lf 14429708439)) (node (lf 1466535) (lf 1135030261064368224) (lf 1466535) (lf 1466535)) (node (lf 1117010369560772760) (lf 135802974240838) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114833147) (lf 122060555403356) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873428) (lf 900805696709787676) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685107357) (lf 9298167905236374257692) (lf 12685107357) (lf 12685107357)) (node (lf 140202699514015) (lf 8707754990291166740488) (lf 140202699514015) (lf 140202699514015)) (lf 70927023841401))) (node (node (node (lf 13355786375) (lf 3195173) (lf 13355786375) (lf 13355786375)) (node (lf 97318121808009) (lf 131954483134528) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528713) (lf 1144046259633373248) (lf 4899528713) (lf 4899528713)) (node (lf 16040943843) (lf 9530114062) (lf 16040943843) (lf 16040943843))) (node (node (lf 96766755192968) (lf 3408215) (lf 96766755192968) (lf 96766755192968)) (node (lf 132504104607919) (lf 864777999537930270) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 12013699092) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 120956614574106) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 107213659177000) (lf 12416393353) (lf 12416393353)) (node (lf 8120705081) (lf 7379409283991684235292) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 8707493781512778776584) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419804) (lf 1062939679261327396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365592731) (lf 878307491057238046) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362592303) (lf 9371846796239801221150) (lf 4362592303) (lf 4362592303)) (node (lf 141302345490653) (lf 8117206980551277395980) (lf 141302345490653) (lf 141302345490653)) (lf 141304358904033)))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 131954482937896) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581121) (lf 9150611973642008690728) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 108861046964236) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001391241) (lf 3506485) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684927117) (lf 1135023667417153620) (lf 12684927117) (lf 12684927117)) (node (lf 1794255) (lf 1117024664016584800) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 9445624756539425865742) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 900815592649981998) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 13288529990) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 130852890460196) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539944263818) (lf 136349106659448) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001394393243) (lf 7379508363183486566428) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218653) (lf 8781343808202534502408) (lf 139103322218653) (lf 139103322218653)) (node (lf 139104664395965) (lf 1062970465587003472) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3260685) (lf 872488965) (lf 872488965)) (node (lf 6912548903) (lf 878304193998700596) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118384) (lf 8265006135112823734324) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 8781541968785162420236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 17985404941) (lf 3506497) (lf 17985404941) (lf 17985404941)) (node (lf 7449468943) (lf 131956697292900) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 846775145363636232) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762366017710) (lf 9932767252) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309060) (lf 3252619) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 1135012668878323776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950549) (lf 15972884590) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515448) (lf 140750105870396) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10478164998020038557708) (lf 1026927927625547800) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 68723839311901) (lf 9150485866255372320796) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664186958) (lf 8191093033839028895752) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304358887647))) (node (node (node (lf 1105927) (lf 3522841) (lf 1105927) (lf 1105927)) (node (lf 2751782921) (lf 1008913531397734458) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504854519879) (lf 8412616119798322495546) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1621351947657871400) (lf 8707529813608332689422) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 6420178585566483398790) (lf 3244363) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622121) (lf 711654512695427100) (lf 35737416622121) (lf 35737416622121)) (node (lf 184723389923400) (lf 1112519959240359948) (lf 184723389923400) (lf 184723389923400)) (node (lf 1007699) (lf 8117459186528457113620) (lf 1007699) (lf 1007699))) (node (node (lf 10330428896601853558792) (lf 3408255) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2023615) (lf 1135032460087623780) (lf 2023615) (lf 2023615)) (node (lf 6376104027) (lf 135804584968272) (lf 6376104027) (lf 6376104027)) (node (lf 17114816747) (lf 129757271130206) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 9150611967044938924060) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161129118) (lf 999873890375827464) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023808577))) (node (node (node (lf 13355901063) (lf 3162411) (lf 13355901063) (lf 13355901063)) (node (lf 828759099802173604) (lf 954873085252239432) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 663625) (lf 1080987069293789256) (lf 663625) (lf 663625)) (node (lf 1639378441399517284) (lf 130851414065166) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 82814444134824463330082835) (lf 3490139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174686377) (lf 1026907586123563038) (lf 16174686377) (lf 16174686377)) (node (lf 6241820693) (lf 98416223453204) (lf 6241820693) (lf 6241820693)) (node (lf 9224480056518695862450) (lf 738675006653104154) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 107214464483380) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 1080950782456741916) (lf 12953526453) (lf 12953526453)) (node (lf 16846119067) (lf 6936615357632695353352) (lf 16846119067) (lf 16846119067)) (node (lf 114852565098911132447113276) (lf 8781713118765142343716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 1008913529518686238) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228341791) (lf 7084360464600666636328) (lf 4228341791) (lf 4228341791)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (lf 141304224751809)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 125905424130211) (lf 878300895061114926) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862534705) (lf 1135039058768003112) (lf 70922862534705) (lf 70922862534705)) (node (lf 134156258156770) (lf 129751768203276) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 6198790635083801870468) (lf 3424567) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103365905514636) (lf 1035945575126450262) (lf 103365905514636) (lf 103365905514636)) (node (lf 1925315) (lf 9150621013826612281444) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 8781650056275731136526) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 117110136283283) (lf 3260781) (lf 117110136283283) (lf 117110136283283)) (node (lf 93089501971846011145191444) (lf 864790094165835828) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 974928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 11811815472) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944730714125) (lf 139647641542782) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1080966175619760156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298167940976811344028) (lf 108860778528776) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445872513899808129212) (lf 1071986461069115472) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3211535) (lf 1409392645) (lf 1409392645)) (node (lf 11342766215) (lf 963877534721294388) (lf 11342766215) (lf 11342766215)) (node (lf 1153027620231119024) (lf 9298023803242437673012) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720617126) (lf 1071933684510752780) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13758505101) (lf 3195205) (lf 13758505101) (lf 13758505101)) (node (lf 105015240155279) (lf 1144039662764933220) (lf 105015240155279) (lf 105015240155279)) (node (lf 7449862223) (lf 1062947927477813256) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 130851816718356) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080563219) (lf 3449251) (lf 2080563219) (lf 2080563219)) (node (lf 516119) (lf 1117002668415320136) (lf 516119) (lf 516119)) (node (lf 16711852185) (lf 891811143516471332) (lf 16711852185) (lf 16711852185)) (node (lf 1153058410315284664) (lf 129755660517446) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 1144021517937393688) (lf 103914386186381) (lf 103914386186381)) (node (lf 11658900734477227950108) (lf 9150539909450900865052) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 123710025195679) (lf 792708306576998408) (lf 123710025195679) (lf 123710025195679)) (lf 140204578824383))) (node (node (node (lf 4764803079) (lf 3277083) (lf 4764803079) (lf 4764803079)) (node (lf 3825541157) (lf 1135014320964337722) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093634) (lf 1080973874617188416) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 893035) (lf 7305604285601620901902) (lf 893035) (lf 893035))) (node (node (lf 7600842271574514024582) (lf 3178833) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702697) (lf 864776900026302492) (lf 11879702697) (lf 11879702697)) (node (lf 6107603027) (lf 16577052686) (lf 6107603027) (lf 6107603027)) (node (lf 2007267) (lf 8191345242015231868948) (lf 2007267) (lf 2007267))) (node (node (lf 1261038683667218440) (lf 3309953) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 9076653869361316282518) (lf 139654084034686) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087579) (lf 140754065293392) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 140753327095916) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882882575) (lf 131954482839580) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 9150620974244193681436) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332690051153) (lf 8781641045777941495816) (lf 53332690051153) (lf 53332690051153)) (lf 70926889394241))) (node (node (node (lf 22541666164743) (lf 3309867) (lf 22541666164743) (lf 22541666164743)) (node (lf 828759099802157192) (lf 1035937878545055816) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490512009) (lf 9150611991234194735176) (lf 13490512009) (lf 13490512009)) (node (lf 200119438647396) (lf 7305649321597894688782) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 10403111059) (lf 3162463) (lf 10403111059) (lf 10403111059)) (node (lf 106114751733905) (lf 810740301567524904) (lf 106114751733905) (lf 106114751733905)) (node (lf 14295916693) (lf 11006271524) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 8117414153830718210074) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404369013426366930962) (lf 107215269789760) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12953526441) (lf 7084306414808068325404) (lf 12953526441) (lf 12953526441)) (node (lf 68725718605909) (lf 6051198663690790535176) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224768189) (lf 8781541988576371720240) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1335331) (lf 1116999920575774750) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 7379535391378320605224) (lf 8523341855) (lf 8523341855)) (node (lf 15772475619) (lf 8117234002149041668108) (lf 15772475619) (lf 15772475619)) (lf 141303956250849)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 11342749829) (lf 954870335063883822) (lf 11342749829) (lf 11342749829)) (node (lf 11806492703664705601584) (lf 8412616113201252728878) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 134156258156708) (lf 738667310071709708) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 7379454317793767399558) (lf 3473723) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129754989887628) (lf 1144031966183538774) (lf 129754989887628) (lf 129754989887628)) (node (lf 8634058124478226382986) (lf 1135043461646352504) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 140203907735787) (lf 7305604288900155785236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516071190661) (lf 3211631) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 900822189719748666) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 14899634270) (lf 14430150809) (lf 14430150809)) (node (lf 1040503) (lf 130853695766576) (lf 1040503) (lf 1040503))) (node (node (lf 51129237069837) (lf 878294296514854936) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 9150449837458353291292) (lf 35738222026805) (lf 35738222026805)) (node (lf 1826911) (lf 129751499767816) (lf 1826911) (lf 1826911)) (lf 70927023726687))) (node (node (node (lf 172037) (lf 3326223) (lf 172037) (lf 172037)) (node (lf 11745419399) (lf 131954483036212) (lf 11745419399) (lf 11745419399)) (node (lf 1859779) (lf 9298167918430513791028) (lf 1859779) (lf 1859779)) (node (lf 6913040425) (lf 5682263785514463297550) (lf 6913040425) (lf 6913040425))) (node (node (lf 1216014782356905990) (lf 3342661) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131404458745999) (lf 1144040762276560998) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040714439) (lf 1112479277309526028) (lf 16040714439) (lf 16040714439)) (node (lf 141303419347121) (lf 8117306064141126238228) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14429659287) (lf 3219847) (lf 14429659287) (lf 14429659287)) (node (lf 1515687) (lf 1135023663994601556) (lf 1515687) (lf 1515687)) (node (lf 16711753881) (lf 135801497845808) (lf 16711753881) (lf 16711753881)) (node (lf 8389615707) (lf 14898937936) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 878297595318222876) (lf 121508719730837) (lf 121508719730837)) (node (lf 139101174472891) (lf 9371909845535072895004) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 8781496930589865377800) (lf 140202833862815) (lf 140202833862815)) (lf 9445881521099733975230))) (node (node (node (lf 4764917767) (lf 3408159) (lf 4764917767) (lf 4764917767)) (node (lf 97318121824421) (lf 963877535526600768) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 9298167925027583557696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007723) (lf 90169483231246) (lf 1007723) (lf 1007723))) (node (node (lf 97316510998665) (lf 3342673) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751783081) (lf 131951865495580) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 98415820800014) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 96767358402586) (lf 2023635) (lf 2023635))) (node (node (lf 10268893321) (lf 107212853870620) (lf 10268893321) (lf 10268893321)) (node (lf 3825639449) (lf 9150395792063801491480) (lf 3825639449) (lf 3825639449)) (node (lf 14967087323) (lf 7305541231908302716936) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492573) (lf 8191147092427720228900) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 1144021518205829148) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091037) (lf 9372062967922403770396) (lf 16980091037) (lf 16980091037)) (node (lf 1585337444088922204) (lf 78074720927756) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304359002353))) (node (node (node (lf 9740205152082650513412) (lf 3178801) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 163834346553378) (lf 1135017070347386952) (lf 163834346553378) (lf 163834346553378)) (node (lf 876635) (lf 9150620998433449492552) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 9445471634152094990350) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (node (lf 8855301943827497287824) (lf 1008898685172187176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 134705007206549) (lf 11811577904) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 1071941381092147226) (lf 8389566517) (lf 8389566517))) (node (node (lf 120407194837147) (lf 117660831580246) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622825) (lf 8264898035527627112476) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 84671522357256) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 8117459208518689669180) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15235063971) (lf 878304193193394216) (lf 15235063971) (lf 15235063971)) (node (lf 17114341567) (lf 8412616109902717845544) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 6936669403027247153164) (lf 1876069) (lf 1876069)) (lf 9482770506747171700960))))))
set_option maxRecDepth 524288 in
private def p34631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ef4707510f83ca3b8a886c127079e04aa42bc92110ad442e49e885122130e240ba49278d7a1aca09bc17502ee04dc49381dca20f14442e451058eee1e0c377510385821ada807c253201d43064888919127a23f44288831218143ee87d80ac9f7b1d940d486731f7a02ba880c485091643fe186830b005543f605590fb9f7a19ca806c02f04ba403287cc8090d4e200a442c8fd110943de01d90b8a1eb00dc0588fbd0ce1174647e89188b9b174424785cca1e7124424c85caa1e31a9434f849e91271c9c20288928f7f1c9c3df439387921d343c9432b86120f04196832b0726013410c80f3005543be1bf8274a1db0c1c08d83730659437e18490dea1d7182c7f8483583f23eea410c835127a2082874ce0b033e3c6246ac8d50901439e45b88d8a1cb00ec871c0ad099a438641988a711bd437e2018392a1bb0ffc21850db80fe20964978824a10f421c4a550d9906e435e49f8912a09b413418d50d587fe1fa421b50d38a4a174a1c6c30302da0e32868c3030719433e0728974a19b0d0419e81eca19725344a550c98aae07540b950c7869a10da862c0ed02e5430e85b80aca18302ac0018172916f24fc45b50bf9182244285ed01b088d42e685c80aaa17713ec2ca50b9888a42de41988a7117d42d6462892f107142ce47b893d11ad22c645888b3129142c60b18098911b24dc44650af814a0392856c107063522764a6889ca157101c16050a985f60392853c0a7014a028c70a8dfd03aa377a4cbc975131e1f3c4cb4239847218d2852c7270b721efc1a685169033206418d50438e4a410a851c5110b95428633f86c8a13f13d437742cb88121a9c11a82caa13b0c1c1b88713043a0caa84dc72506fe410a84cc4090d61425e1a5833d04e942560b1812a8e6f1c941bf8736a1271c9439b508582123b2a831c1210b29239684388e4924f0ce449388609c0b069c702503ba0c640ea448c4052109207640e889086370c0418d50918e4e1d1c3dd48e1928a2382847c4631c21418e07e80a70146418a846d07902a9422e0998156a1130c1c1e8836f0e260cb2827c729209d421e4a68930a10b029c18487530735420e1148296a10304242be816d1d4541fe456907d926e24d283dc15720f3206c49c4331860e0cc283bc6a70589417e053830920bd41d6183836f065941ce342829ca0e33a640ce8eaaa0df222c49941f3881607b20f7c1ef069a07ca836c2f50d9141ae2328e0ea0c7418c0d29069833637f281dc0a7014640ea74ece9d033e3b2a833c3891dd1419640e88b0a07740ec74c5063814e028c7098eb1032e3b9a830c5f50c2d41168228156909724dc425505f87f20e4a82ec6850f2d416e04b8478a0b31c94384904f067e1cda82bc7250e1a0dd439b5055820e054a829d031108d41464458848a09f17d431a504d9156222e4a2888aa0970d0419e80a7014a07b2449c7530f7d207e40f88930671206644588191092054a824c07908ca35e2823c1531f9b0ce47e688469fab3f5408c5045909624dc45650438e0e1cda820c6e706ad40fe3a386eea07b22a420c503b9be221360cf8eb09037206c4264faf86123eba81cc3090e4e1d4c3775037860e0caa197c307065d40d60b1809c9f5f1d4c7d750338cae19ca818c94d11c90b1e3a387bc858b0b141a582c6a05f07f41224845924221125f7c56503191e6e18483950dba0d5a194c30706511e5e3cd86d50f2d2dde5bb8bef074a2fd2816c3090e9a0e62815c36706c22fba814c3090725409e38887988c3f0f9c21083391f9a22a230cc729047a17e431944398c321b5c30f443588720cf421a4ca1867a0d2c1394c9f98c6327c3e58ca0a04b1c5430b502386fa09d2810c0a3009202ea80fc42d084e0d5a80ec51108b1243e45e864f102f205c487501b922a406649788b8a02f0ddc13a9015869610c2285c7230a15404e2518049037a02ea43dc2b1067221ec493c937112d116e21d845a90fb249c43e4277847218da138c271067e09da808c0a501a5403e01c900d815a0b44805c82b127e2202804c0a501a2034c04d8099028e101c1be8fb08b7716ec0f85007927a21ba802c829116a111427380b1032a166a801c607006a111a800c0ad102320b440888b9088d3ffe30386709ffb248447a4ffb8c1e111a7fcc60f0082111a7fbc23d04761ac243bc81710ed3fd6330849e9fe723f445e4ff18082111c1078fef917a21ae47e886a9fdb159c3774871927e21c27f5c2a901813fa60608fbf9f7e21c27f3c56b093d3eee01c8fbb01593f9602082511fc7119c02b807e9fc3196c153827a9fbf0104129860b04193f7604d80991fb70df41374fd986f210da7ebc5071fab1b444738fd3928a24a2460c93d11813f4632b86709f9f0ce44448fcd929a224a7e5c26701353f26437893d10513f1e02e80c09f8b24f441a4fc3927a21427e0c8531f7f24fc41b4fbd923223f44184fbb841a3ee64168869925e21a27dbc335066e10727dac57b0dfa1daa482c9071209046626a8506821f043c08c802a9f67130c35a4fb18e5208e41ab4faf880a0e6a7d6c4050ea60e5a7d5c4c701ad3ea61f484209f4f090431c4fa5993618fc60a4fa38c7a320a618c36106ce30c27d0c517027e152a7cfc0b50399322e39087231915306e1f283e718353e761ad839f0835087e109821f00552d7e1ad836516bd) (ReplayFast.packedGroup 6 0x1ec415f86b291730ff445c81f4872f0c242018396923324640d481a11bf92466709819d1dcd245e37186690c6a1ada489cb3116521f34596490386120e5a45cc341085d2296187812a910f11f47f94851914e221a3d3c5e52175104e1348161012d104612e8fe2810702d4578407b810612a403d8f24876f24a4368407b810612c42548f3f010601ec2548f40876b05dc005827e826f01240d880f3025901ee45c8083096a12a423e847b1e7a399c3b286731222244c48b893d127e24844288823114a23d403d81cf03ca3b940d0910880f7020c25484b51cce22e479e89190146129c09b807b076a0e141c48ee50ad6063c0c98019016a034209bc1950342069c77291271d5d01ee04184a909663d0c20a8f450f5e10442098d1711723cf448c84b1094e11ec2c4858709ce17542e7856b0ad201ec2f0890311fe24dc4a6893512961e9c5f08bdb0fda1e645ef86f10e5d01ee2548ee50822104c25384b51cce44a46cc80571a26345c258847b038e01241c483b7026e05dc187824d01d6000c03d812a9233020c25488b91231218e4838862923311f47a08f3d1f7a384245cc083096212a479f85e5010612d42548e011cce12c42548f3f09523d042af89190952129c23e8f450ec210543398913122a245c49f892f1242220445c88a51cae079477284a90946129c16982a3225a39240ca8d990b2a139c23391249caf44a472b8d98923312d425491711cce12a4052847d1e823d1470887610ce6246447e8831015e06540ce81a31dca44ac7574e01810612a47a08083096a12a47008e931cce12c42548f3f08fa19cc488893d10a212cc25484a71e8643ec0e781e51dca443c757819921893a4e04184b5095245c4733808308fa38043398e930952129c87d81cf03ca3844772819d21813a4e25984a91e85380604184b3096a12c425484a70eb644e42518e011d223a4c2af915c9c0344e43ad80831c0245c625484b11e7d380625184b30952380289cd1390105380616684a71e8638040f290faa27312a489c8e10a2df00ec3039000a2db16148b5c8f311b14586489893f11b1380605290fb03d64582041ce011e4502060418001010145a61a6842ea17b3ffc30390bca2cf102c3df4843925e210a8b2c0ed02ed458e428915b927a22d27f9cfff0c0e24647f9844291d324dc4744e8f846a0b0a1cac309072938067008f309c93018406c90109c0339247008f370eca3cca700c4ab1c023cd2746c0610086036404d4e8b8bd61662700ce01094612b42578e490eb6129c2af915b1d163a343b08e8f0bce457687d87af0b32164c2e481b9028e07b41fe9110a2b712b47008e490eb6456c0f581e522ba128c05182cd094e3ce479d91618abe179c3d785930b921cac26c851d09f2200c217833b22be127c21f86ef20521d628afc6690cce1bba8adce4922b645763b08f36a2b7129c8ad90fb1e75456e2568f389d1311d4744515990ea215c0ba5157874609f289cc03b08fa455c05651118a3a200a700ce01095e3cc2700d1111e6244e47008f36a27344e47324e0188fa38048ad8de2a2233cc42558f349c0339243b09111039e07947009158a2b7455c057515988fa3ffa8abc83111fa24647ff5155804e127a8a9c14d024d45463dc85cea29f1b5c3718798a29b1ebc359514b8e9a0e528a4c43f0ddd01ee0a6807aa28f15ac2e748a3927e228a8a2c379085d450e2ec8586a18311ec8605141864204aa89dd0071221442e0b08356a18b11ec8624e019232442c47e8e01106202ba724ce491e6144ae0f2912aa273029489c81e51dc6067470751399c1e06540d4819d03463ccc771912b1d5944de49088a4a25b0e241da4833914e20ca724ce49095e3992892c035088939267248f22a21f157c25181bd0bce42ea724c4ab1e6a44dc724912d039e11ec892910f227624442af84a3127a21441c481750bca06540cc9138a27f2204169513d90de24f443f510b88f6442c48851379c92073c253847b224a365c887891100c224f4437913720220364707819d218123ce49f88f2a27739240e7847b224a443c79989110342442a89cd0bb1d5944b679b912d1c1d39267248f22a2630e245924e8984ba01fa724c4af1c92129c88880a91d1212b472484ab094e3cec79b91251e6a3ce43d78915122e24bc49088b911ea44c42f485cea263129c2558f35095a3ce43d791311e6611ec2b58ee30342161c2649002a26f11f4151838904f944d62af85cea267018407450fb8abe1ebc87d5111895612b4253847d1e763cd479c91110f5e3ccc898c55f21f7179c2e74e899cca383c8948d969c9312bc7328e4908fa3cdc3398913127e129c744912921f636ea894c0a300c2036406850fb81462204253841505a60a8c06a80d91b2d3a26791847d1e6e19cc489893f11023a1e20a8e5784ba0b52724c47d1e6e19cc48c88fd106212bc8948de31d0e43ec0578fbd033a00dc0ca8e891cae3924897c0a7225544a623e8f370ce6244c49f8881094e44a2895c0f317dd44a6052912b00c244a406b512d805e43ea895c0a5059a03a406a912985460b4c20a8f22a24f03cc2b5818ca24b11f43398f36a24700bc056512189a6447e16a911d910a237287dc47d21f5446e39587270ba5446639587270b91445e1a386eb0c65445601a860b04b2243e4878446a22700bc03f51119e6e)) (q (ReplayFast.packedGroup 6 0x30a91bc43b246d40d60229034a4ab011c04c809d04ce0392929c15b06ad49460388356a49f03cc926c045249713ec0b18126a493100c1ca52478a1a1392922c4a10f1613fc2cd52438cc23f9e0538fe6a483166c0c8923f880622ca91ec2591fc548ee40880aaa47321dc40a52378cc245e291ad0b7233d48ce25c81d5018548c605380f3024a0854015522f824a1c64093483584a620d2916c4b30c4e113a915c03b0c164002914c6650cc61bba908c03b054a48447e35227824a049c38c9036a44b114c15186210d61469e32d81f9234d488e89586ef0cca127a910c647170d487e2ff8446a43b226447c521b8cb6226290cc4b323b1485e28784e4a42b143c07a84e4a16b12d431382af025f114c85a8fc6825304bc0088128a427448c85d9112a42320dc41580aca41f17f4905520d8ada1bba905c4a10d1e3fce3c5877922563fcc3775209880222ca7ded2091f793f967f29209a176448a903c1a509de43da902c4c72251480e23291f8a40312848ffc7850d1d2516418882910ee3f144a251fd801203028fdc03903f202c47e48fe0a3f3182c22351f789de11128fac943106e20ac05751f3a00e47c641480b0a3df202440387470f8547b620287530f85461e25d9186a32f12cc8cb51eb85460b428f4c869105a02c28d4c4bb2351479e42b8480a3cb155c46a885b02e5478e41980aaa3c311448ef8444a3b3182c23291d8a3bf230445a51dd8a2a052a8edc60b08e6111a8ecc4470c4e22d48ebc8c108a5475623b809aa3a71c443ca44dd89ba03ea8e0c03f238147463d785c8a39f03b40cd8172a39b1d5c1cb51cb8282051401551c99f8a02fa8e3c857107602fa8e2c1f904f5470e8cd88b4a383181c8cf4fe789863f9a8dfc067005546f615291bb106e03028ddc657113146e638b822706e640da8dbc2a51fd244528dac483017546ce44a8910a36346ac13d51af80c6025a8d6c89512223ffa8d5c87911a946a60288feaa34f0abc13d51a583fa00aa8d1c55102e946860d280370161467e2778448a2fb45f41ab519d92461a5a8cdc551112946662a89164a32f189c22948c788a61a5c49188c6a32b011c1338096a32703cc0c65191805e02aa8c7c6571129463602880bea3170aec06a5189897e11628c3c051055e03028c2c0510181460e458876aa2a3130403680d6a29702b400080c0a22b195c80ec2a504f940263a9840507293e8e1548fc69f4307548648007017d3e7632a82a90d313806131826b06ad255e260806d01a12516060800904f5250e1528fc6927f014449ec2a5018124de0309008922f1b7448b492f88e64452496c03b200124ae3958fa0925312a48b840a18952028248ec4c7125124262619150909b065c4264907897a4072315c7210c55141e391850682331c8c08c472f8e3a1cba284c7230a111e9638f87a48f431c7c3d047a38e3e1e8a47ec63b1f450c5e180831686330c0418c431d86020c7247bc3e51f3922ce184914a914f1314700484f9166213a420c937108121e6453887890db229c436485b914e216a41fc8a7107d226649f8898901b24fc4064867927e219a2aec9070ab923ae48388ea91c7241c471485d920e21721dbc945076d03be4a280ee91df25144a145f391fa17ca469c8fd12ad203e497880e918b24bc4624895927a2252405c93d1015234649e891c919f24f447b46d1925a1b42466c92b0da117ce48485f28abb23bc2ae448191a21202465c8cf090122664668480912f234c24048959196120219cc8990671210644b83389027225419c40ef908203ba006c81300192036406800c902b2054006480f901e0032405c80b0019460605380a503dd445e2398607006a45ca7e3c4b51f8d08e63948238858f1c9c1634bef814e2fba815c36b205509de3948276831f029c0c7418b814e062a0c8c0a70321064e0538192a00711cc801445f8876117a22bc43b08ad033e05280ce9f5702947d540d7814a035a3ddc7270f752d7e1b38b5e87370c241cd439986120e623e1c7270f851ef639387bc831b029c0c644e5887a13923e0c7270f8103ee18680fa865b0c1c19646358e5218d27d3c7291f4d18e639486388c631ca431846338e5218ca31bc7290c6d117621d845c88b310ec22c45fd887e17f2100c30b0401035605280d481a3029406840bb814602ea28bc72b0a2d034e26380d28dc31b8488b517f8fda426a809c0a32025322e38e8c8a9243139c2ca48fb924223ea8bec321024945ee45b8822a2f312fc24f512b8ac644aa851c4bd214545de159902ea2eb0acc1ab492391fa248a87ac65721e901963cf869880c7018c0328356a2e7111c80d8670904f229c413517188d2133a050c46b099d027e04f800f0141457602b91129fa70ce43688fd31129034e052806b057a034a8adc42f22730dbc1bc8124a25b077c1ab512b8ac21bba893c015093d4496708819d1dc9443e43b885891370ce4459889a90a724fc42951099e7a06847724e01814a15ac0f28e00a1f73834862cf27033e3b82860c25d010142ee411882b927e20aa7f9c43d093d3ef601784109c7f3ef40d081a71c7d3ef672681991cb53eb605391269d270c247d64e5794c229b43e68a6891eb23d449088ba9c03063400c80d097c31d443df4bdb8eca19ca4a6c0ad20160b52437d15b10dd252e80582d2926b018402280969253) (q (ReplayFast.packedGroup 6 0x3029e9ccd900a232b29aac7890b2d337e6728cdf194a4f4c9aa4fa19f863f1425c8fa0a7bf20ac46c84cea7bb094c1898210a7b7181c2378446a16f42dc05853d99fde08429ebc03b24754f560a1802aa7a711bc66f53d18c5a117a9e7c7290e4e1ada9e6c719065d4f2e0a0802aa793207436853c78b4604629e2d0cb11fd4f0e25780c2a783017425a80c4989f313c5d483a518754efe25784cea77b439c26753bb807e11129d0c4cf007e4e029cfd3a1273d4ee624c84870d721a3a9dbc6ff07620c6c3b8881d12914ed63218bd4a76700ec8618444a76312a42674e81895e3a029d7c7290e4e1ab29d6c0332757014403f53a988ea01449a853a7809a0492989c2d300f6221498953a588e24d529d1c2d326163f1a978c04d0252049c18392f0a7434e8460a864b19314e86326864718194e7e6018c750c92320a9cec655095a2252493c7af124d16d60e785030b694e6e0cf855102e54e6646c88b723ed4e5e28a8fb0a72b153c2558898a727147422c459d80ba114a2cbc597090e16729c8c40705853f6e04c809b046a3f6a9c7c099013608d4947458b9ffa162a938c1e524e2007406851998f3e16ca139c37d04e5114602e84508b13466408683a70b114e363b28588a39f15448e7538b8712235443c827c91eb111447a8584a71312948105387a1c2134218fc161063e04929c2c65704fd4e0e02b8450a703439c222537f807602aa9bec0190aca06e40c88bef0b32100c1e488b2a36b010c8da8e48a6f7131c8085379898e39229bbc477013a14ac22c53758d461b3612086328a0f04d41af8153108e2124818888b0a0e1b3418d53738ad6063a3a5c02b21fe08ec1ab47498e921d2c24f5371819207d29b7c3f50f454db6153827ca6d7153c44b536988c613329b3c74521a14d9637e85810ed54d8e1e78432a6c301b42609010a6bf1cec3d1535d8dfa0d941d690aca6b7019c22c8525013141e637b815320f21cba63fc7cb18ef0fac20e4c738d421f02602c3e908390f761ee90ec980304cc82a439782fa0e5a5ffcc73180a300431d8bfe98e731dc324864318e531de63f863f18ed4d6625584cb216616ba9abc3e920ff1f541b3872f20fe10729aad003222e40649a9c47d11b6133a9a8c4af099e4c9406051438a9e450a9a7c1d50aae4bdc05f534d8abe130c24f534b807202b29a4c4ad099d4d1e9928fc6a68b175c2654fb38f5e3eca9a0c0572682465a9a1c48f0d6d4d0698b80a0a67f102c3e1533d8bd64c6299dc895122219ca879c49121e6172420587bca67320948a952ada55a464a99bc5650b294cd6034901ea66713d427c9228a66315ac997c1b123254cb698f84cca6570e14994c5650321474626191d08b0712047fe8582a4e313149385327854603528e4d1c911ad4c9641f88dea647225446b53218cae182433892f310db21b448d48cba32e1954465531f904e237a077c80d01de204a98ec7af0b993f8e7f18452a63709647dd53198f0a164a98bc8c511b54c5626285caa62723742675311a1c202b2987c5511131479607691e49fc718fc7f1530d85a2030c985cfc510fd4c261528fc5200e3fac983c00925953fee020886f1ff54c160fc80410c163f7c7f78446a60721cc4348fdea603006404e52ff8ad607d297ec4b5236d4bee45b8444a5f3198435952f7907e23527d6c1e51f594bd624780cb23254b5638b92d4a5e707e410652f181e20d5a8ced19d112d4bbe32b9116a3cf479c0bb526f854649ba976c3950eaa127a975c74d12054ba60fc92bca5cf058c49a52bd80824af243dcfef04190fb61f6887aa5cb12cc90d52e3904e01fa970d17525bf07a406851b38cae46cc33852dd8082183c22452db80ba12d405f48cb918a232a96cc51508b1454e01a844500fa139c8a9465d8cba0eda3d3c55f037a1e9a96bc35103e94b561139036a5a744a42038e48a5a313140f59128a59f0aa406152cd854a4b2e32b827aa47f064491f818ca59311dc49bc4c100ce116c49b8458a58f019c21d8477120d3fae25d8feaa58b128c0dc80baa4ff1114273927ea5870aa47e38839118a465a960c2af1f8d4afe1a882c2a57b480c7f78fdea57721bc22352b98abe144495a849f256f17dc22f52b58a2218cc22f5275a4ea2fba959cfc302e523c646788f0a56316642ca87110e921bba354c55f0a22179422f86a90b914abe3a984050f794ab62018190a3ef00fc8fb52ab898a0794894527183ca15ac06880d5093e006415b92710325462e06d918aa5533ff424052a79182465a952d1a71f7e3f1a951c0d9126d4a8634b929f924620f294ec38503214a6e11e85f904014a663079290a52f20b4273901908894a4e03080dd22ea380494952958bca164a949c16112694a4632a8670a51f059c0af8356a51b12dc44a528b8cae3ffa8bac0d122ea4042944c37306594a1e501864914f94a1615e82bf06ad4a0e0048fe0a503058c8cac06101ba465293fc5e50b2949f60f481eb06ad45d62039174a4f7011c03080dd1f9549e60da927781e6064293ac1e324e7127c0c892718eaa0e52937c1cf01ad49b64169019200549ae19e81f0a4d317ac2c9514182ca4502933c65b04f5499626380d0a4c701a40358356a25b078c89652618ab2156c279925f91c6233292ec4d50a0e13cc47088e6a4b7006c114525982ca05741ab52579f7e) (ReplayFast.packedGroup 6 0x549aa98c877270954be237844721ce4d22337c46f269115de2bb866eaa5b153c2d8552b901e20e28ccc5d92331511e38b8616a4ab058c92a5099a1321ab291ac4772069468601d92352341510ea23944326fd44be0da912eaa5312a42359444a52b157c94a55278aca06ec2cd5525895a480ca91d0e709954b0e02e92c29f97011c7e55521a51e0272925c1632495547e313890ea71f018402180bb236a120c9c75283a5063faaa8ec4bd093d546e46b8fc511b221c41529307127954664348872aa2f42ec0405515822200aa9a2c4ab26894c6e0fc860b2635452621e9148a4db00d493680aca5c711cc12e92e3200549d6008801524e9490625181bd01e61594920932eaa2706c40799152aa23036c9bd550f83623eb2990c03326410836004820caa1b153c2588894aa171ac4357840b0cd254262df87bea6430964990546d9f8a24f299bc25908ea00cca3651cd89464cda0c3c187239921ee43d8446aa0f47dc0a9445188ce1142a82c18f032603cc0e65503897202fa971d2e3117d54062a7928ca9ff11a48cb54fd88da465a986c06101ba4dea904c2a526193f060768fc08d6b0f2490446af8d6a124435751e78712196c8f354fb81e6062a8d2c43b00e24692458c73b116231faa7cc0a720cd53de77081d51e5153d63a0876a8e071c0c18d54f3814e028c87dc91921f553c62d28158a9df04242be9418a9db1c640909288a95f046ca5754eb86da4fb2557c4fb0659261655780a3014a03944c2504582660d948228c04a9d314dc0924aaf930a0bd455754e7913a2222a72c6ff0635538e1b386f307461d0420e88b191621da2a70c36f29bf1c4c81b54dd8236070aa6dc0a7014a536673183891ca150de37c9436a9af1d0486854d588121f02a69c7cb29a31cec3d254cf88020e6aa66c4010d65532e8038fc304fa09e423f800b02ed5326397876b298f23bc49952578976495c8d35477897651daa62d32524653ee67dc820ea0ff1bcc83f54c38f1216623a2c7450f4953061b8871704460cbaa5fc5ff27ad52f602c805b108152ee1fe8432a8c71544a318007127952e61ba832ca96f0dd43869036a44b12d491254b587b6166a89bd137105d52ce38c812320e952c62009028a95f029c05181c2a95b07e47f850fd8cae43f24c0c983130200aa86ec37b0fca4372805c2d3201602c2858c045216152ae38487369f8307548648fc1278152a62a8838928c6443c9b654a786fa0d5aa52c3d30869492e02293012495528e1529346a94317542e75347a68e24a2a4fc2d106c60b4aa4ec1f91fc151ae257805104ba51aa3c7c78f0ddd526e036802aa93314543178356a92f06c4810530ba3520aa498553f189724fc2a4ac2a5127a4c2e98582d0a9273f1446b949188ea133a993c5510712518c0059326a91f125c35b548d83c603cc939536d8cb64db2050c05708d60282a45c4c100da255c22c81cf0a0616c298fc35104d9028698f80a0a91303a49b05487854a0b42a42c3730651515e03688dd28ae248c23f8694a8ef51dc06054838a22509aa40c50308bd51fe15d80db26c1466e32d919aa2d71544a314587a2d6161aa3ec59b0a5a1662a3dc2bb26c151e699184caa6f70aec9bd5477907a248c34c523d806648f2a3ac697124b21e4492547380ce116a2fac5f50c6151c698884cea8df11d4a36c4af00a2133c98fd31f00fd51ae23a84cf263e444aa34c6e30f79519e42c946590ee09faa31c389034205daa30c4a30372501aa2fc37106515176078815b025550be32d942ea8b7185430986eea8b3131406854578982237446b8923119e16cc2d781cf0a06035c22f82a30c421a6aa2ac5d709561342a29c3610639514618183ef1135513e263806d0c5a116a7f1c03511b2235c46d88b7118220947f18446a2ab12b4268438f814e15bc1c79154a89b25443d253bd88de4ef49ed522580ba3f1446092250181120632b83890902225c42b887702ee002c9c253279f86401c0ba8279039e4c9aa25c03508e21112a24ce49271f4b4c9c7544780761112a22c05708a5510e0ca8920a883010485e543f9f9e4d72a1ec06d120f10ec483543b8abe4cf6250933ca633128498c505586be41520acc139023105460ac833502a150e639d87a0a86f0d84397532d805e4cb2928c06f24a14cde0dc9336a86b0d4413a5433811e0df40b454319f4220a2a17c79f0d2950b61c58fd2a857133c25584a91e9e144479b4c33862630caa14c1a31e55509e2af84bd0b914f962388051095e20a44168fc5104a030405f807f27ca04cc1f9822d06d2411a996c051095e4cb403e542592561502a11c05708ce01f2a10c025002604aaa0fc09101d1507605a829ca8370bf421a541989aa13caa0bc3fd2819505679584151e3945e621d9178a827192416a482180a212bc8c6882127c950462f78fd2a81f01b42608458a4bb04e492e540d86f210caa05c229053150265708adb0c922b428aad1550321501e02180baa80b11c42665403801e496a837d06f063950068038278a7ff12bc9fa53fd85e210d2924c191249206328edc04123b54fee026812b27f3009411453f7896a11429fac46f099d4fce25784cca7e307548c653ef837e04a29f6c6f70e5d4fae2df93e988161f0273dc60b0c0e39ea9f3c5a524b94f3609093cca7cb11c401a807ca7c700ec05653e1895e)))) (q (q (ReplayFast.packedGroup 6 0x3d3c0a08eeb043a161446c84cb0bae3d2414790131e5640a475a821f07124eec5178107134516162ab804311e6214cb018eb5202604940958f49032a139c2eb8584ac0747dc0768f4902e6128c0ca9406ac03036426292d125be57d2affc04123f12d4613b8b50abfb090464d803f1822192422355fb8c922d4a375c097251e0c1c18586db0dd6185c11455f9808a056c0788126a1cf24a48739202abef189c95155efabde385aafac26904c20d5aaf9c13b06ad57c619093a6abdf32c4af58e0eab3f0504acf55ed8546577aaf5d5dd125132c603080a5087632c406c804321fe4b22af4c6572389577e30386572bbe00148b94cb19962385aaf3c923254532c665889371c124d4e7fc80410c1e40649a99172abcb19548b94cb1898210ecacc8cb108ee3f7aaf1c5512bc3068424055dfa51644ec96555dda2c24a2aaedc4010585104e02380610192104c8964cb19962385a951c65b254557662e28802a7df0c949f755d583d6351e15f9150996b10ec05281e501e657548a84cb1926e4b1cae888dd099e12ac70a4937926e5764ac48cb1196a119c6a34cb188e2118c658558989825622aecc9370e521cac230806108ba11bc2328d46abaf17447e8555d898a0794aae8192abab00ac15181f72595574e31f82d0aba3174494555cf85464d8249bc93708de3452ae6c4651a89572e32b92f32b9321b433a55c78ba614942e754b58caa4cea920c1370362128c2b294b52481571600c84a303722fbc06380baab8713ec92055b98cae56e2ae0c04502c603cc0d98126a943195446c891f22aa1a643ce94a0ab7356e49c855bf894656f60dc85650b3556ee0db8298a5330a9c94c55b9a2764712adbd0d7110156d63cf8c66ab6703cc0d88126ab6303cc0d993a6ab5f06e4ad6c565031d56ae28c859aab3b17acad05299a4ce44ec94c554f8ad6553a9c8c60f0ce14e3e4ab939126c14a8e1538696926f118449b84a70982131423792a328920364ace938eab5307c40bd802aab3b11947c28f830c0e46cc2ab854f1df206e47c04937926e5672ad2c3fd085d567e201818303e15676230846f25463f7ca24c46508e63702951c4651c553f7e03080d90086512249bc46100da116422d893708de567c95184732b3a3f7c6db559f9c6a388c7efc1f90cae3ffc4368fde926f1184ad2846f2b3e01b422d8459126e4a8c0238e1eab4f06c4a7d55a5ab4a567aa9dc4a32a75569623780d91c21567e239959eab4756843c0912aab4316642cb84f92255567e2378d98ab3b11bc6e8548d8aca523293cc56524f1566e0d18eaeab330294030804721fd51f6247848328f921364269599034a3b9aaccc84d1d31565e2e0845ea9df182c78350c580c253ba48cc0a912324312acac1a91e79564e0e6954f03914b7e03492deab2307947d580190325563e21d847912f156360359174ab170adc06a55898e521cac036845eab0f561c0d481a51d55561e79381a31d61561679681a91e9554d601d819d071254d40585583811a027a8e7c5510a9e362a8b1d1f722c6473aac0c4a909563712abfc03b28e155f675691f71e6555ee25684a91e7155e62df85c50a89057603481e90a2603c40ae814a9ea7175c2ee8f52aa83182c0fc887aa527023406e9361056e0acc4ab84c10876018405280452a8224d487f8161252655149e5c72908bd023606e9361056e255c260930d00c209ac9e5808d08b6116437081471f614f2e13580dd26c20adc1598957098210ec9868061014a43fc49b954508be1ca430c93caaaef3c247a5926783f2499a911c4a1244555d6250868f0932164aab9c4ad09954e0e2599382aae312a402b8fe2aadf1afc26282bb0cc24532ab6c55711294a362a7865b251955ae262806101ba4b82ab4c30d06120642ab3c14102764e9aab2c8b303210c16689803b015a20ac46c830508fa4fd2ab1c5db09992e5e8148b96aac313140f2955f81a20b6c06b5137816244dc1d9555d80320342aadc269012d47a601d91e91fbd556607981b3009a0c94096520d8ade48327e4d0e709a50c16181830500763f24056555788c2241aa46c0a5225e06d4a4655559ffa450a46fc87911bd554e9c380aaaaa3131406b554f81e6064aaa6c717206d552e36a86e30c355526aa2845eaa8f13d42cd55458e56051c1ab55438c1654ba032c4b700c94f2e03080a51c0202349e5554182b624d2a9fc4472a7b439c9a254ef81ba404243dc04110f522c63e588b0a7bb00f49ee534f89724d3a8ecc04123b14a8e02192a2a463013491854e38e0a53ba8a5c4af2295495e1579256a9a71f54a71542f896e50ba9bec4a326f94dde0339376a0f30db483c4c0186be30029abc6f326ad4d0623a9340a6b711dc9ad52fd80ba4bf29b5c4ab26d548660209218a56b12f495a46a9897a1aa2228c4b508a10c7e022831ea6c70dbc9b15371880e4dc2901c0412405467e01f919ea8bb0114a2e545387d6534a2cec4b50b391d161f887448df31be4a2953d1897e4f428dac0d923694d9e1f89366a48f159c923518b898e462a3d3c4a30f4d538626281eb0812035aa59c3cf29650f461e894e0a79b0dcc9e643dd8e260f725aed0e7277d2d6e32d827e96632d6c59887d516b954dea9b84ceaa7715948bc553988ca465a7e4cfc904fd54de8738446aa6b20c432d9464a49f06d492755338f22) (ReplayFast.packedGroup 6 0x17a498e564f8076593605695d1106119662328f868aab19642aa8894ac97090431b56498a2e1502b23c00708a550ae237942aa78b1e949e285deac4f12b4b1356438b421a52466c163119958fe0b184fb0a9550ae0f4963f03d245bca15563586de0d5aa15d42b03d202a407496432c695916294845eac874d84151803b015a20c444282d104ba367ab20c60b10f558ee46c93f4a85707a48b781e92c7611dc03084c108b200ec056882b11b250aab1fd16f1e3958f601d93bc9a0b00ec682563b83d245bc79b81e92c7312a4b1bc03b015a438687093f4ac6b3cdc0f4803b26234c449d8563380da130422d9631a6c209049c7562f89ce4b72ab6c4b72ad958b61c4936ca607196c15381f926064712b15c00b236158a627e83270255589e32a8696ac4b04cc83c552d8a06073ca96562389ce1754a91944a8c5700d43155621864204a2486c4391699193e486864eac3f46ecb0ec8d90995586e32b90bcac334a3446b48cb8002232ab0bc2a70cb607e48d8519d8c4e0a9c32d919cac2b1f841635613a9da0cb43898596a2c3458433b560d8aa21202ae9c7250a913f5ea6f812884370fec16141e9843607a47eb557184b24bcaa5ac447282b406c33a4fd79fae36629f7c4151e893f5e9778f4089db13b42748fd6a64f1ff421a51ad8cae46b2951c765296933061ff87c0926f13dcae948cd89f64fba0f4c21b126e07a46604887996a364a2aec55d119907a60f493a5110d458e0d09326996b00d49de41e983d2364a2c5c58b1175221e0f48f1c902f18bc22f462b89564ef20f4ccb503d1159e1c4819922c907a644385671e1a18ac9a48f55102e3cdc03680a5099e134ca0a84ab1e9207a47a74817a1ce3c32328c0f303e118aeb0688d88acf221c3288f492ae23cdc3159349268a3d547a784d303d35754260806d1a4a34a42ea85dd1eae14443d7845f27a217342e4862f039e07a40f285670ad20d5c77586ef0e6a458c75a816509fa1512315d571006a236446e88db116e22144918817104a512c223828f254618aaab8c4a92ae1574e07a92468ca3221c052961300da19449a48f55282b128c26784ab0d523d3a328c03511b2237445b88851246111c32892a3895a242e15395d32545194601a88d9116e111ca2588db104a237440b888508960a3c315cd231a4e00d412e8601010201fc16a82d100a601541f38365282a226c485893b0c5653ac3285613851e3cdc03d9571aae24fd2b08c8232c1b22dc8ed526199e633c49308ea2ac0f12b45f54cb5a5de221a354c43b0d51197612382288717204c13c827b07161972443cd9f110e4d4c6c84887910e32d29b5d50f1afd32d66cd804b1b3e195ca208d75251624442e88fc3200e23749b58d9d051e36546cf8657099e01ec0368cb51afe42f4001916a9243175c6ce48879b3e128caee96071aea06f426784d3095617546ce88870abe2482b03cd9f2c07195ca2055ef80da144422f525f89aa497ca0c55ed91b222dcaff5441807e42f293bc7650ce71954339480b8f6a1d62354c6a9269903fe07f880a9a7f013c8084d31836249da682c4a92779332e19093fa9983385c49b95ed043603a470b936125de57ac6af421b926e086c6608cc91aa6332c6aa960d1a7d332eb018d529983086c49b8cc11a0a34a4b01960d1a61330610d8ccb2b1257ac6604585a51e025a10dc585126e57bcb03821b0cae5104783560d854e577a10dd6032bda1b0c06c821b2c124b9aad4c351069607f4ad4421b81b21b0cb0480d91c92120c1478043091e123403091b50d863a3404b815f02ce4d8410d55f1abae22f27fdcffb2bd105860b095f0ac0f161470855ef8b0a3d02658c5512739268e76f8ea9039e458a2c2c937196257bc4d18584a57f0d3495f55bb917a174433b502fa00e4b2a4d1d60702c640bcaf680d900c246d406781cf2b76268ab05c60f10f5268e4d1865728823a9c76e91631e114eee1fe83d3085d40beb0396030d8657b40b1815f02ce010c06c8061236a3924b058483091a123c746828f0437181c05290ff019e40bc0f18b4d038e086c9dd802b0e1e03ec3748616a05f0d5c81785f51699581e06c960d0872580c3619606ac1f548c7fc560d80c2036402180972c061b0cb05c0d92c130884b03c607169958162ab91e6ac0757b49bc56018c1e5792afec307061608a29ddc53b0a6a164a7efc6071561327610e837107b20ca25f5c03f27791616af78cb1126e16124d1c4a3280e070414c458581b2161445e88b5203221ac4918fc31182236c78e8f370952132c4d18f4f0bae3d242519013280e3ad40ca81b91dd6155c0768173039e1694902922d1ea9268e79b8d250086036403084c525a239244d18097048e5804786804116a3182c97949a39a4a4a3c15e95f71ea9161606c80610b0a44a490280cf094e131436182a31e6e3d547a78627134609dc11a8beb0586196c204919d0b563272375c4cf223a0b422c2c0d91e6e12a42c28f550d86189c3758f4f16a2268e79b92031e1a010c06c80611d1a025c973853b0a6a3ad48fb8f4909460a3c8e694071e563bac0ca88f38aae03b48f346eb9e6e3d5431386c324063c34692804301b2018426292d12c0239247ef809725ce14fc75a95fd0585161679b92031e1a12a469281cf0086036403080a5098e034c96986eb251e09a4b0095f5225a)) (q (ReplayFast.packedGroup 6 0xd2c85b51e3862652b285bc28b091e00ec7698573089e02c467486850f0a10cc17f4ed38076561c058882d089e406490395ff1d4d124698680dd2d6e042c9b080612022129c26286950516033c01d84911a2a34647a18f071e4a44b432d8ed32bfd124614580dd00c24044262848f094e033c9b096b700764c348f181e303be42dc24886bf0d0a4a5c674c19528fa561a248c491091e120c01d82ff0d1e10cc3c2921f2b0e55a4058901f089e481c67450b7851600ec2ff8681216e111c17f88bf086620cc2f5968ca3c70a2c24884830152070c8f1942f05fe48b4a77c3fd027607c2a17c28b091e129c01d86bf0d0a51f448c9297816220ac22788d91ea6132a916c03b05fe1a3c1fe84330f0a1fbc3fa81f11232051c05892970a89478e01d85ff0d12111ca3e88bf1232478a85bc48f090600ec2ff8689088e42e485b5071a0e23b860cb81a31dc1487e2488483007602a40ca81cd01621e14416921f0d1d1a568b78f0d1eaa3cdc7a7865b2bfe189c45e88b51246230444a86950b5248b294ecf0d0c163d54a8f8f36a00b1ca4b5a4eb7a4ce3ada776d6812bfd042e08596b701ba0b7459a43119a523494947410b81ba4d84986831104c609ac123810b00c242c480884c5091e033c93d96b71d73307c75c95411d4d3ae601d9207032e113c0584c1faa8233f467c912d1db911f63c885f28623042c03080dd21624044262848f09064d8493d96b700764c341888eaf1d6e3ab47538eb32a4a17542eb85db1d62401475c431182160374030809b0022027c8589011098a123c241936124f65adc01d930d240e0c4422780b1032e068c94e847d1e5a3d2c60f8eeca53b3c2476e8f03183f1e4460f952688fb57fc80c88db2ae60a2c2ea847d2b0e40163c290b8983f14c42f9444f906220b44919019088e1114273860b1e0a3c247858f0f267a189ca178f108623481c01d8f431e0e3cf479f94ef0cb607e4aff8ff12cb622f41898ee510ee3c940dd929d16b5042e06e936124f65adc8b7930d0216091c155cf0d1eaa3cdc155800924310aaeb208f0c821749ec03080dd21625adc8b7930d013e026c0a681670022004c80884c5091e120c25380cf26c23ad421c8d291e1a042c3058c1e8217481c01d8d251e6e3c347aa8d271a463d3c7a4865b03f20ab4155965b1dd644b4122862102160654a148191070a09fc80383c92009042e01d80b1105220b44608555112a210c80c844f08a6154c22384450a0a001c380860502160edc1888812ad6f5ae415b82b308ca11bc230806101ba4c34b5b8f30ad73119423780dd26c23cc2b5bd5890982560c22d96b58dc24a3a3c7c77d0f1d2f1e5ce8bc70f962f22b59cee3032e3ab2820c6dd20815ac623e8f24a70f4e1c0564c838aca070a0bacc8318fa190c601417182e205d4005847f04fd4d569aa8eeaa6d34da401d916f2ce23d02b57d2ff032150a6a148eb489cb13d427242658abe428a12fc26504be0d5a56ecad10c7e2b72b56d16f1e555aae79581a91e9106fe27d81bea6d345bc736474b89524da211fc74b047e0d5ab54c7850bd655d203bc209000e01dc085504780ce11dc04e87370a952e3e1d68b8e86d30da40289185017e08b4823447d9e5e176c794447b88f611f41da56a7909e054ab52c4a124f244bc201828b072a22cc332868ead4712642cd4e97895a3a5a4a2c65b12895a86891803b27c9411e09983f3208d5a7e7a4819f1dd55a760b18324ad37058c092569982b646ba7e4cfc9088d48d60339234856b0d5c15a82ff2d2f0ffc359569588060632acdc2b3056e4a3a15cd59b1e490ad615a82b8aca30c34b2856938366464a4a2c03b12895a4606e92e6ad1f13140f280d085730ae41ab568dab0e02c285bd587216d3fee7fd8f0ead17481c7845635860e58d28bbc06d04be18bc8bb56898bd2474290fd019243d5a1e86587a4ad0b0e249c2800b02e12d167e1967701ad244e3ce89130f9e1f445a255cd88de57326e5c47308ca372ab41c571093d59be32a90bca3e34a340d491f09da722d445f966f1da55a064379266acff155c0ce8480acfb1d8433954b58c1e52d2aaad501116920be89181a92aaa20bab3dc5d10ce51176033845ca387470c8fb56798e4e1abab3bc1cf02e159d6012801302593b6e0d181a91db556ee30795bb1ff140062ff9000ace71c943938806ace312bca385499897e202440287350f62494422c949908b559be0d191e2acdb0e140c551178caa445ab35c03b2cd312bc9de56678076430c01d93daaccb102c403469d8f3a1a724a2c4bb055e251405652cba41a064a8fec0ad106220a443b8fc523fa4b2a9c0d381099d598e12392f2a5f7139c97d566187120674a6591f08d3b188434e5443905622dca215167887645e4359934d0ac6459ab2fc593213f13e484f50b98076164c2cc84e7032a42e2ad8c71f0e421a522f9c56503761662192c3252b6107ee0fd85f2acbb065c055565b832e55b48f8551784a2545c9a55659870a49e2ac8c56b2b21595e1348fb09f5b06d47d65355833a3caa0dfc1bf26a950ae32a8ffe9da73b4cab68ea0a71b13bc2a7938c8ca303c4328515d854640321dfc3f9077e22ca07fc46722b901f607f807ca28301348a041e9a85607a47a048358c1620d2b2ac60708ca24b2b29c43f03fe00aab28c307025507a6b2781e8a63b) (q (ReplayFast.packedGroup 6 0x1184a454315a336235a16bc039016109ae32d947524cd092e23484ad28e200049d89317232d03760fc8b5a813f155c0cc838903f2196ca339164811b0c4c107405f83460c4c7dc80b080270234940930d2d6e004c78796b719d20c52009c08d008a4a4c02f8061261a02941258439189e0b5c04f8d390025027e3708d3721fe181c04f401385ae004c1258c4f01ba02348099293062a091c135956b0c0e3d8c7b08f650c4e4a343274315ad22023216bc0130496313c06e808d20264a4cb488247062a131416b43159e1212b47828f0b199e153c465424b80be3c3402f808d25264c34b488041048e4a7204fc6271559004e9868013013e38620fdc4612161027e009824b1c12023418a8c4e811b07ec142809f011a2d2c009855283f74c3404f808d1696017c7b796031d8102360fd846124f63a340468cbd88de11947b041fb88c249ec0098cbd197e03740fd93612b36560a5a5c09f169633341428f06999b2d2c04f8ccd050a581c75342d785ae3922667c6072a3e3c12666cb4b013e0a1402f8f0c9697004c6f8824b007e59ba125c05f0026385a04fc09f0086018406e930d04962d2c230809b011a1966237865896972d2c620c0412c352d2e125805f261a3d52125c05f0496027c02180dd00c2118404d808d1232183c101843901320a24177948508de3c942328c4106263b3248cc46f08ca3e12125cc4f013e010c02f80dd261a092c15982b7123218dc2aa820308723e14313860b1695332626292de92330184052843b2b12246487f928e8497027c02f806101ba46d48088195094e1314144824b28c23d0475a804111e73d3c7a485d709de153c47a424b9d6a3d3c79588f31dd5027e98680131c32010402f8013013e091c046906b199e38d4715860f2a3d027e06e8ccd08c2027c0b3815f00c2004c6678cc9198a092c8ba4ccf88de333602f80131c2e313e0209600983f22d4aff45558082550a2a9d30d1c31124602092bb24cd017e009828d00be0c549409691048e55047044315a5260c5212bd0190891017e02f846100c24c3412b90c505660adc2488919200a116a248c28d062b004c835425780be0a34009824b898241aa0fdce1f08c6387202fc28700bd033e2eb8e1480bf004c1468e09051a004c986805f218a0a8c7768e1880bf004c1468df1261a004c146805f098a386470a80130cb6033c1468e12819f55548fb405f850e0a340098e09019e004c06e930d00be431415182b3056e0a340fc84911dda333c666928f013e37e40858c4e80bf0a34009930d094e1304262805f098a1304009930d183d017e0fc8cc31bea38dc6638e2b1c66196c8ec95ff0c165504313824b00be22f445a8ff104ae07ec43b8555112a0c549338553055a3f4a60fc4a7051a307a627ce29062643aa60fc0411c32383c70a865b2bfe189ca9288bd116a248cb2188948923091cb2040cf851a004c0678e09261a004c14684912189246606e84772b05033e14680131c120a2c60f833d00260a3402081c3065257fc30588bd203221ac46d966300c2037415b80cf08061314253828d12321afc34086851d3a51f46278f24983f4c34009828d183e1246151828b0c16124260fc4c500c2037406781f1068204ec1458c1e9d3b386cab18e14983f0a340e18c1f19d3091caa04c1f813e51f43c294bb0d0a0bfa437d485013d1246020844710de124248cc06101ba0adc06783fd05fd12460fc92671fe237e41898e28889f57fc30593d88623065c77b42ab8276489a131c72b0a89033674e819d03523a8a009c0cd232a004c13182b705665adc8b78310819b004c13182a32d6e45bc9868f0d019a3c349338f5482171e4425095270a5a11f2009c26305ae0a1c13182a32d6e00ec03080dd261a004c26280d103ca042c1559691183e21348f942abad6e12842af87910bca42e2085c01300c2037426280d103ca098c15196b7007602a498696910922070c15584a10abe49fa009c28b0025033643795fe80274c34b5b82632d220adc159810b00c2037405280cd01a211dc31b82a3092200ec16e844f093215940f8834106920d540af91af00260aac22385ff241d113e23b84a10ae600ec22780b1032a33a448c8595002a14d404b4ce9894214b429d859b012e19f489340cd854612442b9803b091e1304066844f0162065467488b3031e41c260fd0b72aee481c75b49198942127c33e90b8892300ecac390b7016220c44168877203255dc8fb8eb6855722f445f8877106602c47708eb71d4d098e06e806120221314247848d0906033c08596b722de00ec9868263232a011c133959905565a440b385350a763ad490380a51a523d547a78f490cb6596c2ca8eeb2b5244b2155c28704c703749b096b722de00ec9868491048e4a7406e93610216124404a826304d6091c155804500c2033c0e79011098a5adc9868c1f0516123c01d89190ae613ec22780b1032a3f5ca3e491982d600ec05481c91232489c05880eb1052113c7e1939a8d2b13ec99e4491ad220aae06e80612022131424780cf26c25adc8b7930d0922091c13582631d720aaa248c0dd26c2042c98696b700c2404425384c50d2a033c2488341067a059c0f8809700220a2c247803b243e02c47698573089d487e24781952aca33a285bd68b1d4d124606e936102164c34b5b80612022129c26286950922) (ReplayFast.packedGroup 6 0x2fb605290ce88d702cc65c8d0708d62dde1848cbf035206746738d1b24f233d2235c6e7059a0d1419d842f01660d1c2358d0d00ce01b407482c11dc2334a235c0b319721b9c68380af105a209402782cd068a0cec217830b060e47d4669806101d232a458e802f08d601fc344865d052d2c2605986e71a0e0b341a2833b085e0c2c1848307087625dc5188a471a1a03a41d3846314d6296c344809321052bde2319352816702cc46486e7059a2bdc5848d0d2946334a5bacfc511ae45c2586c9431f8a235c9fa4b098086028c19d8309060e018406c910121fe501c246897312de44a49dd8977073e07a414982951a692bde05988c921ce3432059c6e7059a2c2457b8295016632b465b81e9194a2c2e15295b881671b9c5848af7052a0b34059847103d22c2a059cb090dce2bdc14a80b306760d1c166826d03f209441668347068a11c40f4960b05823b4c6724b0b99b24f4c152935095ef1b9c5848ca915ee34d423882512a812bde3738b09016632a419d8347059a09b41848307161633e41288af7073e2be2585c6e7161202cc65482cd068a0cec217834704da2c2c57d40b399521b9c16680e7016a028c0598b0d16ee0a545ba8cf496ef3dbc3734b758dce2c2416680b519f2094419d834704da0d142178d0706120c1c1c48b7716ea0eac5f64b0d86120c340c59569018e125487f4b0b84a233e2584c6e7059a2c2407382cd052607a2584c2930dce0b341a3834503d20b04051804b195e43fc149804f051e2c242388ca896131b9c16681e9068a0cec2178cdf06120c1c5848b0b161a0e7c9a88cdc99bf0a9466f4caf8dce0b341a2833b051e10bc1a382931ede3ee4160843b06120c1c4b9896f12ee25ac1cf82cf195e350c050c03501413ee637382cd03d13dbe1668ef783d2039a776cfbf2bd13b861528b0c963b0c241838b17962e2c741d38b2e9da70a9457a4b7786120c1c5bb80b515f537e691c93849a4b11bc9b448c981462322680c02f08ea51c2215c42b0f3102360fc803d011923260218e9c904f235c8aa4349868a0d24184830d03164bfcab446e7904e340446486e7051a3492373ccd3095e1b9c65a8ca88dcf19b43738309060e0c3406f80431da6058c6fc8cfb0512049468d90271a0e06c43b2913119e93b4e5f58ce69193209c68088c919f232e4760c03b1d7302b4416901908de57fa464c46f1972230e1439368904f34044138013195200d4052830b061a230c65c80db26f634b41258d0d087600ac025954319f1230e0098ca908e245bc692801319524c6c1438cf8904f34040098ca908e20c34007804f00da34341258d2d0576131c75c8cb922de349433086bb0d621884a9488c3119220ac45b88272322065465f915319cd3ae6680806d1a1a12a40098ca9006a0a349de8d24997f06540d281971a3632fc67a4eb7894248da751c2bb098e198435d86b09d3b0c2c186843b237d3a3621d830b061a01148df4df989f633ea67ec56b2ab92e565d083a7172933ee02281632ca133de37f94f4838b05ac0e24ccf86120c1c56a8ad3073e2b5a65fc5652ad132c601d80b12a6a20a40058fc322d52e5e093837302592406b22845a91e70b6c8a848cbab561662436c5f70c651b8638b86ee855b12b465a40f98a1e03e2125c013055a092c06d901305120a343708d991b3636546cf87650ce624449468cb126d63672370c24b055a036c1469013096632fc235886d1e921b8432d88c3118a22dc44c88db289615d4265486d88d6036c14490130026232c142886d24ee313c781486d81b6404c43689110ba232c446e934511e6543c6278edc91e7313c785486d989e3c22301d0e5276615f49eb4559acde50ac00092a71221139607981c888db1d343ca42ad8026092c156846d051a367a236c2ad049611b41468eb488db092c65f84e5055a11b4019846b00ae036c259828d05123cac6678eeb0c06156242fc5d7272a58722accf2b0ab23d240d388f28c070a2406d80a5098a229c05c92708ab3128c0dc92c500221562236c28d1e190ab6272824b00260ab46c881f9051236446ba803d1b2a0c4c3048602855b11b41258cbf09ca0ab47534603a52221b410742ad88d60a2478182ad1e1247dc3b2967b11790ab61448f0319fa33e423580db096602f425182ad0176004400785591dba03b40cc83892c0a3c2c2628df920220cf416e8b968ab315940c88bef080622cc2cd96230b310ab62b9803108d65794306860319ee33ec259819503723b7407684812c0a15642ad83b710be2404156891111ae59f42ef84ca855b0e247e190071182532cb429383055a04e40ee4e298c16478a674c42d1011232e4658d9a997f139465f8f06999f07e466744e5850a092e674824b1c2103e607c84e49c3b0dccb094d3783ca035a125cce90496112c009944922de0a1c7a0425784ae20b2674c0131a6e33a26fcc4c525c134e62b581e5262934de125934108c6004c8b782871b3d33a69a08d5a96b717ac3c284a12aea4ccc347447d894211f2125c24b1e0e004c9a08d908dc3015ca7e424b8dc2004c6ad824b16b5320e6418596999f03b41c4880f10e60372666c56b03ca063265fc6e116b7004c6cc4b4b87120372465c0572a72477c80146e180ae4862140c00b0501193e25180a5258a15940dc927488db015c32a846d0c12465c85f86708aa7))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc1fc8395208210bc5df8b732052060c36a832d023e469418386dd04be1d5437190090f364c4c122848d05e61acc3184d098bd21ffa16cc37307f20b642174bbfa63e43b25dcccbb1a3a06a46844b73a6660fe45b9919320512dce247849525bd2dae1fc839496d32da45b58bb90b5a2f225b5c5a70b4a2efa5b4cb6b16d2168c5b9533386e60fe4196931f8daa0e5259fcae3167e15f45a353158a52116c28b406b87f21e6c0fa959f085e01ac009802b009a05a23cdc1fd0f354c4e08f9514846708dc1194fb9846a03247dc530d86fa50cc047931ea5ff11a4494931727ed4bb62669202a5c71a9c16152e18d46454243dc60b04b221ea96fc48724f54b3e12c84732a81487e02e8469243e53fa85ac05d08ca42d2408c0351022448a964c4af2a36134295dc4c700c2034c04c809b19ca04f4a5344cd895e22d480c8fc51182236c96d93f70b4a1332889cfc5104a0da48894233846600aa91dc03b035248ea7fac0a5098e3fd2483c7850b2d07ce2f2855f0a22241c851942700df01bc0f947b38f66101c2e742119e023c741498e0a8283224c20581ef03ea2f840a0819084170844002820a9ebb4aec7ae825d1b594aee12982591b71317e9e08fbf04f130fe61f839f18bd1ba637486e30ae14ae60199570a563195c0fc8675227609fa956cf2b07123baa953c041296917ee01482010dd21b8c2fd9682a53b04ec94bc5bf03e14a4e65082fea5234a44606863b18214a46324864319294a06303860b1e1949fea7b8e62a4f740a41ca80f30ade466a136c34b067a09b293ac051006a4b8a939c56b265e34c40f3828f25d949c696d93250e95499e35986ad048218d292dc8b7267148e606c91f4a45b1d945d84827a73a209a90fd317277d3eae27c9294857f0afc7d5510fa346443c13c4f6fac224eaa3b8c2351edd1db63b686cb0ee141361ba8aae88470ff40fa441f843a52da199c4230666107a651c7e31fad327e1ad904d18ed31966328c9f1946319a90cc0d9280d31963ce8c6499ef0e9c67b520f86ca30128fec0372cb947d65f692c88ab311942ac51f3809a58a28f1c46f2891477e053953aa3b30e74ac351c987ca534a7cec4bb1f3907fe30981fe9a0f0dec683456d81e64ab218ec705063903e62b680f8a37f003cae251b582764dc268ac0811a2935460408d50a35f19b4989519b814e49ca8cbc4bd2571465625b9456a3231264958517584b255028a9c74f093d309661294d51925452e2399206a16311dc858513d895e01448e49404825f01743d784c30d661ab41518621025d44ce9ff8051095e51b446b49278986249a898d5e711b9449e12986e6a1ff0a4c4b450eb895e438623790cfabda4fd2862c03304a201fa0ffc1ff0bfb18b42fe50c181b607a285fc251275942e641588d908ea4efa85bc4af196942be9bd80d32669426684c82c0a10712ec967507188e64302802c4af277a00049a84fe38c4e195425986969faf1a9c20487bc9fa7004400c809a85c70b8c7474c65993e328c6324fb9880e0b22651c7cf194531963e38c6499471f546514f6f880e551212bc03b04ae02c2710c6070c163882355c6ab048221b2770c0d920253b4e06c94609d171e147454e8d8a2e1512713c1a7271901f6018807c9bff0aa41694df3854a47f26a1d59326e534d62b580a708765472453c0612d1d06de0db88a69a670ed446a4d2dad1e079467e806b2bb6035268fc1e50b9d346e5c480b5160d343603095508bf308f42fc86349a0f1fe4849431d86be041c18e413d827604f40684cf99c4e37cc0cd8dfe965f1f1c597491392262d222fec6630bf91376299939282f705040bd811509b933d602b84a908e23f8c9fa4ce5a022101c0684cdf808e496c04e4cdd833e02aa0a1c4e1028603ea66cc5eb298521e60289502876b216c43c83b4999f0ffc1fc8758997f24440029007270932e603684c108b505ce4298172996f3efc9334caf800a3f82656c4fb025132a6261914c86170c2c183804d045132962389349264a46a25f6c0a506160c3421d949a96ef1984250934c963b09bc04b4969802607a203bc00900ed1b9e7f082a7016744f4168408181661b9c166808103d102ce66986e7054a02ca14dc9330e5d02ce14d887f1f8a220441580b31972452c669429b8dce0b3404080b301ca0d1c1a282c105360b444b4825d19a632a49a380471d3a3432584c06d2aad19762638fab22660352235c17f0391020604080b3197200ec056882d203211bcaff829119f1020668386e708d6105469980b319722ddc057882b11b220b480c803b0102339c2379349240e4ecc2238d2d1a36139c2ff86b92d51020658480b319721b9c6838b77015e20b480c8825059a0204654865d08c2118c686816300ce3a3485780988cbb02cc65c8d0716ee02bc416882520322c240408ca92766139c67d4081816632e401d86e706160c1c238944b088e139c2ff9651029a545c040865d19f12c2668380b319722c2466984af16ee43840574b099a0e1b9c1668345067610bc0598cb916ee2c24667800f015e20ac46c8b1d03865a3c68f84ab27e92c7605986e7059a013414b4b0981661b9c1668b1c88d702cc37382cd08d62c2458ec0e9008e0a5a584cd070dce0b341a2833b085e2c743428b2a88d71b9c16680b3068a0cec2178bed06160c34584846b0055) (ReplayFast.packedGroup 6 0xdcca7d832d0e2e1b5ca42908900e6060c0c5821d086a05a49dc809108ee18e4247cadd15b511662bd826d978a2f043248b7e831701ac63e83fd06e653ec0c181690316004404880bb0539047e60a806b18fa0ff40c7848f031600641b994fb065a1c5c38686d7211230340c186b3086a1ffc29d852504d901ce63e83fd182a30340c1806b06e6065403984350ffa1fec08f94fb0316063c19685250032123c24c86d70e2e14ec359826d88b218e40cdc8fd1931047ea768073030610d43fa81950336122424b83730ffa047c0518c7d25aa2ba4a429021182210d43fd87fd0a760214136939e83370dcca76818300e610d43fe87f5023e066c96a8af30bd61e6a579c4a50d1d066e0c1819b15d30dcc96a818300e610d43fe87fb0467087429d939e833719b414c411f832a43ec5d2829d25aa4802039c19518fa0ff40c1806b29da10d40cd94fb00e643ec2cb8785053901ce0358c7d07fa066c0c18c15181a047c039915102c608ca3cdcf491e5606847754233832a53eca76859706e6039c3cd902127122bb496a8f490c0e2c8c5778233169d01ce0358c7d07fa066c08f8183086a3034039837325aa058c57482bf03d2007425293b91fe92ba60ca94fb01ce408423c91e315da2ce458f8ae904670ea493f40738336058c0ca94ed023e165c0518c7d07fa066c606818306e62bcc24284a515da07a407380730f364c4c10c90370db2145c5758f6d04663e349a98f9a95e7065421a902101ce4b540f4829304da2bcca5b87fe95e71fe423c86370939047e05181950336060ca76837329be0a4c08f9013167a0864459d313010a4304073411f86e6537c10e837329be0a4c8a780a3030610d43f987ef06e6537c0cd837325aa4e7c10c811f116618d422a8c0a8337060c21a8c7d07fa3054606806b21120dcc196870d290a05a402381951c3a40ec36c94ed167e02440428541168624ac8a880e5290a0654149819b031e15345798f191e7a39a47a484af054a195c8de800923612bce5798f251936398a579c1a71d52390475a8eaf192e3aca0cdd48505262f54579819b1936069c0d08e9899373c4c7948f2b192f175c9644bd59e4e3ac40cc8ee696870654a42937302220864015848d092a173a59fd48506e605a402381951c3a2cfc9b98aed0176033259fd48506e605a402381951c3a40ec196870d0db253b459f80bb090a121c10c818f02222ffc044806728492cfea76879b06e60cb438687ff0dae1b640ca8e1d17aa062c0c78019091e0a7435c8633262a2bac79491d91c711e6e0ca879b167d066e71f8e4703363952579cf25034e06847504aed8906121c2e74aeb95da2d0c57985a315d52d0e2d285a7168531f61b98183085d30560c1837307f610ba609c2c124ca0b0a608c373290a40dc98986d704012ffe1b9931300565214023816889270ff40f8411186e60444249481780e212fc40b4bd786e62ffa5eac1951c3a033259ec485092a1652188d3551c2d033659e8bd5019a06941884bd5967a33e25dfc7f920ad2e9e1258d96974b1224b514b41a24a3c920acc5ad02b12bb65a48b410b5a2bb24eac7250e4e1ffa15acba5176215ec5d342339ba6119c7c5418380d653b41b9830704660ad4392870d20ae14fc29e832d21da109c80f87f90fde165c088825f05e20a144ea818321f606445df848f2b19060e5d689d7170a060c3228bd493ab53cc4ea42b585e20ad20bacbd702ea19043268c1097b32f649da8b84856b0bcc15a4bab975619043268b8297572de43218baa981f19fc30b4c0d8e4e0ffcb1a42b584660ad41138b4c98170444b299313087618d25ebc1751936191460a4baf977e07b25c3cbaf170e19145eb4bff823605a215ac2eb05692c1625f86b30932485c8af48fd91fa303463e49bb8236073215ac9bb056a17fc119821905e622cc5b98b052626022422a847896e72dcc5614b0586e626ec0b48233050e0a14009846126d2181c70b49bb8bfe4e7c17e8b0513752cf659e8bff1bde06846fb4bff8332381259ec1a301992c163258647160926ee59b864915f91e4e5bc8649175d12766058bfe89270cb436c80fa856b17fc11994ed0916126ca5789bb05e20a1c17988b3056a42242cd94f2856b1ca4a57849d0936122c249823329da0dcc183832729e616542cd87f5281a1e4c1a586e3056a18ca119d4ed06e65214aa694b707a2046c119848b093626142cd8b3d29da0f44119848b290a046c24d859b05ee53cc4ae4b3da9e626ee4ec8649137508ce1198b3c9817302c31e864b0c8e304a605cc0b0c8219146074c0b9816193464b4c9998ea32543208c98981b191c64d4b3d85d652141b990370dae52dcaa68c0d0c6a10ec179939f08aa4a6c989423386e640dc36b94850236044408f83d1296e553459e82330306303617988b298072f5c31f8b86977f5abc0c54183847a060a59ec2eb0052007459e824505ce22ca59ec43b069618c459e86bd28192cf624b84850d1e0bc459e4b738c92283a59ed021053d01ae1b983f900d64c7c81b48b3a5223e9464c42d98b0215fc542418384864c4a035c3f920be0dcc183940d085e2efc5b988b320120e5436e904104be060c00e824305b201aa3cdc5810afe2cf216cc2f30bd21ffc29f822705b21e6c608863d18051e6e31f864b18f90b666068c750c8a32520c1c2d920be)) (q (ReplayFast.packedGroup 6 0x196c1359617092221cc43b88710c52184480c88dd123e1114265869909ae15d42d087430ab921461548911123617445be88d110a223747ce82d30fa24552461cdef1a3a35fc0098e511dca230c76e8b5d2bfd37be2378ee491873b9423782851bfa34746bf8013118537b603384771f952f6e32b8bda9a3b37b47758d1d26423b7268ecd1d050a37f26f6cd1d051a37f26e9c47122e934767728d1d274a3baa68ecee508ea00bc056882d203234726a2c5f70c693476aff82871db9346e2ee84d2995f32bc0564cf989861ae48a64c9baa46400a044c57b0f92022264cc57f192f0ec40848bbe98fb1bcca6448e58dee0564472872e982b0d9c37b8c0120a242b2608c1050faa41fc19b9078981b0dec8494085810a03a2605c57f230631fa1dbc6f709aa0eda5e9c5a328a62f4c2854c03880e57ca18cc6ff075a0c625ffc31d20a241525eec5690b911b3e36586cf09e516362c685ec97b304d40ab4bd787b23e7a5eac5ad07ee0564a688bd391d6254a0a7c365109222ac7db814e97a31c34a5c4bcf82fa437a5e6c70d06ea0cba0a4c14927a92f2e17594a4978704d40aa4bc1826a1354083850920a605521e5c3cb25d508de11b821e977f1bf418d888f103a238c4a484f30d9e1daa5dec01103192eee25784ad1bd92ede2339444976b196c25988d49757195425d88d4975307e430786571ff24a9c7f888bd074e54c25d2ccc5119235125c4c6212c4d2e1e2f49106970714cc296880896ff00d42399187106e20e445b882516fe111a5c0c7c714d903fe01780ff01592dfe31f93aa81ff42ec07f4b7d895a195448888d12b62246c4288fc505523e747f580c305a6527c1f5939d0b5652f43a1944c96f73f4486c893c96e326645b4c7cf13212d9e1528fd12b6e0b425b2c4ab28e12d0e31d8990964b190455945b18956176c26890b30b612c6e58d839f16492cfe1528eed12852c8e2e2840b028e1efc3728516963f0fcc099881e80d70f3403545d98bb23cfa47ecf1b11fa3c62224c03b21861122582c03f1f912ba621e84850b321402572c75922912b7617e843693b30fec1728436938f0fec173843692130ffc3df48b387fe1f9421b484d909a384c8348df08f271ff4364466ba98e53d224ec0e912d2039222cc49b092a00aa1c6c06101ad060e2b2856101f50216072808501ad05a61a9958c822312ac870408b80762532035c373030601ac1a5842e81131cec2d383f72789021e1f7838c80e7169c1fb94d080d7060c1b9807300d60224a6e80870e1a2efc196816301d22b7a043c07300d6044404494dd030605a41b9826f2046022c04380950446085413682b50c8e276c4ec802a856b27444c2802a84db271c4e4802a82d301ac04494dd00e6060c8dc81690f26507ca044233823e300c5e7411f823e2e0431d8b82823f190c3248bca81731234a47408980d604440c194ed014602e4251811f07ba43b408d8bd7086a1b6438694850bd64a549348495011208645ff408980ce0224b24411f8172060ca768435023e1fcc9938596823f02e40398183086a047c2f58bc2823f02e4051818329da0dcc2ea8e1d0b2e2cf480994df04320a4c45940b981721c4c1ee837329be0a4c3cb87f30fde453c0398183023e08cc035811100e631f41a78c15181a53b41838bd90c6a2c14319423386e6023c13a411f87ba2b7a05cc183086a047c1b994ed00d631f405c807307fa30340c18233204609b4a5b853f0a7a14ac3fc85cd16d20ad496a8bcc856b0a4c22c82b50c962e1222ccdd325de3e6a136c0fd29da11642ff81690f2614ec294826d16d219ac5db8b7117ba2ef4380849c8cd71bd43248b7b16ca2e2424e8b7c88b303f422c8327052619ac4849061137705a43c9490997562e1a335c37329da14ec2948b6925aa2f3c5b68bb517a209b45dd86f3093b15ec92e4459a9da0dccaa68169176a2f445c087931eba14ec22c423382c6047a0b4c1690c9648820b4cbcf0c9a2e0208fc37300d602e40889485065a05a436b870d0e2e047c24282330096087405b809b00ce1272119c04b0146022410c802a823f0dcc0b4832d0e2e1c3436b94850096028c10e80bb043202440428bff0876127205cc11b038d01ae0398c7d07fa30340c1806b29da02e432984890932063c0c983dd21da046c5eb84350daa1b5c3868717290a49a44dd821d1f3e0a4c7e9866b08c214ec294890915d63ca456e8ae51dae51047cd40b998fa0ff40c1806b29da047c243818f023610d405c81cd267a0a7208fc07318fa0ff460a8c0d030653b408f83dd21da046c5eb84350dae1c3438b948504661ffc0c589bb043a2ba41498f2b1e4e19b458f86c31e52130c8a34b1f8cda3c4c79286c30bae4de49648e6295d3062c0238ae900ce11dc7cf809a95d3127431a80910a520a4c2e68aeb0d861adc2538add15ca3b5c7c68beb1f352b963b28f4e95bb2d3c5ac86491a3523f62eb8f168467060c08f811b290a43b438b870d086a1ff4119449d8c6a12720c5c5650b25047e0c1811f264e062c1b9806b18fa0ff4a7d832d0e2e1c340398c0d11fa2b74a198ae504da169c5b38b710c8e2db2572cbdf1766191c5e94add95b22b3c2d38ae491fb062c0358c7d07fa063ca7d94ed0aca42249b9807311f91d1684387448f271e4c5d448fd9e8e3cfc23782b4831701ac63e83fd031e) (q (ReplayFast.packedGroup 6 0x10ba76ecc0905ee2cea686c55f0b31274e928845e8ea31c2c60641ad8e460ce4475850a835706ac0cb81ac83b705b40ed46c5a4c6035a352c35f29c91a7e0848105134119767e794e4816f0bf43f48edd016e0a5436445c782da157205bc3ff05fa1fa421b833f016e03a407285c719820b0c68645c78d4e197205bcedd07a60eec3f483ff05fa10dc1a0904b0b8e1a7c5d78423004e170c87880b701c91a7e2e386a707fe0bf43f4843720960ddc1a08fd91dba0f541e983bb08621a7c3df85c30b7e564435286c50d4243c42cc8027002a04943a789d30c8626f23a7c84d052a4302352c3ff0fd20bf42188edd07a63f6421b83410b8e1a7c3df85c50b86167c825837b073a1a948788a411366276c54d81030a0d1a963f482fd0d891a7e352869f0f6a1d3c0f845c787fe0bf43f4843706f63f6476e83d507a610c466087bd27d6171c2e185c50daa009c00a8ede8e9f0e3c362c6870d91171e3a7875107fe0bf43f48437209633042e386c49dc71c847714ee58daa3032771c231163d3b7e0928ae90a891b1624f86870d893b763f493fc88630dbc1e6843084831ca412083569d434334ad24e558d5a090435945f98bf218d421f802a9be746a415484bb2541335e1528df30cae0014000827b1f7e24f25e9c13517a5334e39595d299235314a2a4c8f8cc2128426393af229244ac7fa41f3a87a07ca601c23518052e062738448944b323c64887d518b927fe23b862d28e522ee23293b2908b1a8440145598caa225222bc72b0e52115a0cbc1970ab913fe1a0833d03e90b5e084831a852f1f4c2bd8cf68143395416b85ff01420a5c16b85ff1caa13fc736828f1cbe57c47fc429789fe39b473182971cc2017c21a8497092a10fc246802708761564217834b07f20ff41fd8193108a536473782a71431156627f8e6d00be10ec7328497087e123419f833d058221142ac8e6e908b18d435887e90d6d0b5e27f8e6d1caa211472f8ff9117a0b5caeb48459caa13fc7368845051e45bc6ef4845908a0054014805f13fe22ec21749ff86de0ddc11448bb85ae017c24a802707f20ff4528819329b10b5e16b84ff8876399423284ff1bbe00ec21d8e652622399a050c92d1bbd017e733805f1cbe10ec8738e6480bf017c21d8e65014222ec6ef84650076400245dc5ff052639b432b8e5522e60a4c73688451cc2089c1108015004e335c669803f1c8222ec8a48715025a577c05a82cf12cd22ee21f86d50c2d211614382851176377a050c05f144a377c149805f144a377c1428e611cda0a3c73180a113fe0b3c73688451ccd27fe24a802712ce02d44de83af0742284c4ff923f2059028621d8e65048e399c5c080a11ad12e0621d8e651cce118c3038a750126261a512c8bb0522398c1438e61144a10547384a259cc210ec7328497090a10fc66b8cd30f1a1a3c35c8e6f0c620b141538627144901ee232961a80bf01ec02f8e6d0c0e298c21c8b81051e377a5c0c05f117739b421d96551cc901ee21d8e6508ca017c7368e63052e398421d8e65087e22ec53184390c2e08843848a0114d24a2cb0d86431222000403d91d69177017c16bc6071cd90a5e72a88ba80bf017c7308e5505160a1c7318e5f05ae182c535868914c5017e16682971702017a74cc46524552e0621d8e6505224ba472f48bf8a7a027202fc05f0d0a299a3c6c7730efe452202fc05f0d72299a27fc43b1cca0a4c72f828d25d2398214bce611cde0b141538a1a80bf017c3c682971cc639c47308415086a0e9c523843b1cca402453687c90f8e298453484650a72296a14bce711cc6017c3b18e690f1a398420a843509fe291c1d489c5117e28c414b94d9044e087493c8a6314022f443248a68917f06e4a6c44ff9cc639c43c68e61082a10d4518805f0ec639a43b08e6d092a121421f843d070a2e046ef803b226e06540d1859b1c8213fc8269039117d2e0614994b7201222fe5c08a688f1b39c4731805f0ec239b472a82d7851a0a1c6ef8e5f2bfe07e430588bf1fe220cc1d882d680bf398c24a843f0f1a395445d8e6d051a0a1c6ef8e5f007657fc0fc860b117e017c55a923b1066390430d8e6905ae06549224e5588761194732478d9ce2398c7308435082a29aa3bdc77b0f1a452245dd16f1bbe0a145d48e5e908b11bcaef432d8e260cb22c4c0ed0aa213bc8fb88b511763f0c4228ffd0b11218e2529497051a039a1f7c13f2629076e1f790d103b6218c4504e5187ce41fa34dc41505a511763cf80650d3611fc31085af0a0611722f8c6fb0e7a17c43684e3f83fe48543774e3988de42f2702c5dd1e4d2dfe15792a484bf097c17f4697a30e20f4491865b055e12ec5bf86969bfb09449854cb7855e32dc9f04defa5b64c944944d7f8e82021a68ec0c920ed2f7e1e9843297930974a374173a7e207542ab80ed02e620da5e2d5891a212df65be8bdf0fa22f125bec7cf0fb22f222aec55d1dc92d7667281f0923701c4317845a918745b4265426b8c4e0a9c135455d8aba3b7423788c3260a3b7a2aec55d1bfa246c7718b5d08de00eca3884ab258e3ba25aecdfd11863b7c6bf80e928d64034ae78e5092371574b1c8dfc8b4312bca8d84ce8abb15746bf846f21fe394425784cf11b2435c149928b1dd515769d282931dd5135e4928fe0816702cca4e449188c612b402082a7293a) (ReplayFast.packedGroup 6 0x497655087d91565491e00e848d01a2404435393eaa48b10fc384861ca47710fc30b522595862b1c3e38ac4a4431f34561521d892a1c2c5745217892e123490ac3fb2d2d4766242801505e202ea8ebcd1f230d46e64ee89db0fa6273a8d8c5bf1125461e1798434a18710fc21d90c2a3073dbc4c45173942629fc3258ab496e72dcc558516d887e10ec19f83770c6a41428a7d14f22da2aac3e38aa8a2db1f343e98acca29f2b2456587c9154d3e9e21f843b0d463e9a8a6d00914a9451e8a38acd0fa22aa28a3c7d70f962aaa876d0ed15921f645545137892e121421f868f052241da892c52d1515077605e81dca20f2b2c3e58ac8858f102c1635103979e43b43ea87cb27d62b2a878ca0f06ee299a876c7d50fae2a9a86cc9b30faa2692863ca770472280a861c6a10c61405619f90149ce310fc21d8e7114c942f6325864d156542ee21f843b155a08e4505504da09a2b0a859c63f141d427639387472291426e534863b14c50c661ad8318a11b2ad431e8a7ea0a7125c2468bdf06ee271c35b4b25a0a62c9453a50538c7a414a844ca6f0c7a2a1a843c6430c8a29f283fc57b139d41ee21d809308f1286e53e8a7f0f8e2a023b7c76f1435412e8258a129edf3dbc4b350778e12186a834c47920bf14fc04b50538c7629f2828cac3157241363218a0e8db70cec36d9092a08b411455e504b94021f54508504595761f545325041957a40ee56486431425408653e90018c8629da7feca5b14fa1f5453f4ff9958e2b0c3e78a66999f125c24a837b199e10ca7f8cac515861f545334fe1954a2b143e98ac29fa72b1c3e58ac482e30e240b84fcb80ba24f2635c49518d53dbe32189909eb3125424695c69ce308e45004bcf9e8a10ec5e796391e752f3e70d8bcf1e89341e41b925b1071322651883a7148d2f3e5e78f21051a322267bc63f14ed32267ab843b1e7612a46448bcf1e4245c446c88b71ff20a147884bcf859a322467b843b1e7612a468382cd090a0054246917111ae3f1414a8f2f086a250c7388f591b46036489480bb12ee1a145e78995074625ca7acc43b19ea3cea76ec729069e0d4c39391029a3f121400a83d30175341e6838e71191229ec21d898d01b211e2683c43b1e7612a46448497091a45c446b8fc5244a3e8c7ac4cf79eae07a42d080a0991310ec2318f3a990f10ec8f1958e8b13066401f858899031c3c30b4c7b84b211cc7b74225843208940154c71826a0db4846872e97330d048634b95972a0e7c1d68b9898db029c2b28eb698d7009c62dc18d078e064a628c7a90eb130f6013923e98573e8c9929348984712acab14c098bb63d1a2c5c4ef0b16467a601d09f248d2b06260847894f30a9cb3047b9a7ae384a365c6cb0f4917de31a86370bee1ee426186b28c670d2c3d8863291eb261453c8647158100c601884ef08e623d2600c6850fda1e5a463c4b3118d2ffe1be8c02866f168c865903129a20cdc9e34be78b22474a352c1070d492f7e1bb82f921a92efe3e3873b26c91b3eac386cf1be2069c7094bb38e9a1e625b1c3a1075630aa40cc7090c2d1dbe51587d514511b5e379907f0e5e0cdc83d46cfab0e38322f8c56b098a347a2e6c13b081616fc0f8889324f217b22a1c13307d2207a284c6f30fa61cba283c35f02061bfc1d8881888db1fbc606424f849e341c643439b82fa0e6a1c9c13520a9093e3868c3d0e1631ac3838c890e621ccc283824f18b60e4c1ce83a718a20fe4219424f8e1a30f42838b6306be1c2c63581070e620c043848c7b0e0e322412783ad26ba2224447881d2062238c236852318e215ec3eb8bbe8a0f1cc43868c3d0e1631ac3838c890a7a14ac6388c6d0a0e2f9ca7888ed20ca142462d835b07d20eb47e5841c8a131c2c635870d187a141c5f3870719121cc429e8c710af614ac63686f119024f9c0848bb329e223ac39183010dae308c1f98543067208b4284454386ba14265e58c088a0f1cc4399870d187a1c2c63586f10a0e142462d83fd282e10dc1ce854306ba3b722a1c2d717be2eca284c70b18d6141c09d870719121c3461e870918f60d6c1d683190e06081c07e8c0928662cea283c52b18da1c1c644853d18e215ec3868c3d111e2074471894929c62ecc28387310e1a30f43838c8907fa100c62d8c511f9633da283c7330e621c2463d870d187a1c1c6448bdf18b60eb47e586070ed90e4e3868c3d06021c2463d8c890dfa2d8c083835f06362224447881d2062206c4718949072611b42918c710af61b3c303876e88db2d8c37e84e718da150c39184d5026a046428494190baa17c4258854f243a16ca1c9c70d180230f2127d057187a0d7c1808c81039e0fa41c98c6b0e1614bc28e873718e231b42e68c090e4616942368c89075a1f5c9079045115a093c420446d88da141c794810307be2eca236c39d07560e7c5d98c510b2211b21c9d057187a0d7c3828bff20aa212444590ad26ba0e7c6448c510e0e426c1c98c090d12081c63d4c81826604e45b1852b18d91b5e1fd837b181a1b5c3848c8118120b7c21b4c8198f618fc643937519013f2e1c0853d208631c43eb8c889f7f0f9483f4f9b8b1e3e6a7dbc0c901c93e962c08c969f371fc482e4f6d8b22409a7aec13517fd0f2e0be840307953bb61ed909c9dd70f1c5e74ee9843a517a773c37705d610ba76fc36f079a)))) (q (q (ReplayFast.packedGroup 6 0x17e5e787d702a6017c04281ad228e49947eb86d50e6e16320d6c08502a6017c29785ef0a0a14e47d385cd0a4610243538fd727d61f0436a87390ea6167c29e87370cba0ac41f486d1140a2a244d48a83035a292a368c44114162ab44d78a9514a206b61b1822f026a113418181ac8cbb280c5378a75134e29c45248a7706c608bc37e81350e46135418183e5282114162f783e10a0917be5e7843f087a10eca55870920b214f42838fd31516283c4d88ab90a4640e437e83630e4208bc54c8a53026a0c0c1f283a3103e22248568543a0ae28fa042c15300be2f3c04285430a5e17bc32e8fd30a72141c2e6465d892e123421d93eb0a72197482c85070d61197632e8a7b140629d43508cf68cbb0f84350865d0882282c3228aac8cbb422454445efa95614e42e683930daa1cda2e6ca81156e11045484543979e1f5c21f843b228e288459183e715261c8c2a194ab20ae1cdc11c8aa114721c2c551830106b62a14118844114e614fc4d68135287d150e5e792650b1a451a042c15300be2f3c3eb8085228e499451089ef0a8616362c685071541163650490c30c7e2a8a2a1c3e7179e1f5c21f843b2956415c39b8239154228e43858aa306020d6c542872104621104539853f0b1a26b2042c153010a150a2c6d35d02663f3a2a1c05f179e10fc21e8fd3144e27d4297852307ce2a2c54c87230b1a2ac4a558709141e14f481c8363045a0b3c4d88a5306060e8c2a1903c8b1b1104282c53914f502160a9805f0052005400e80270a7202144e48507056a110429789ca810b054c02f8539003a123406b852f010a1414a55858d12fa11044c3458d816a42a2042c08512f1141e34088188a0b14e400a801d117e106621d91e285c7288c2208a1e856327c422089ea83bb0d9421f843b0a863b8c11689890472259a0d7c43f0876431a02fcbcf0faa103c00e848d13b63fc488381af00be29543a98fd701ae2644042c2f5016a039202fc1af179e103c3ea805f21b22f3c0ee8085179e103c7f8899105d21b1a042c40f1fe2123404241dda20e103c7f8848d0d4e02164c882f5016a021202fc303081e2f3c3ea90ed220e07740d789f707d23fc41b2813300be210415886a10d4e4114118876e856308ac5e78ff1087e10ec31c9045046208bc3b7904b08120b8a0eecbcf1fe210fc21d87210e46411454d86a10c7216e41a587c080bf2f3c3ea81af13ee04cc1b283a307d2441c2078ff110c222b420c82cd00be1a9ca6a82c50b3e077202fc40f003a12343b780d7054a017a0d7cbcf220e43b42078ff10faa10ec2059103236216fc5918c730d221a9c52a87bf15364114645876f18360c0c3a083a3046206bc15889b306ca04d440f889b111214142c68a8c8a0b1f5437e84d50da24d742f78a4115660cbe113954a85632f3c2078ff121da441c2df840b18e641141188505027605ac0fa90d1017a491c44f943310fa412c16782b0835f08c420585bf179e1f548d88a5507460c0c88186a7183610ec5918c7319162a6c0d785cd179e1f5454686fd01fa08c418189b306ca04d440988e1283215cc2f641af81fa047409189b316be290409a865c82a706bc0ca8015004e0cbc0a9905729d1054e19780fd075e2f3c3ea840f087e10f47f890ed220e430c822872109fa14c428c903913662a6c52a8365026a0c0c1f28153108e227440f8d7f046227dc3b786a722051416205929c8727102ca84432f832a2f3c3ea840f092a121400a80270b3604b409390571fe243b48838a8d21861604822843b0a7614947fe8a9b089a3cca0d7c195179e1f5c3ea840f092a121421d832f07263fc4876910725d606bc2cd8a8d0b021bf48618cf11d9e33cc82284650c463ff476885210952498454d94790e7a497a0d7c195179e43b488392eb0faa103c21d8ecb035e290498f852d2d663ff42318eae835f2f3c876840f262a0ebc1ad94e5111e21745e787d521da3b2c2b98195220e4bac0d7843b0bca146428396b31d66141454d4ecba64e14645208531153626cc09a85069d7f10ec7678485002a02ec14a828f05123b648608ebf1d8a2cfc7264a3588822a821f0cab108822a2a1c9c32f20ae065490e843b07c214e41c9846508de3b321f0d057032a4c2c90e83af179e1f5c20782d91d960f845e7843f087a451c81c87091542181c3058ed905223afa1c9c3af179e1f5c5398a3314de14f41ad94e50a46269c4478a7110360e4a197ca3520ae06545e787d5081e43b488392eb032e4c7c9938a8d020a436419787171566110429d8ffc865f0dcc944832f051e2132993c43d0e32140298fc195179e43b488392eb081e1254242843f002a10f421d859b0e3240e452a85e50a5a3ff42ae906b02da02ec4fb81ef01b2478a98ac53121b128d60ca8bcf0fae28d490e869f0a7a28e40848a84946b1f5420790ed1482040c08490d90a622a3234fc69f146a040c4d4521d8a5e4872989d14714da29ac3e48a60a623206417a940aa4c7498c53346db8db64272985c495090a1664297859aa4cb2b143eb8aa4979b2f341478bd09caf499472b52ef8cae01749a752eb892a009c0c891b10319441e88387d50f9e2b32974c65726754b7e3938747254f34548a452a5887e511a40cc43f10314a8655287d915854a463248a08a4cb499455587cf154d49963ec87d11595498e56387d11549) (ReplayFast.packedGroup 6 0xc7436a861715610f3e03c916d02710ede3529124872704e40428079158e0ffc8b68436849f04e40428079158e0ffc1278437067e0ddc21f843b209a18d455d424f80f226441788138835701e40d58ac3035629ec127864d141d093e09c8a7b05d604e40428ac707fe017c21b864d21e106ae03c8139010a2f3c21f843b03562f7c11c8acb1436190455f41ab80f206ac861824f1422280c3208a0c849f430c81090c30c9a191455d41ab80f202145e78acb1436193450a4079835614bc09c837b0e4a021403c8ccf08660d141ff91490e1214e42e64079835614e40d5852f0272021421d83930cba093c2e68a91148a52ac82c85230a7a285455f8a9f136e0d7403c439382720dec459839323b202d468f4393827206ac1bd88b305160edc1e7852f07262064111439382720dec0d5801d091a276407080d71dca0e4a1e7c015003a22fa1dbc52f29560bdc111c98712f211044be41ab82721d440d5822314f604e41bd8085158e22cc1ff843305160f841419244846328d454242238a7e14cc0d5854302720dec04281ab158e0ffc219839d154a1bfc54589b10af61a94083888f11c6149ca0c8a98835704e40428495090a0054013822303560c3c1188aab049e14fc29989b70b262a4409581070af63ac2118c37b21aa2f7c17e897905fa005400e843b20d106ae09c837b0356021482b8a44835706ac09c42238272021460684610a0e0dec38585cd03570bcc86a413980be04e453383b9044606aa09cc05f14d22f3c0428a6d044628c437f8ff106c21f4c53081391126291c1d38231079e3ff219cc1d50ab908c629085ed14be15cc29d852d134a297408390ad2832238c447413980be2f3c53487d314c2088c51883610dfe0c040428a6d0b3e16e42df8a5f13ce04e41188a470e820e9c1db89a506723ff41fd811907e50fee02f8a6906c2239c44590ad07e714b452e433980be29a418083610462291c09c871d179e0ce447694510bde190473843398272119428542318272017c534871d179e3fc40428a6d087e10f43a99039255e3f5c350876f208a0fcc118833911d618ec08c8a630e2a29721dbc05f010a29b45e78a690fa629842dc8a5f0b7e279c09c859f044628c41b0871d1fe20c042988a5d0232239c47683b728a2430c312904487e310ec7994223a0ae017c5e78ff1010a29b411187172186426c82242238e4e0c1c8a48ff114d2430c822909b2a96088c321904a879f430c28243b98a0e298c29b8a5d088214fc52d41ab9462299c2838a63134a06ac52e844114b6149c52f860b1eb906ae2838a630e1614cc39b8a5b0c9628020b6c681044210e2042c05f179e1e74042914f244a16343e38a6903562f3c3e383b902da0eec21a416d979e1f1c520873b0e3e125421f801d091a009c21d8a5507e20ee421a83d313b606441e78a1106ee08e482989c7086e2aec51483fd0d2627dc06b816d1dea0a9472e43cf97320e9c1ae83fb145208b41e7843707fa171c4fb43cf86020cf41bc89b3020653944448b1f079e207a1fdc35d074e0c041fd8fa7138e2aec1bc822f1366040ca728889113a207c04383cf826a27dc2dd8a9a8357021402f8bcf0b1a1f1c534879d244a453c0d583cf230d06ae1b781db179e1f1c52a8495004e276c0c883b9086e2e641fe806b13ee26cc09981aa87730bf44c841db86de0fe41dc843283571cec1d4808702da076c45085ad10ba2a6c0d585810a322a32300c497092a0d3c1fc8ae48b1b017c5358bcf010a1e7491286010b1a1c82300c601157a021481d472180be29ac5e780850f3a48941bb82f904de1b24368c29108691806042805f14d62f3c3ce9225087e10ec31a858d932a0d2c19f8adc835b192455a40858f3a2f3c0d680850b1a180432ec52f060e1972300cbcf010a16342978a8b087628fc29185390a7a2a6453d89b107c20d7ca559059141e2ae403cc079089a2f022c6cac50f922a92042c58d010a14fc29c8533136a149c5549057151e2a7452185a3026a041c1af81192d4e23b2042c5070b1a021453f458d8a0e34540d6879d179e1f242c68aa10a5e197429e8507147614e42978015004e04ac2978a87135e041c1af8a750a462a5430090bb089a11cc5e04601802a007421d8247013a41222c6c73b179e1f2438f86fb0c0214fc29c8533135a149c82b8a851526163451c4601979e1f240d686010da21c843a88a848e4314bc21f843b0c96281411c863d15111b46539852f14dd180639d8bcf0f921c7c220860114e519763928497092a0054013853d0e1a45243ac83f907724d8c0938bd08c03110437d853d20ae148c4d38a3314e2163626a831d8602182c30093c9063906b63ce805f179e4c4c2978a6714ba141c29c8a630882296a02fcbcf081e017c3ce87cb2626441c7e985390a5e141c53f8153951e110455a405f80be054c5648bcf081e06b47fe858d0c9a412a2f7cff1045e08b48228fa70edd16365648bcf1ffa10fc21d82390a0b190482241ad80be054c5648bcf081e3fc456690c3208a190c825907b1329054e02f81530a0e2b120a9c05f179e2ad40a992650a7229fc220852f151d054e02f8acd21862af4390905714860c041ad808514fe14cc54781530e6e149c29f86d5153a26d46518135145641541f382311f99054e55a863f1425021655a846108822a3c385873722e5)) (q (ReplayFast.packedGroup 6 0x4272175c09505be0bac4be8425823a23fa175c09512360bac00a801d012e321a175c3d717960bac773834f068a1e34212491b931a02543f991d691ff1c443b748eb8e224272471c4671b9d1dbe21e85910a010fb621f843d20a22dcc39483bd0e1e40fa1dec43f087622fc31842df85be02541de83ed0ede263243ec70713211dbe04a87470e4e091c21f843d1a2a1a8437789890e0e3dba1dec999131a025421f83bd0d271c3c60743bd89ce0ef434989830ea2264416f8649130d1d46283853904451a4e5e780950f9a0fec4c843bd812a1fcc4c642f991d6238a16fc96705be263404a82f90fe61b1a16fc967012a10fc21d82df04721fcc82942df92ce22fc90b82df06ee02543f0843685bf125c21f848d08760be416f887c852f2b1c3498ab882cf0ff409d8bae82bf23fc2d389e082730d142174095812a259c4c68095190e005400e8097013614ec29f813902be200c861918282bf025400a801d190e025c04d852902be059c29f853b132a04e43e2898d0ede1fa4035862512361d4424a848d0b920dac39789311266227447783bd052e28dc19b8a44877b125424685c915262aac5ea89ef07fa53bc217816b073a4d9c5df8a4f02fa273a14bcc99052e25e452689cd07f20ef48a24979a06253c419b89fb14b2277c0be94ee9237025400a801d190e025c04d853512f924265598643155923fe2cf85a30dfe281a476c59f0b4e168c4fc86ff153923ae2cf85a30dfe25fa473c497090a4b5434747518ea22642352c6a51425238e2d38962917f125c00a8023003a1234013843b1caa17e43564751812a1d42370c43f087a0c1c370485d934a28c45348a5f10ba2972459c7211911228639287271001227e5618a99136228fc42e8a8a91372b0c55c863b156121f611c86b0812b263404a899490c30d04a1a485d820e31c2212c425053921061b0906f286d1bfe21e843b028e145a1b6c36d0e5d1ade1b6836514d1189637f86f314810b2e03c87c514c229742bd833711fe177a04ac6b70c4a0b2c3ce8079092a12140148015003a123401380951006260429985270b2625f44bf85c90af6168c7a340958c4a25dc35b809512b610ec23c807500f21f143fb85210a5a26444bf897d0de61634638895f01fa041c64e896e8d6f0b2c21f843b047234543ce8497002a0074246843b131225e46438099108221745ff86b712d61a4c32c485d93121e7421e801d091a10ec4b18f5907de25fc22685ad08de3e0a420c7251081189603c843f087608e43fc862510b9204e59290bb14ee191c55d462580f21ff43fc837705961cec3e2843f087608e468a8029002a00740138479012a01d44c489911302256c1b68509126224e4865881b00e60ca44b1896b0ee22f644bf43298d264dba165c07910260b2a04ac43b012a11e2165c625133201e421d87e30fce0b2c4308479012a01d40148015003a009c4c88977130225ac4ad83671ca214241ce83ad127225bc40d821d06e20ca407e815090c301e43f1843f087608e442ec98912f2210632089908c4b1dbc246801d202208d4312899890271fa44cc47d380be10f421d81470a2e17a4aec405f80be01e4535408580f2021456647c9844219723c9c6d50f791dbe3b782ef13191dbe3b789910ea3321c00a801d0ea11dbe4ca8079131a1d76396843f08761af431891828ea3417c04d45a58b4a2a7a390c3ad074628ba385c3e50746106a352c9fd075a280232ec43f20ed192e24c90f28c4b1024971460187fe18022f7c03528450cde3e483368b7711bc62042d78e0a0b5a2dcc2e91a390d7e1af90ac8b1b0ebc6084585802636522a1c03b088d01ce3e480728a1712fc4ff450587be3e6a236c37b116509962f28264889f0124ad9443185c23ee21fdc70708d90fce25f891a87db0ffcb0a40798eb601e21e7c4bf22cd0edeb399498872700d49f2412f896a04ba03bc00100ed0de601b965a863b12dcb024303890e568a173c5612a8d093e7e19162845b1aa48cb41db8082113a0d5c489232105060ce8cb0821701e402f8a6b010a2b3468a810b158904e603c899482170ffc3938029003a10ec17e82e705f21a84122810b23c611e453f410b802a00742c2407982722f3c03c810b229e0ffc7f08495090a005401382f3294a02dc21890d5086a46e42cc91d706f20eec092811983222132085c1ab0a76046409c8085021605041278435039e52941dd8c6b13be171c52c41418216073c0d581190272076c21a94a5016e0eec63589730b8e257a085c1ab023204e400a801d087608b40858bdf02825294975410b845a06ac08c8139010a27ec127843502161e4c0428139086a0a540728998821707a40f2810b0bd908b608c8139010a0054013822d13f60ff41278b99086a10dc0f681f103d20c0c1b7829513be04942f2884c8607529409c424f85fa2662116c139023206ac0ed90d5016e491c866896283b72f7c00a801d0876050617e905a823306ac09c8085003a2b1c1ff8521049e1c7454c8393059a046451f81db26c6294c4eb92eb060614ec4d8836d026a171c4fa93eb0b7e1a440a080bd26f60aec17b8a27141e08b41f641198356046429d89b08233093c0d58bcf010a2b1c2908a99072604e41ff83cf08660a2c1ce86f30e3a10fc09a83b71112223c81888e30a5a2a2c26a8107023213cc2cf875d1212) (q (ReplayFast.packedGroup 6 0x9c136859507560e845198a490e261a145d9436b873a00a400a801d004e1094a76826d075628ca19ac43f0052005421e801d004e152c3888cd30dde1d34524839f074228cc3b7826c86131f445e78029002a007401387ed14fe06bc1ce83af075a0e8c1368a3314922f440918a6f01123bac4f441af8fa22f3c3f68a7f00e62554832894f11de1cec7da8a6f18fe0d9429b89a680e7514c039859f0b4627a437f8a7080d70bbc035813f035e0ffc3f08fd91a2a427438887070a9506be03582ef14e62a0453d87f3179e1f341fd8a7c827f0bc404a406b94fe01e403587e914f501ae53f807905de01ac50181af027e29da0d7c1af14fe01e41848a8114e629c42d18a7f0e7601e43e28a7d0ffe0dac7d38509143a24c41fa9686835f29fc540873b00f21f1453981af14ee0c2453e87ff06d63e9c2848a1d12620fd486587a500e6167c37f89e886131fe41de41af94fe01e409fd0870ff229ea035ca7f15021cec03c87c505de29cc123837714f634543fc81af14fa1bcc184806b1262432c1948073143a1dc44f4406ba86e0db451989a7027e01aa184ca7d0de601e43e28a710b460c244a8907d11d21424a1b836d066a2c9451989a7278e53040908a6e86131cec03c87c5012a0ca41849439143a27a4348843085df0bbc53d430987ee16b4a6842ef8a8e280c2c88a7d06d60bbc3e287fd0fe21f9c52d8a7f15020fac379872f127641949438a7508360c22177c5471406164453e807914fe0bbc30e463b94fa280c30ec64914e9164604a87f705ea01e453f86850d91151e2a38a7d0fee45fc03c8a7e8a8f091c0d7872d0a8e01e453f82ef1649151e12381af012a10f421d87c50ffa1fc43f385e914b629fc54083670de61cec1f5872f126224cc49d90cb11164194a2987a306521a4450e843113d216b453885250a32145c4d38a6f0262483c9ae839d20f228cc07e8ee888370bbc53f80790ffa296c1678a1d1f4e4002184c41b075a28cc34092a485df025468a87f10e1e19fc30e8bcf213a2a043e78a5b05fa127414784348273088c546409793b60eac5204095931a04e4184809712fa345404a8711213a27fc1778b71179d0c262978750844729f42208ab2812f139c04b8139061214f42a382228613025c09c83090a4616442a384e713fe0bbc5e789870b9a11043e78a7c8b230bbc09c8095087a10ec3a390a48a8f27fc1778bcf16d2025438789d88613025c273898d02721d442a34097827214e429d8095012e0c243878986861327fc4c682ef179e025421f83090f9e303c55943099a2a025484e8309156d025e21f8015003a10ec23c809704722d0c4c443df94d2426c53186491ce10c264c6809505f310fc60742f3820e339a177c139012a1fc44c641dd860e1c4c3774139827225dc0148015003a009c4c081dd012a27d43ec887c83bb077404a82f90b2225f421f843d179e1e043ba82ef12de0d6c179839f12e60c241e590390dde258c4cc872b0e4a25fc472899085e702540ee87750f021e2417942f983ba025424a848512be16543888783179e1e243ba82ef12de0eac179cd15138d0bbe04a81dd0eea1e043c4843f087a0c1c3778343065a0bbc27d82638e4a098a177c495090a0f7483142a1951a2a2431d8a8683bb025400a8485054202ec1ef8139092a00a421e801d091a009c21d8977130226343428c0105e626443e287df0e3a0bbc4b782f9060250dc3a683cb0d6a24c47b689630b9e25ac818897d29e207744bf895b0a5224aa177c2a1131a0254242801501760bcc3ef8999027225dc1ef8c0113221f143428029004e00744c0871307ba1dbc3cc895b12fa1ce44c194ea8543025415082ef0e0e1e0c5e787ed13190bbe0148027002a00744c0813912ee0b3404a89910fb22f3c3a2896f060e1c4c84e880705de1d723a2c13912ee26441b387d9012a50dc49d90651f5223dc4b189730796257c1d5833285f300a400a801d004e26044c8899912e60be44b78745286d27261b388e48c3b10fc33f861c8edf048c3b7498387d624c486582f90f4921069508a6685e70f7c82e42a185420bcc3c1c9f513050bce1798139012a10fc21e8bcf0f062104b398d152209210642080948f072f3c17980950f0621063f689908f07345409c8bcf2ce602543c6829c85e70a8417980950f062f3c68a8841032a1d6c21f843d0f0e441465d8d29007643f2420c2a10f062f3c68a81390e5a025484e9073100d1e0e39689c88543025438382a11322260c5e781390fb225da150c2f305420254389896e854302543c181cd0e0e264407e80950efe1e0c3e286f11082080c15045898b123d1a4b3c43f087a44144b386ee93ff04e44bb49c98272025496f8e5685e70bcc68a8029004e005400e8981139227d45e78095092a10fc21e848d220a427488c899905f234824fac13912ee02543e889d9a5be26624e4c13912ee02543c18707179e1f644c842f3812a1254013923f05e5271e0148027002a00744c08095092a10fc21e848d213a1bbc4cc911905f23ca24d8c6cf0465265652f85a314d9057e0af8a1485e743ec4af42eb802a009c89c42df824a140209cc09505be25f438882eb12be0bcc242801501760f5421f843d086a259c4bc86ef067604e24bcc343069e10ba4b3c495004e1d343ba819121f50bce179898c9237488455248ff8e0e) (ReplayFast.packedGroup 6 0x301420e89f707ce16e451442d786b622b4455888d11de0b5c111c3190ed61db439e82b0838b01cc0b7862500d6345421283cb035e0b343938095087e10f4111836b14820d6c0e28a5520721c54559839b07ba113420e88ad111a0c64307876d078e15cc7cf439b880a1d4c21283e9073627da0e2c09507ca1d041e18ab307ba11343b494f50c1e15cc18c80b5111222740e290d0889b02544a38949111a419418c844d0406081c4d9930d14210f761ad80fd023a1c0c4d9888b115611321e1c3e51a2a10fc21e87150dde552c1018319111620744558949089a53d44d98573023a14021b5c07302de18940358d15084a0f2c1b3872f044601cc0b7862500d6345421283cb0e4e10fc21e89331276222c477906507ba1c5481c86ef0e72552c3b582030ae60c642808a2f023a0f9422689a085634b7480d9390844701cc0b7862500d6345421283cb179e1f7c21f843d056211041b5871b0462088c61890390af60564335850886d71094039816f00d634541e5836b128e223483e83c30632080c264c68108710f6605a849c878728e4520836702b10dae0358d15084a0f2c039816f0562430c1b58bcf0fbe18943b694f50cda0f0c1ec8a410863190451e43d9890a12542c98319111624cc035843b08ca3dfca1b83c714a90dae2bd836b154d0f0e1018438856301ac54690c30c822a220b7c07300d6345421283cb035e05bc21884c904620f0c54683670de61cbc499893b11de41941ec85090ea60ac21e1c06b04461bdc1b3872f126624ec477906507b23ed4284873905630f0c1cb8c0505610f6616680950e821da433683d928391426525844114a11326393843f087a1c6409190390dde4c9c39c857309920d9c63e44c982464c9c2b9871914aa2acc1f286fb0ed62524832844d0a8e26ca218c16f00e601ac68a842507962f3c3ef8495090a16642188aa713b60cd452a8223156615fc1f28a8d0df653d4090894913664194226c6b7083910c6035816f04d90fc64e5844113a105be039806b1a2a10941e58bcf0fbe1c9c24a848521861b8439c87ab0ea610c42cc83f102dd0486090932687e30fc47df8a4e87e31bcc1b38159126623bc3b5857f1f7e270a0b7c7390bfe2a9c4ed8a550afe0f941f889b30d6e107445488ab115e2274477890521a21db42f1816f099246ca1f8cabb087a007424683ef153611341f8443180d6345421283cb179e1c9c37087a90ea61eac39c871700e606bc21885090a8f046c1ec92888a1329541f28aa7059a10f421d89b30d6e107445588ef1f6a2a3409194c10a92284428b82cf257e28a2218c7270dc21ce40358d1507960d9c379872f126623bc3b4866d254901ce0358d15084a0f2c5e787df00e62b22212c42500d506be03581af084b29a4861864114c9108604a87532012533c2dc8c6a88371bbc1fbc71504d90fd604e8245251d0f76035826d8c9a09b21e5d0ed213a23ac387925d08822a143ec8a8c835f01ac0d78aa721860dae3208aa286671c3c84e41af9a2a06bc87687d9213a1c443878138835f2f3c3ef81af06c60d9c35b835b14222b244d98a41066a29543a083a3066622ac4778fb5151a08749e643358e4e10fc21e875320721b8438c8138835f2f3c3ef81af06663ea4210839d07ce0f9419a8a2b13c628641d78753072e26fa19ac06b179e1f7c0d7833308420f9419a8159127224147d4809521f20dac8f689e50fa646d42a4436b8b3e11bc2f04335873a45320d7c1af00d50bbe03590bd04db430c40941af915a41f40ac90c31576025421d864508ca284417d8f1482b32f3c3ef850900e719048618abc80d70bbc539806b14b629ec0ac807314fa1f641b38bcf035e1f7c53f826d115a41f4284426d8052005400e80270e160ccc7d48a49073a0ebc4f48753072e09b20d7ca5b14e601cc53e87d9179e200c54083eb14e629f43ec8bcf06ce345404a843f087a1084456907d27da29bc38881af066a1cac3c691051e260bec30b863a866b22a486588ad20fa29f453885a30d961cba0d7c36b066901ce52d830915021f441f581af179e0e743f68a7f00e60eb44aa8a3320ca107c501836308410c2668a83ca82b329ec68a806b05de056418483cb8fc623fc02f430985de01ac53d815914b629cc53e87d906ce2f3c3ef8a7f07960f74284893b20ca0c244f48c05073a0eb4a768a3286130bbc539806b14b629ec0ac8a7d0fb22f3c3ef8a7f07960f741b3843b0a1224e4482893311de1bcc24a84850052005400e802706121664136857f075e1dac2f185df1e661cf439f84ab264624a2184c13b012a0474a198a03059e0c221eeca7d14fe296c1b38a730fb229bc2bd93ed12722414539843d0876177c2cf94248797152c52d8a7314fa1f645e787df14fe10fc21e83cb075a0e8c5198a490e3240e21e5ca7314fa296c3ec8bcf0fbe29fc04a93571ca227a4184c5b91439056668a8a5b14e610fc54087d107d62f3c1848a7d10060d9c0ac83cb134e152c388841d115a334c83e878d06da1bd430b8a74879729cc54087d1179e125421f843d091a0f2c537851f0b9229c42d18f291a4244121e5c3670fa24fb449d906518ed05665398a81061229f41b387d11a2a125421e848d08760cd41b58a6f27da24c481883f507ba28cc1cf8a490796173c4f4892b02b229c21fac39d092a12140148015003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5bc3d487ad0c6202d424e82ed05b60fd20b7c121012a05bc04b83d882df05bc21f807300d610ec398861723c6048404a8015003a22fc1de8659016a0a5c24e82f105da0b6c402809d0a620b8a0b7c43b00d6478c04a8969087e01cc398861712321c94ae6843d0dde048400e87ed0fba44143ba88bf077a196414b816f039a127481a82e10c0e288a0b7c09501be0b14513412180e61c94035843f087a10ec090829b0e0e05bc3f695cd0dde1e343ba82df0c2e0f820b7cd15061e2f3c039829b0e0e01ac04a8015003a42741ba881907aa0e3c39b82f51dee027429b853d02dd0e3e5e7807307aa498c297838e86eb01cc14d83fb004e125414d80730e4a1c1c21f843d0dde1d340c8909d061e2f3c090806b002a00741ba926313ae14f429781250d3e0e3c922839b295602721cdc09508763bdc1428b4108c611c46bc438f87c201aa1bac29b061e01cc3838121012a00a400a873726210c3e14d8d150d0a2f3c039829b0e0e0484392806b092e1254242843f002a10f4011848d004e10ec377909d0ef63fcc3a6819107f6498c29e852f024a275c0b6869f08c63a7c76781a11d910a6e039829b061e021402f83ff06f611b41458432861f0484039872500d6121421f8015087a009c21d87312b9a1bbcace82df025a0c3c83582fb07e217fc232846f1d9a46847c0430f802a048401380730e621c94242843f087601acae6959d05be04b414d8293052a197465e815307e20dd43058a8685370484039872500d6121421f8015087a009c21d829b12325734398959d0dde185c16f812d02a60fc417d830f06ea181c54343758882160451d83b121090c3e00a8027025a181c54383c314750bee24b8485091a21341c786ce85bf005421e80270a6e0b7a177ca6b14620ec44e2429b80e6082e04a808500be0bc4236412180d610ec09091e282df0ee411887d10b9904860398725060e10fc21e837505de04848829042824301cc3928307087e10f438686ef092e123424282ef071e05bc04a820b093a048414d81632616213214dc095093a005400e829a824301cc38683070e4a01ac04a8485087e005400e89dd00f2567430b83f113ae048417d809c85df05bc105896900e61c341ba801d206e49545e8420b80e61c94183843f087a1c343778497092a082c3bd83cd0782017c3ac87e3226d082e00e8bd1083e40d20b7c07302de0a4c14a94b682df00540398bcd061e01ac00e8027087605bc04e8127048e08742738919197a181c1058fef25b905be0398163179901ce21f82ef02de025c349807282db4424792416790a219ca04bc2f5012901ce0b782ef0d020fdc0b68095002a007424e8ef7013a025c03983f907764512039c16d002a007404e839b0f8a01cc04a88030a6202d41f48a6b14d22974518816713890fa61cd87c502da0fa41b1841914822a345648fa513b510661cd87c502da0fa4326806a87d3284450989fd140a26f40b3d02b1f49025e04a83f71dee05b400a801d013a40d424e81e9083201cc177839b02de1f140358095092a009c05a819102ce200c2f485310a4a07bc1f483e50c9a025a0b3c43d004e10ec3fe816702723d64a12441985de025424e8405851e10e21fbc2ef254a0bbc340816e82db05bc0b682ee868b0d3c1a2878c835f0d143004097812e06ba1f4c3e914090f965348a5d14be29b41f289e687d328445038a1513c20f9681588e487bb281452e82cf143d0f2e4f589b90b0227e20e2c095092a009c0e2818c82df01ac0b78ac2878704242c08ebe87370bbc0398095087e2f3c042870f07363fe468a83c305ee0ddc21b8435069e1dec30b43c380e60e6c68a83ed01090e6e1778073010a1c3c17c436b92362b1a19ac5cf0a2d0cbe37a8c70863321044038bce85df01ac21f843b217a2c9440990bb0472191c50842d785ae2aac2d289fa85af0b5c4f785a313d90b5e2d385ad15250ac60358015003a10ec04e91e285370bb404e426d883201aa111cab514c62acc4d789d106ce0ebc36b41dd887e10f40ee407380e62b0c039806b02df10fc21d864d0c8205bc50741c5819242aa0d7c43b0bfe025400a843d004e3c9423184711b7617ac7bf81af151a112429887151c4a140405a8124835f0054013843b09ce13bc84a8ec882df08e455c41598fd601e404a83ff05e252941dd8b9913ba4bac52b85c7252e27e209cc49506d501ce0358d1500e61fa403c82ef21860ccc55e8641159101ce68a806b00e61f9c02f88eb066609b409c4073884a01cc0ac83ad074605bc520833514a905be0358073084a05641d681af1a2a0f2c5e787df087e10ec0b787210842285c16786a5047210c20b7c06b04da1c9c19786e082b301cc0358d15084a0f2c5e787df02de18940e282d706ce05644e78a3904460b64158829b092a222c477831906361da430780fd15420dae38a8ae885630b6468a8727087e10f439c841a84470d9ca1b8c971266222c477822282b31094035807302de071416b83671a2a0f2c0ac8939120a0ac44e0857f08de178a158c06b1a2a10941e5807302de071416b836702b224cc4458495179e1f7c3128319063603f4158857f0af6272c1fb8ae88563080c0ac893311de18945e787df1a2a1c9c21f843d0ed61db439c873d0cda1bbc15884e708721c6a16bcd150796189404a8aa713b629042bf835b05ae) (ReplayFast.packedGroup 6 0x294c1d085c7014237bc791429f8172275a0eec72502de1c1c05c896713ad05be05c8087041602545e782e324c502e6117820b012a123421d8d1501721c1c3f6833321261b04364833f05d2245a05cc0870416025405c8bcf05c6395a05ccd15045e021c1058121012a125421f8015087a123401387c50fe60bcc88282b100ea02444b480b90e26077417c874d0eea064414f80fd024e146c2e4816f03de1e6c16b860707be3ca41d08a50853f125421e848d08764c9c19685450682433419a40b985e63454043843f01722cf43ba909e8173009c00a8121012a0244092843d1a2a10fc1799105010e082c2308495091a10ec180834d06ea02e420387b30a2e0b5c18d40b986020d2c09080950122082c0aa8027002a049421e8d15087e0bcc882822f0046007421d838f0bf202e414f86c286030484043820b02aa009c1178969087a345421f82f3220a12542468301071e0c3c2e78513247e07b2187c029002a08a409080950122009c092822f12d2118424a86ff031a0c3c18dcf290aba1624759430f892a009c0c6855d250202840ea89f08603048404a8091010e082c013822f12d201d421e8d15087e0bcc88287f30f8a055424a848d0b920c0418782d68603125424685c9004e3ca4180830f83de06443a690270a890c060138015024a12540c683010de21b54388885d12060b7a180c43d1766140416f83e485e708bc043820b02421b4c17c830105e61254043848d22320d3c1aa872b0416009c1e2819103e20b5c690430182421b4c17c80870dba0d0c117820b0f322cf455782f3892a123488c834f06aa1cac0aa80950052005421d822905b643040fa82d71a9e35248738d3c85b7025417a849c845f1a14043820b045e0b6c5e783fb24c50b6e3928d150f1908be043820b06320dac5e787850f0e34543c6897923b22ee44eb4207812a024c394905082df266c4ed89cd065e2742043c02702de021c090853907b61c4c296853b002a049c1038eed0fe20cc41138b7282df081c0438307012a163c5eb80b5045e0d0c190816e845f0484043853907b6081c3f88eed25aa2dca103c087024214e41ed852d0a76082c04a8015004e2f3c103832d024e14141718ff8840f2f3c04381210a72082c04a836f0785055683d8094810f048421d8479024202540498075010e163c29d820b002a009c29c852d0a4204ac68a81550fea0f5c21a80df039905560aa8a31148a08bc5204155804e0054095830105b624c449989391116206c0aa8207020e26dc4d989a5045f1f3c5e787f107d9081e54889a914ba281454183b90e3e0fac35b8135179e207c3f8822f077a2a220aac58f040e1adc0aa82f3026a2a0a103c9b3133e1be4103838f135d0bce382809506b60d7a16dc027002a04ac2c78095061e1c1416d86b7020e0bcc424888b06360d6e1ce8f9e85b726dc4d982db13490c3e54683b9286d0bce1798a69134a297c1b08bc285e72d7c1798bc3136e0b6c4d942f3953e2a6c16dc7cf286d021e090853b061e0bcc043874d0a5a272c4e089c513361c1416d835b06be041c447881b056201d45e1852113990ac621d8478810f0bcc1c08121012a0054013843b024a14b434f808705622f3c3bb8775019a0e6c1e4c0df08f10e6e74d8f1303423b12158c0870242009c00a81250a5a1a7c187820b0736025c75440878242009c00a81250a5a1a7c75781210a5a0bcc3a6830f04160ac41668121004e0054092852d0d3e0bcc3a6873907020c3c2ea820b012a10ec3f88539179e0ee404383c905be3aac756877d0e9e49c405043c9a1420f7a043c3c914d228c452389a50dee0e9404394e706bd0f2616f8b5f07921f3c5228c15136d0f265208a550e0a0c6ca73808685631a7c5638a3f14ce0ac45458705193e0e6e29c8ff885e7048400a8027073614ec092852d05e61a7c0408cee85e7009c00a812513962704179899a87370254187820b06660e6c5e783c3852e3fe21dcca91151a1f3c52e439b84161fc445f8333024210ec1cd835322921c3c23c87f1024202540498b72873710ec0908479087e10ec31c87f10666048404a809320a10e3e387843f0d12185a1c0c495004e06441e4923e86eb125461e43338e4a1c1c8a4430f812a1fd4171c3d527f90b86009847885bf0b6c4e083a1145d0b6e1d5839f13850ac65b18a668417025410587df052d0a7e06f81cd13610a5e342906c8417048404a907b041634541998b7284db17e4828420b8e0e1f7436d412180e6048410580730e0e0a5c0908015003a1cdc04e826c852f0484039806b0a6e0a5c10586890d0a0f8214dc29b08c611c46e2429b91c63e0a14bc121052e01cc29b80790e4a01ac21f843d1a2a1bbc40c870702a50a5e36a807307020484849416f887e10f43c69105053d048621d806b00e657340908725012a12542428015003a478c0b7878d052e197414d809d206a14dc93482911f3d0a6e3e48072852f10ec03580732b9a1c940b7878d087e10f439886ef0242025424b8495090a1a3c17a80b50fc61ae40728759078e0a5c14d81c30d2a072214dc01d091a05f41c88e8f01ad0a5e0b78497087601ac03995cd0e4a1e342428121087e10f439886ef092a1a3c3f18759078e478c04a801d056240d429b92691f3d05be0398725087601acae6843f087a1cc437791e3024202540148015003a)) (q (ReplayFast.packedGroup 6 0xbbc36a82df072a5a541cc410b9c622c146fb40b98bfe0254054803b27ae12747e482fb0c2a35348a440b7804e00540938087003a017c24a848524d217fc401811f010a063405b884d0f7102de24a8027031a021c08f801d051e0a4c7d792a51e4e22cc05c40a18a0e048429c853f010e007402f87350e6248ec0148495090a49a421f8015087a009c402913720724b54149812b039a01e60138015025612540c880cd13ad00a621f9025010e007402f81210a5a14cc34088088047021c00e805f0f8a1bcc1b6872f06ce269200ec43f0046028408c80a1012a042c03c87f900e611843f480b70046139c24a848d0a36172400e819521ee04e401480b51c6500a609c80290142042c03c87f900e6055400a8023003a52cc11480b7092a1fa4246851b0b923c2c09c802309ce042c03c80a10ff201cc2308095003a065487b80b7092a1fa4246851b0b92155410380b50d7238f209cc0a1021601e43fc807302aa008c28d87e9016e04e200ec10b00f202843fc80730046146c05b81550fd2007409cc2d702be02dc24a810b00f202843f4848d0ff201cc011843b012a146c2e482fd087e18d431883510d7207a4211401d816e125404384850b3204e400e843b021601e405087f900e6025423c80d9016e12543f4848d0046146c2e482fd1f163e3474a94a31ef5007605b810b00f202843fc807302aa00a400a801d004e05bc2bf89db056a06be32489bc827302dc085807901421fe43f4802300e6146c24a848d0b92118427393b31c29028609081af014202dc09080950272021c0858079035e1ffc1ff843b05e20f4c773842f067e413c8284139804602dc0908535010e10fc00a8027038a04e409282eb079a239c81241c5824202840d7c5330045042e011808702162b240acc5330241042e04380230e5a01cc0858155142606b421f81198d024092085c087158902de011852f0a5a01ca042c5452af21bfa011c085012a02dc01187e90231008e04a82f1021602141ff801500460074013843b21ba10bc19f837704d9042e0858015004e0f341e9812c82170214043815907a6042a09fc2350d61047e08f8a8f13ba15f4554410b810a02dc08587e913ae02dc0438495090a164c013813f08720a3c42683bb032104fe04280b702161f943f480a0823f0b6483f89ca82170ffc0438bcf023e3f842368c0d02161e4a08fc09502330bf436440b7827e02da05cc495004e06342428593151e277452b8aa913f2420452140b7810a11b40398155017211b41ff8095002a008c00e8027087602dc14a842f067e09b205cc08508da021c05c87e9218601e482040b9810a11b41ff8087092a121405c85931dbe125421f8015004e10ec8288635067e10bc1e983bb025a04644eb40b98fd6056421a4085810e025404280b90ff61ff4039907b077a414205cc121012a10ec05c809108f102e621d8479010e12541318d15092e08bc05c914907761d6205cc087092a12142c9820b017208bc0d78095010a1ffc17e81551a2a125c246843b20ea25e4217914906820cfc1ac875905c6047c06c829f038a245c361868104650a7e04a80850ffe0bf424a843d091a10ec75082e08467005404387c500460074013843b0cda17e40b782a103ba08cc2be89fd14261a7c9db411f802a008c00e802708761b3c14f89db0bf2047a171c495087a123421d81c702fa0b8205cc095010a1ffc17e8495002a10f42468027087604ac05c836f05c508be043820b045e0dbc1e68095010a1ffc17e8495087a123421d82e3885e0d341fe82e18b9e3a32117c6d5012a021c042849504161ffc17e843d091a009c21d871b0a8a08bc14f80d905c2081c5b581911d42173c28b834122d10b8604386810e350a7e04a82978d021272117c087092a082c21d80850ffe1c6c2a286d3012a0bf40aa8d15087a1234214822f093a039435c85f5052e03242e792bf0a2d0a5e014801d091a035c122927d0dfd08be043871b052a1012105c087010a1cc4043813f06f61c9424b8495035e10bc1dd8759254d02e600a80272219028621f843b113608e45b94087812a082c04380b901422f3c14b9262814302e40508087041604842308095045e0c64b3982b1053e1e143c680811a9614cc67d80b519de481c662429f810e082c05c822f063204841588707014211844b4923b26d2025405a8fdf1c2d08be0508685012a081e17a83d882bf05bc0af81dd9212192431f8aba82df2a849488aa68173028404a83d702de02e43f9941a82df02841eb80950242024c17b83771dee10d41a2842e817302841eb80951a2a02e421a89790f1a0f6205cc087041602e45e783fb06d502e604a8d15024210ec1e4842d084e1234105809505ca021c24a8029003a02e42e785c92a8a0ef412240b98876048417087ef092e025417283bf091a082c35980a10242125421f80270876038405c819308460d440ee40b98fde0f5c0e487750f02081c8a440a1810e082c04a80b901420c641788087041602e40508319024202541178ef7012610fc21d816f0696485c0eec63920a105be05c89d7010e082c05c80a106320f5421782eb068208bc0f483bf092a10f42468027087606445d785cf0a2e0b5c794855d03323aca050cd1502de1fbc39280b9045e025424a843f087a009c21d8333220a1d343ba819103ba430414f816d14ce) (q (ReplayFast.packedGroup 6 0x4ec0a2922f06560492085c7cb0f9e2d62083c6551be5041600a81b50aca03cc91f856d225e404c25180492336166497a85bd09fe0aac0fa40b9874e0e9457140b7802a4abc5bb8892814303941c680e8812f005411e82430055025600a8409047d022600a8be122a61efa00ec4a9003a24a2043d5fb16990216874855c80f32114404407380da4d8426082a31712117a035c3d5085d017e0968535024900a60e08cd8802b025400a802901260482014c2b10241009e2eb9270804712a43a5801da62e114a00ac029002a008c035801d0a722dca00ec087003a017c00a88a1005210fc21d8809100a1cc401386350c620d1c3d49148804f2ac48598ab88047118409040158046056403c801d00460c243928d150052021c02f87c50e62452439c8085011200545488a87140a2a3c52e89cb0df60d8c05b4015803a01cc0428089004e053400a8127010e017c01187f7023e345439281210e62452439c84950612123429385c9090a164c3e280a10dfa025c52f8a9f139a0d9405bc3af1815028656689dd11da041476b40978112021468a80230e4a021c00e805f024210ec39891490e7211e403a852700e61fdc18487c5012e29b44ca82ca812f0d945ec884710920cdc47789df075e3ed2044c087003a017c01187f7010a047c21d812108f201d429380730f8a29845428aa91526273c37e84d5075e041427988e1029d02160438497092a007401183091a2a1c9402f812108761cc48a487590fee123429385c908f212142c987c5010a02240508aab15522a4c5ea89ee8113021c00e805f087e10ec01183090fee01cc24a84850b26048423c848d0a4e172424b8d150e4a1cc48a48759010a025c04486310d7a18d4115937505ae01e43e28a91140a297454183dd143e1c7c1b181351a82187a050c087003a017c21f843b00460c243fb8073092a12142c9812108f2123429385c9092e3454392873122921d640428097011218c435e869126ea0b5c39c807500f21f1405087a114da2b3450a8a2d0af60b3c7bd40a192a2254c425890502a213bc2ef408993e62af455f8a8901122a8a04bc087024210ec0118527003a017c3fb8309092a12142c98479091a172424b8d150e4a1cc48a48759010a0b5c043801d00be008c3fb849506121234090843b0a4e172479a8f3f0c4e24a47a888d90d72435c9458f4e810b02540be81ef01b20f1c0e44079810e007402f80230fee00a424a8485087e10ec11c80790b2605540358231010a00a4043806b02a610ec23290890af63cca042c029151211045564079887e10ec11c8073010e007402f80230fee0c2401485330a3a01ac2328079010a2af45328aa317a62a5a042c06b08ca01cc043801d00be008c3fb8029211a18f45508a6317a62a5203ccab70c7a2afa039c087003a017c01187f7061200a43e281210a7e149c29989b5135a26dc4d789ab13521bf42bd83370e7625043038766804700a404a843b00e6055423c80910142007401483df00e6055403c801d010e017c40190c3010a01cc01480230a360a82011c01d0d6e01cc21d847900ea02540488097010e017c40180230052041a011c087003a017c3e280230dae24e41ce83a3075e206c5ec908b149a27344f68753072d025e0148087012d02160398095087611e4048801d010e017c40184e7010a151403a80290f8a02dc35b80b9127253ac083c1dd142102e6482881b010e007402f87c5087a10ec0ab8151026204cc277851713de167c2ef40b780e6025421d8479012200a4050407980e6025421d8479012205540148079014326cc4d78649133d01e6039808702aa00a403c8097942606b4564407980e614b40aa802900f22a1c5468649140901e600e86b7012a01cc0aa843b08f201d4048808700be1f9c29685210bd601e43e2809714d22b2c54d80a1016e2f0c07e810717ae290205bc73b07d6025421f843b108e432c9af86910c620bd405a8abb1f6e0ca451440a1802a009c09389db020a16047584097805200741ef807302aa14840148097140e192454a409780e610ec04a8479012214b405089330b1a23bc37e8087003a017c03a815500521f1463880fd09de025c0d78222812f0254043801d00be17ac3e282071f3e19b41ce876c80f300a403c8097003a1adc043805f0f8a04cc0ab884f127602845468ac915962f5454d40a1810e007402f87c529d6008c547409793e227dc32489e080f3021c00e805f0f8a26a44d989a5136e26ac4e4899c8053021c00e805f0f8a10fc21d80290cba186c03986f10e2a1c5c03c88090a76148423c8075113d01e62648029810e007402f8095087a10ec0148121014201e468a8097016e11e42f4809104c6200c3d787ab28b61b0a03cc0a10242021c00e805f005212542429269012a10fc00a843d004e10ec40488010a76148423c8075044e04ac05c861720720a441498f9f00f102e61138087003a017c3e286f1113d02de04a80b7016a1a0416d40b78242025421d84790122025c0508461005202dc29080b9052e048404a809100ea02840148087003a017c3e2843f01b20a3c14992a50c2e1bc436a885d021607bc1cc83cb05be49fa085c495004e492205cc087003a017c014812108c2028404b8095087611e404880b70baa009c00a81271a2a125424292690bfe10fc05c810b051e0a4c9528f270c2e) (ReplayFast.packedGroup 6 0x1a6c88e84d084670e242ab81d5246620dc4298871046605e2135c22b044604540738167822a399479c82a9095e3c8c6878d0b09460b1415091550baa074c2ae81b90aca493c8e6859909f21d6c13581671e6d09ae7568f2305263c143428331062630620e9c65b055258b443b900710e220f444b887f123e420c7f592330ab60b4ca4f869903a652f420a944c8457528c115423d8b423c32115c11504da08f209cd4a3022a12a409c8e6f08c609ac1158e6c84d739bc254917111b221c4a4e826a8447088c1558f1505bf0a5478e828f15ee3c02167c28f1e010aae111829505560b6ca5182ab822a399411ed5eb1cd9088e111823d1e2a008c117cf1d1e3211a478984a90275008e00a84a51e3204547308f1500ba118c1178661248623f478d92710e96008c26681cf11ae18848fb8fc51d523f1cad3932f054640249a1422f9e2a0454117423d847a0aac16794a305b73cdc16cc46f0b410b2e8fb844505963ad2167c1151cca398c73684a908c604ea11ec223022a039c11e8015094a490c16794a31e6a11bc79984af268a236446b8871116e3f14abe81b101e60a9449e93c30012073cb36827885af4c949a242cf822a39947348e6b08c64d1446c88b723ee39041498e5f00821114165c4e70563058c227429fa2624d2211ec223053e08f479c846f26920a8646c88d710e23f14941423d88d20454615823c853f05ac08a8e6519aa334473782930922397a11acfa111ad088e111855d022a08d478a8e611e323c4c25485510342118c0138f1b03a23c8414f84811e390a7e330829e83a31d8c2ee858727e506be6818cff0952068402e8389035e074401384630aa224a497f801d11b2188c429889922d6197c00184ed270108d608a82a1055608d479b855d022a399425795e31e4508d62ae855109520ac402e91bd054a250c95682351e550ad63b2860722c24fd2158c4a90aa2398caf08e6c8557045411c8f328543157408a82a11e463ccc73284af27ea236446b88531f8a518a150d4a304d90a7e35c812e852f12a423180412a6d009e0ea802684db118c982826b8526397a127c0b5175908e62548b0d1cd1088eabd855d022a08e41118f391e463ccc121c65b054e52a42a8962a8447088c2a8919d047b528c7374239aaf63c5478f8e611e32196c960855125ed08d641b885310e245ac119c00b04f108be78f921f1cc1088e7348f4b08d24b0a09cce6302723cb20d7d1c7234504e65ba8fa2822b053c08a80130272036ca88800f009e0a346cf81af1b36404c14492c5050a35d46ca855d1b220e2407681f9007a37e20d7c14f022a004c09c828d1b3e462c6cb81af051236520d7c6570952578c2ae81e51b3a54344888bda827b0e240fc910e822b06bc1178223022a07a4093c01528c2131c96980610086481406980a305262ddc0f88341027a2c7208ac115052a07a208ac1af044608bc26381151e2a3c64789896908c643fc1188f01024e157208ac1af0446010c1178081022a344495d90ff08c24c147824115835e088c117811503d208c600a9205094a3fd40bf9406822b12a411980150aba06bc117822304624de487f804300c23f6c23082350342154426392d3240a034c05194070532071c3308ff502c624d4137834106fe07c42e185c10b6e151427381150bf21ab435c88c30bba4c147884235a60a3c0a119c4a503d108c600a9379054648140e78f2712d243fc1c484a51e123fd4a0381f90a9a06548ac82788447053c6cb822303d108be0f4814f01b2365c111c4a921c20a4c6c841c58eae0e620d7c1af0cda07a20d7c2232af6053c0e284a3202606bc6cb8f151e723cdc7569461280e0a4c14a803f0aba065478282351e4603b418988730466210c4349349021a110404641af845e43fc251940703820654a30855d00c2404c0d7823102aa3aa478980ed07120c7406e8f1b10ea516442b9676846308c411ad49d2c5a3c0a119c38903f2236446b88671146532c10482cf07650716111957b029e07146cb8f151e723cdc79982931e0a585c2a8854f0aba229c79a41c5845e43fc23181af046608d478e81c511fa3c6cb0c874a846b196c9a4885f11b221c4972949d0aa23c2c453855c84673c64784949d0463237c8b841afa1c206ba117cd931b42367c14991711b222364438949c8447088c860422b854e19549a491af11b2435c43891570ce5088e0a780d91b2636846cb957b052609ac6c8420bac5a1572103d5c9011907162528f1f098a071414a80bb1e2606540ee8d2d0ab9077632d855107120ed45da41c5801e0124a2c968f134506be78782931ea905560aa8f1c80ff1ca4b3c407d8066236446b88db116e2094223844500fe081403e4173833205ca0d6c03318f505be7aa824b258239b20afd3bd1c2d056693e86c482af105416a414f99ea053a0aac2931e01054e901917b2479053e0a78dd31e09054668d8415223d053e0a7847102a2383c8b782871e6d053e0a88e0f00ea053c78a4151850a0a4c79b84711e2a07a42d08e64829f03a4891882b11b251ac12e8475201a524473292130546129c69f4145855e4ea209dc4cf11b2435c5ed40ad805e42e4056413980262e9c6d040b3854e09440594133a012201a098c1bd0146159408c4127849e307a090c46f1a35047e0f48e828233005407980491a6206342b681f509fe)))) (q (q (ReplayFast.packedGroup 6 0x181c22190d706650d0e2258000866f57749fa4335ac424bc2199c6570aee46ea197c28d01ce4e22196cdb9260a36b2180c4c306010cae2b4816e865336cc5d48dbe83bb06840ee431d898a34da18dc6bd1f650c6639380f32596402481c955909b65a4a187c77f27710c2602580a3036203cc69881610ada0e14031938503ee00aa181c56b2d110c062b4866902dd0bf61aa834f03da446a17dc0a5047225a217cc0a504710bde33091fe85eb037ca0342f3a37e5442093c0d9024d00a6251802885df1e144ea8b5a85d706f492542e98abe13140b742e5924a0192171c78b1f5501fe15d807e843f06c4079856d043d0b86008930085bf010c06c80611fb64de216dc4c3275e3fb40b742b5889e04dc1b994de829f11bc8fc400180020034707814f1cca0aae2579636829f00040a78d9712d20004052800d1c1e0ad479982ab04723cd4165c4ab2c6d0ad61558661001a0004707814f1b2e3444040803b27c611bc415892d24564ecc903947111b217fc78284e71d5a12ac09081631e6a3cec0ae86b9123a32a4afa8ccb25090aae00680011c1e55ecb1b42258332157200ac015044908de00a8236852f00548e5423f802a08fa0a4c015029109fe00a927284db00547fa426b802a49ea11ec015248508e600a8b7684670054acc422f802a488a116c0150e91088e00a934c843f00548cd4209802a08b2103c0151fcd06be00a923082df005424f410f802a043a0b3c015043d00ae00a802a82bf067c2ae413b839a2b7a09cc5c3011100060008d05000200340a78d5b20d604e409d82830cda12a4704804102bd04ee006800120d612a470686570c0e38e47ff8005007e244448a85d11be2401c44a901911ba09fc22184cb027615d4709413b870a0e2493c855c827319b44b48ddf0b42382a097cf531e990006b1c8001001a385c00690e705223822013d34911b200764158871195d0006b1c8027001a385c143800d000237c47058e0d095200740978e131252236446b88531f8a04e47e58dde827300542508ff50a9a15942b3855c825f00fc23184a9022b13bc9c0401d9c1612a408a8e1880030a1c0068e0b003a00540068e0d1c1600040978e190cc2128465d8463010202942638ff516ee52342b085631c2a24a42ae839928b623741c4888502721ae49004139801a382c7068e1b086a10542ed82d5188e310c62286490a72312a097c4a922e22364438962d26da59642ae4001801a384c0068e0b00020076a518dde8003053c0068d5b008e383465d8463095202040528061025e386433084c71252236446e88d710a622dc44288c10272386c35c801d0002000c229916b0c4204ec2ae86b10d5a110c07982bd0826402427396532596185419387310efe1c6a00ec015001a24a446e888511b2214c0a78d5b008e118c25493812a6e139c0b1813b003a001c8b5855d01e60894095413b8c4218fc8f586b0827324a446e88d311b222dc23187630bba10540a887db0c92190c2238001003904be2548115a2e2237449195f6804f12a400684632afe009a080d45f10dd009e8738e088047195c103400d804604040069013022a009c7328ead051a12bc01f93bd1e6d009e144828520260a34af58f2b1d6a3c342318e28801b040401184a3004e501c0e0800d1e2a0aac01184a30202009ca0381c1001a059c78a400dabd6008c2518101004e501c0e0819528c2157408a812f02720034a518f1c801b005402e901301460a4c5bb813b02de07e40d7803d01da00344078857107243244a18f1a835f3aa40aa8eb282df3c047858155854a08ca09dcf131d563ca41528fc0827312a411e8e6c825f008c2518101004e501c0e08115027239840aa8f1f00ba32da013c115029e35a41048d968047008c14680271e6e0a142dd8f04804f008c144822304d6008c0b781af004e2bdc1428463095e04ec781402788c60a3401382851e1a0104165901911b624a2013c28d1e56118c257855d0f36154401381d11e9e3d5c35e812f0ca64ab469941af851a57ac7a4416f804609ac0b78289051a3cdc799826b095e0ad4791416f851a57ac7aa816f0cb60abc41b8871238a0a14786402384d6008c0d7822f1e2a3cdc14782a52b723c12117c1af04da0b7a0d7c02304d612bc0d78f231e660ad479b41af804609b4117402384d612bc149802321c23c12011c29504d608e413680231e2606bc2ae426da94609aa11cc11504723c62135c1151cca09ac1448e6908c60a3473684a90276398a135c1151cca09b414a828f04d509b608a8e6508c639a42548e6304da04ec736426d822a39841368e64847b0a4c8708e5e844704540a78d691b2e366c104828d0512367c1118d948413528c6c941018202037c0a78d97051a08246cf422388d212bc09d420995ee0a146c84101820204547308f150446082478e81012bd63c52115d59d06061dd484f8594841319b40548211002a118c02e80a3196e3c7c5bb92ed1e3504061118573022a08ac1478295020239947828b0b1e6d04061358101167e118c11e410180ba349c6918f0d08c601040fc82a512860a5c41b88390c2218144338871116e203446291c5088a16749fb865f0c7e0824080925e84d7397c57b8e6c8457088c115826b055704547328f2305b6005408a8e65054a12bc25180a316ee3cd4119855d037215947458f3b0bb6) (ReplayFast.packedGroup 6 0x3984020860b08de094c487862107b90f6e1d783df18da0f2c0518239051a12bc1f290e127ea3c2c46b833907b50f9623784af219e3c021f0c47723110f7e1d7866107961294051917907be4b1c2ae846f095e0a340f782b507c243847848f0b054a32421f0cf011e36182c19c847717c90f7e23784af075e12fc03390e127ea3c2446c88b723ee3a9c1df929b07bb11dca3943db9f8a0a949e143cb87960f6c01d8eb91cbd0f6e1e58dde87b311841f98fdc87970aac1e543d781ca0f121e9d43126fd0ede2f583b6879712bc8708e08878b019c85843c38082053a1dfc04504dd0ef694d845e8777011494d826e868b12bc1a2414f88de54f40a743b58a3e46221d7c06b0733000479843758072095c10784e711490b7e35c866122f212fc15a868f0ee60b7c2b884df102d0d7e0908e7e868b11bc305860286632214a4341cb839603344ae42d3a97e0bda0f8c7630b0e03b62ee84ca807b00f40fc838906aa03b41af4153808a5a62035c06b051a054a0b9c55d1b323cfc0b98eae82a701ac143815282af130c2b592f9201254120a9c3431c220d0c9f1882d2032480c783406b80d60a4c0ab83c280d701ac1a184a103e2054c2b2826d1ccd09ae25083310e321e2c2cd415386863c5c1a18f0702ae09ac0a9829509420d0c0f8826b02ae054c33080a304460b4c225834500660944208882310ce2d421a2c4a104da158c1cc8f251b0e0e2413883cd23c611e45fb42d39ae2396474880e700ae00cc2ab829520263c941aa8e4a84d707c40ab834304d6049c733426b86860efa0f8c3431e2e055c135856509420d0c1e181b9052a3a2c79282d303e10bee7f793dc85a7010402e82d325b620dc0fc82a5101a317c075932a85a701740e78bef01d60d12135c4a102ae0d0c33082d30446028c13542d386863cfc0ab82d3052a0d0c135c26b1c3d0b4e1a18f25068609ac0aa8eee82ef15740cc8eae82af0b4c1a183af06ea01ac1698e9906860ed425080a904da08cc2a6856505f612c41488f2516824dfc4188829110a3f0c46083b91e8a1574232815707124f5c31f964702ed0ee6250826d0ac60bdc35c86130c2a323a17dc37500d60d0c17d8f3e875f4844733437586860eec78b436f890e1a3a16dc30105b50d9e06b83588463131c0e780c906ce16ca06bc0d9046101ae03580d6866b33742ae406b866a01ac1a1846505163c940d493d70c160a1c7834335877201ae1a1806b1e2d0b4e1a18f1680d701ac169921107850b4e232829306860f2a06bc3431e7901ae23283430cda01ac1b783431e7a0d0c73380d7089611e4336806b05a602a416680e91669035e1d782d30cc2131c9d7823300c2011c48e80a50cda01ac0548343089600ec90393b309ce0a447928eaf02c6035c15182bd2cc20cd4116855d064e0c84089912d06ea594c18c86ac81af247426380a50d6232a406b865106e90ebe336806b05a60d0c1d7892d059a00ec90393b309ce3abc0b183bd129a0a440bd43bd8bfe091c324829127f610d40bd905718c50b4e23282d287770d0c7de8d9885a71ae416983af889611e4336806b01520b341a180e9075e0a441e943af886a05ec59342d38cda01ac1a1836f0d0e399c35c80a9059a0d0c263806104da24b414886851e4a10d40bd9595015e20c444282d305aa0a8c32480d7030e11ac5ca8b9f20ae2e321b7d22b1e0d07c61a18f6b082a07c215ad54b05690b7e2b885fb09c600aa15ac6e90ae21b6430d40f581ea03cc2b8426f814e03cc015426b84a6017425a949483e3017425a893d054a20f444282d2818f4264358406b877a01ac1a18f4080d701ac1dc80c682a70d0c6b081531c3d05ee1b78f24818f0d0c1dd83c502f60f3413882951e4a129413680490cc2131c052844b08f2478c57e80b516f205b4079856f03e21ae448e826b2b4e031c06483750d6107c621a81f123a60ad20f8cbfb180e0ebc5bc417b894a09b402484c726f20b7c89492d301b2486415e949708c201841a180a502c64b9c123826f06820dfc0f885b70b8215140bd802b03ee0f2c1ead6411eb50f2e9828f06878b0eec1a18e23077f387c225906b26090eee14983c286df4fbc78b422d809a04ac272833480d70eec1e184a504da1984263834308960a5479283d705260f2c23c91e304e20f1411683bf123a2bf47cf8b7902da15bc1ca8bf707420e941d48bfb17e2301c1b7806a845b09c425280a5078a0efc1ea8689045a1e54383939e87af0a54252826d0686112c35c8293079611e48f1868507aa0efc1e243d584e2301c1388f25086a0f4c7cf8b79075e2fea1e2c3c51b6d0f4e1388afd079b0efc6cc43cb898e44a490c817f038d0f2601580fb89c603ea1e3c5d91e790f169828daa87870d0c70843bf84ba09647ad43bd8686399a1ddc3431e820ee61a1828d1c210ed61a18f0687672df45ce439b98061bba1cbc4a12a650e3e33086b90d590e363da891684c717a413185450e6a49f21c0c71f0e464d6217bc4a10d720bda1bdd1310cdd0dde00893f8865719941954375812e17e21b9c5eb120d0db62eb90e2821b03b40cc810c86d7004491f43678f3a4be21b1c66119f10d868fb8e4286bf205423f946486b716146b74235846a4d121acc04301b2129414a81c701750d560cc80ed03f20e24407885522c90d369cc9344868b250c0fc952a8667)) (q (ReplayFast.packedGroup 6 0x1e6a10945d221500e6aa29251231100c6305819e801b00340188d9900623c1c018800d00f20f3423981f9260a0f52018c00100720a5407a800d1b2203d401c80a300620a3411c8f0104ba3c2c255828d08ea3c0401a95370bfe0bdc78180c51e2103d601c8295007200c40068dd3051a09c423780a3047219848ef828d1b26094c2529237038a365412a86b901ea03146d140f59b16376c1c48415086a2fd2018c039052a00c4000406b8eae0e52018c06b00720204018828d094a08f40519237001a07140a7843501ea36d46d68da71b0236943b18415071231343428c4881eb0204018814f00720a340358f0908ea3c0412e8f0302a23c42018c031001a01ac6c8403180d63c2407a803900d60a3423a80a3094a48dc2a681d1006a075c2eb9345006223645e488b706c1075e7af8bc91cf100c678980311d75074607a8039001a01ac23a832f10c6397c7858195046a157207ac03900d6028c25292370a9a03d47818f0b1d4e175c018c1a7006103d6036803900d60a3423a80a3094a48dc040804901ea0b7c7a984d311ba22147808f031d0e3c42035c039052a0742022c06b0089074600082050a22205c00680791ba6098c01c84a5047a08c413880a3246e15340e2824103ae074411880e7086a11bc1298af915f60e7c0ed41d19b0635b42378f2103420742131c0791ba6081425f95ef0c4250f4230826304a60dd20a7c6b9029d098e0068d9284ab2c0c5fc80b5170a0e941d083a917e62ff41e88c1684934024a668394848311bc1964231a1d635ba117c06d1972148422f4205801a374c6cd83c31b3903d60d880f483e3039c21a8af9160e2bec57f87d707463cba0ebc36321564c720bcc86b108601da0acd5d52b1212fc31786a302b1059603684bf26c2255c3519596829f00e405184a5097e19843d7838f0c5a0b6c3bf8af30e12342207ad58900da12fc07a920d289e4f44294851b089d03d62b7856b01ea012491784592536240203cc28d007300e403c8f0681df483491b40798072384498d800d1b3200e600080ef1c1200e4077800d00f258dc25584af1b5e0be46b54079801a00e4077807904e2053c0718475005e02b4a388e730956097473c89650471053e0528239059501e6040807905161aec23a8c6d224602b4416882b1ca639d480c88d9033a150c16985ff1cfe053c6118e78818b10542ed9120800f05e400380c481df4b3c76080ee82bb44ac4c58eb6829f08e4010801f097e19849d784a10d1e1e2c3bc85fd0735048602880bf039e099203cc4bf0cc21aec9d784a1014a01b475182bb04da4dec31691510ac208bc7f9920b079e1c2417885eb00f100e600680391b22048401c8f08824300e47048121000104f68ae9488824300e409e8471005e053c090815d224602b44158cdb11b207c41af415d88e2481c1828d3b2d4239e2090c081001a0b2ca4482bd054657540368471240e12fc891900d276620ac75d84e711b214440ae812108be09040748f2102ca098c609413d88e2481c182802f007204f478584ab0bae153c9a288d711b63f14467882503ae397c99693ab07020da209ec039005e04f40568e5e83e312fc3d7838f0c5a11c49038e43005e0204891882d2032144449b85e9088e47445ee86ef0bfe0c3a09ed56f057645440f28335105623640908f108073003401c81f11b3500e609e834503e200e40068d68829f12ac1b64039827a081401c814e840b04f4000800d03e2081411882a3201e364a118d489040b367415d9151097e1aec97c803903ca171419a940f105a118480c95fe83e34c6c09e41d780da1aec15d937b046245420d9c5030b5d04f66e980ee824f15440d081f081df00346ad40d783423e8203ecfcd2a0d01ae0ea85d722790116238803300a2175c9a2913d11b2236c03e81d703b222dc412944b088e4eac274825504920814077400d80d60114009800d0366129406b8043024e486406c82951e4a04f48fa8f60827b4de41519205039e065406c804323ea3be409e8f8083670034783800d008a06cc41a8e108367004c78b400d808a004c0d9812701b20d9c1e2800c85970b2c78541b383660004704963709564b1c78541b3808a0c7c0d943758082182c487431f81b2010c8fa800083673b040d942fb96ba034215ac461268907de2a9934483670004963804107b6385204ac0131c1501161d7804518da0f2c7338f070aba025414682951e2e3c9412980410c1607e497982a507125004432409587960ebc0228c6d1c2202545a0819705160f5c7574095875e4b1c1e58e11075e0114636855d1cce0f4c79f404587960ebc79e8045012a06cc9638661014612948bc8f070c16399c79f81ef052a0ad419c816d016a2db20d9c3cb051a3c5c1d78f070c1612fc03382951e4a4c14230947307763abc0cfc2fb233d02561e5828d1e2e010c78383af00ce0f649824045875e0f2c78380411e7a399c70880450aba0cd40cf88291f424b1c79f404587960ebc783860b1c223cf48d08eaf00ce0efc0fb80451e2e094c7dd4045875e019c1e58f070c16384479e91a11d5e0efc0fb80f3008a198435d934b012a20c4792886b0352058c1ba40959e0e182c79e8d151a3212fc03380a723423abc02281b301e60efc18f929b08be1ab4358851501290f6e305846f095654da1e5c3af097e0f2c1ed828d1cbe) (q (ReplayFast.packedGroup 6 0xf1403380e5011e0294aea802b0bda045c8234039801a00840338071007201e40e44039897e008403380e3010e1ae40389057001a0c841938d1503ae07fc062803921f6044c0b2895d01e257d2089c4bf01ca0284052928501e303c40cf40e38e564f2a01cc00d1a2a031487d832100ce013401c805f03da25740a98215052d00e61908d15246a09840498038818b019c03cc3bf042a48d2038c02103ae01e411880790042075c03881c903c60f5a038c07903ae00840439235078a00340ff804d1a2a1ae43308071018a43ec201840b086a19b40728093011e5754a0781290bda1474342815b034e3c92062c40301e6038c27e812c80f319840eb800d009a01c401080671a2a052c0e480a701e60efc8d28079023a031491a91dd2be90316043800d004219840eb807102960724053846b0d0e45e2038c4bf2b123b72010c0870d72345400681d703fe12fc33080e900420c9c1909057018a005c036807104ea3b743439237241a07140e4811a818b021c35c802120ae003419381d701d234540ff80c5069e425c0bf81650392044c091920d25960e4471f416582d605920bfc1d7018a425c1a780870d72008482b800d064e03a468a81ff0cc2102c201811b039211ac09180a722f21a0c3ac8e3e82370594071c0f3241a0642062c00d0042087404386b90042415c006832103ae03a468a804d03fe12fc33080e312ae3b740bf81c90226046c05391a5018905fe074817f29f6059687d94088257192457040e38d72415c006832103ae03a468a804d097e198402f8edd01c6072408981230236029c8d2954506ae15140f085ec81c703a4006832100be038c0f690fb01e2257400a40e3814e03cc00a405f9a2a12fc9b080d30d465522010c1d7010e345400681ff097e1984010909700be006400b806d00e23b74343812b246d017e0eb8021212e003407480870d7234540ff84bf0cc2017c4ab8edd02ca038c0e4416581d210d40bf94fb21f62b5c5698ad502f60e7c0b2417f872a40a436a816b81e607420b2cf1329f643ec56a94d91b2a51ac706405f83ae00844309097001a021c02f81ed01c7029c079816680bf075c84b80e91a2a12fc006958926c2034c3518bff1972117c28d822c8043003402681d701d2021c35c843501fa080c330822928061a1c3428025004207f491b80e307c6017c0e4818102d6081c0ab85ed2d623c4c7978b2916422c645a38417062e539ca6b405f867a017c00640e3a46e075c35c8d15001a07fc25f866101c63b74095d25923e64e9c90681c881c703a421a8d15097e03449b08165030e1a8c35385ed02ae32e422f8f252a8a05fc2999140810f021c1e2808700ce075c33084bf01c6081415f80e481eb105462e40e3810e0f14006804d097e19849d7808700ce038c13082690126462428a83571d3a33ec28e88f481c748d404340c7818e30fc62940c7818e0eb41d38c44818f30a41d18c2e810f03d425f866103ae00340ff81db018e021c1938113039208149d792cb07220922043c00d009a075c063909704520094a0181db01ea07fc25f80e30256021c29f852b2311038e0e48661040a4ebc07186b308024b2cac9871106dd038e33087b120121edcac98be706dd021e0eb80c70cc212fc1028d4701c6425c0438b02818f075c07a80c7039200340ed84bf0cc24ebc19092510226029c00a41db868e076a0bfcf291e5e176c4894157962e2c6c1d183ad1629031e006804d01ea12fc33093af03ae03a40e480a701e646940ed80c712ae055c92c812a82af0724079804d014e46940ff84bf05824be40ab90090632564c38893b917c1031e00681d701ea0724079804d014e46940ed84bf0cc24ebc92c84bf0cc203d40e480a7001a075c079804d234a076c9d7822d02fe031a0edc33b04ea0c2a0bfd0ef28061372063c4bf001a03d40e481d701e6013405391a503b60b0497c8661018e4ebc116817f10c207d42df85c502ce11542a4417f839205f40eb82c1014e05fc91b84bf0cc24ebc34681f1294a0d8c45c41f181d20e0c01c852d1706021c0f841db897e19849d7800d01ea0724079804d014e4694116817f246e05f40eb81ff00da2fb426e912d001a08b40e480f3014e47cc27b86ef02ce19841c1868d18a2529207ac4bf0cc2075c0ed82051a8e0f5c0eb81db0cc212fc102800d01ea0c9c9d781ff01d208f40798234847b03a418381d1046b43ec56f41db801a03d40ed821d2469076e33084bf03ae03d4183800d064204fc07481da827f218409f827483b7003407a8321060e12fc33093af03b603c4079835721f618bc24741db86420c1c928804d043209bc01590fb12b903d607a8661097e08d207ac00d097e19849d780f5029701340ed826104d2052c1ab830d2d35052e033814a83b70134afe8229004a07f4092816124a503d625f8661275e00340ed804d2bfa03d211ac205067a0d2c00681d700be08c603382bf07ad081620584070d65017e0268275280608a40129675024a017c1da413f9f6204fa0adcb9517222e345c991c91715052e078851502b6559c0a541db801a01340eb80e915be43eca7980f3024a469481140f5845200940fe80f483af0a1c00641d1a41a06320d3cf291e5e176c1d9419f809a46941ab92510a2a49640a541519db637ec0d38e3a829f14442e940f5a4b20492062d1dd06ad) (ReplayFast.packedGroup 6 0x345400a81d7002e019c01084bf001a198402f86b907724854149829101ca02e202fc6d1001900560eb802118da04bc00a80a501460224010801700be1ae423b83b680bf005424d80a3014a04bc0eb802101ca03f200ac661001a12fc0ff802118da005c0eb812f0942019c0718ff322f2158c2b0945b05ee1a3c02f81c5052644ac2a6804708ee427c8fa947323121a8c281851522a2073c00a8247043a084c0b3808f0e3602440758523195a065403c80c70116386c057882925661572045c09302f638440458f168127176c78d8e15082a022a03ccf251e5216c479740158cc20084250868f097e005c23b94730d4600341498067008e31b49bb9035002a1c6a02fc4a10526011c072806701c64d6c1e281c32b41005e010805f09420b8c097802100be08e40068d15012612fc00b80e3003e31b40ff8661073601e486f8264812712fc010805f0472005c071801f001a07fc3c587790735017e68a800d00420a1c0ff84bf0cc2017c35c83b905ee4ebc049405f801a017c14386d080bf34540eb8021001a07fc02f86b907720bdc3c288a10127039c30a815c80bf075c0108c6d094200340ff84bf0cc204bc066805f1fe602940518089a3020394816896112e2536c2ae927f03aa53e202fc00d004204bc06681ff03ae198409c829301d203f4895856309421a3c84f812b011201b402f4089801a00840eb812f027231b406681ff052603a407e912b038a1534250866d03de02241938bd1043a070cad085d501421e74062855d012603c2062cf251e52047426984ab11ae233c2d9833921ca3782050c1c30216502479780a1012706740cc8df08113003401081d7025e04e463680cd03fe198414980e901fa44ac2b1909f02561bc40e2854d0936128434784bf0cda1c6c0ab813f1e4a3ca4b58811d280612ac06488d7119e0224049879d0d4252042d74093897e103435180c50259022625f8089012614e42938aea81fb31b42508eb704da46044c9897512c21574853927f033a0eb41d1895d12da25c40e19057295e048c74980fd022504e60068c6d019a12840ff861522563adc13680a3230203944b0899312ea49fc1d6822712d904be148800c825b055cb588aff16322d245948b4706ba22c2095c73306461c6a066c34f097e19841a99589275e4f3c35d82c0810f021c06683c681f70ce473340ef897e019c071847707e65482010c00d05220082049c4bf07e6115c04940cd9ea63022050ce07032e3a92049d25125b20d5a010c00d05260082043c12f1e8900860108681010e0284049408780421a0425f808700ce038c006802103ae198407280a50466052c07783f3251e0332077c477010d033625f806701c6011c04e9189042e0524afa40b9808e10bc8a2955a81430084043800d044248d2048c0a500da0f24136408780421a0405084bf0cc24ebc00680210c2a17fc0ff868b010e02440e440a1804200340ff8615097e19849d7868b0bfe021c04880fb0469024605380ee810f02046628cb308e6204202fc4bf01a2339402f402181420244010812b0019008601081cd027602840968021012205643438087246e1a1425f8067001a011c0eb80cd02ce02e421a810b02a102e62718737258e4d6c36a85710d9e062405c412b80ce011c10e91d4819b0034050804700ce054a050c0a10d0a04b2050c021039a02840eb813b025604fc80b802101220564006866d02a2042c8048139019a03c20a8cf2f02a22b5c571821d075a2b4a09cc13f212e405c25f800d0272063c9b984870112087408581571e5d04fe87788170a4e0fca09cc00d212e405c25f8687043a48dc0ab818502723cbc11b90ef02150286330812b097e075c01080a1212e04fc1b8837f067e04ec80b809102b6055c80486b318ca0b040a8806d01a2437c0be8ade82b73cbc5aa8b530faa2caa095c1d70042024409d812b025902e656c8ad515a602e4b584159814e072a095c4350d9e073456b8ad115b605643428ae3075a2b4c5e8812a82b33c4c12e8d9482a702448ea413b8d7204b6048802101271b3c09d40918126008407d806701224624295808f039a1b3c4dd40a1810233146598cef2296352a049c0a10d0a04b40eb80fb01ca019c0499189097e51cc00682690cc208cc0a59396823b11bc79240c989a63c92050c021039a032200ac00d0432039405080a5052e0052064c02101923ba4096411797462e843e38b9e8193003407d80c90d72345401081d7097e10d436780e502a60474134809328e61a8c3508159014217b486f81171e4a3cbc7028bc682a7039468a84bf00ce038c006811d04d2024c130912d25c251ca08ec067001a011c08e412d801a03ec02380670239032607d8067001a011c01081d7039a039409686610192052e25f82051a8d04b610e811d88ee0272064c00d008e019c3479101090e122c25f80e303fe032423b806719be503c0a181668193047480482490d661ab436a80c903a20ddc07b9656823b063c0c881df2bea0dda07dc1d701d100560528687002a03ec136411b97622e3c5cd4117972a2e2c5c983a31719042e598810b165e2cb2089c961131e25ec4ac89972c4903c656a8ae115c6472456b40c588be148422d4087897e1a841ee40798ad2202a038cb370f8e2cea01cc1e3057d008601c800d010e008435c807103ae0c9c0269235042a))))) (q (q (q (ReplayFast.packedGroup 6 0x399c0128ef70222066c07b828f2026012c79292c502e503de0b384b919ae3842012c11102ce3d1401281e91ccd027630795f125b9020e8c9856d2bf207d2012c1a7004a07a40b4808308ee019c464828f1e4a128c02385eb03a20b1404e81ef01f6065c1548be2813b128c25c8565239a16643ba923f01ee05d40e78423267e201c29b809d048e48220bad5ad026614dc0d9809c82d305a4041c1b903de03ec0414169851e3c9425184b902d207bc07d817502ee2dba0bac5eb09f616542a6819e82d3128c14785eb0aca04c48e685990eea48fc07b81690a6604ccad784232cca07d2099cb6b026505a62b2923f09f217ac0b48247097205d40e7920882eb56b41c292fd073105a600c8047013a387429b837720c205d2012c1a7008e1274012806708ee582404d4025834e07a414e88cd02d200fc012906b2c35069e0f481a7037e0a620e8c0670bd6142c25f80e30455071605a8aee837f128c30384390bd61e242f981ef01f62fa20cbc1551dfd05f6303815da5160a945bd8911001240ba088c1111e9207a4088815d02fa39b40c3d1331b3d05f60c3816702ba0444000847702fa22dc0df819708de47dc75a419788ee019c1e28163246a11bc127828f016a065a0dfc49d037d061e0b3811102ba12ac8708f0c82fb12acb1d416588ee06fa0aecf41022307140b3816503d204440ae8187095605f20c3c2d9030d05f6303817c830f195c6718ce10956181c9458e392366244401f854d0aae401c72683091cb505760e2816728aa2364255854f237504460ae81c502ce0444784415d830e3bdc0ae41c3a3c611e463a4187838a059c0f481c30686175c1e181868397496419240158a9600542a4419b9dee0f341388439033503d607a91a8838b3cf40f481671cce12e42a791ac833f46ec15288370185005626c801482cb067c0b28000838711dc21c860708de31d20d9c2470c0e2d9a0b2c1b302ca067a0dfc46f166906ce0cf816703d2599c0d98d631bce11c42d041b38bae12ac0478d5a834f12740ae4181830215620cfc16703d2593c3038e310a9e379425c91b28337181c5804197835e1e6a0c4c3311061061e9648e76830b0ce40f78af083033e742d5908282fb3f4448885d1200e2374267817d16f60a94983417fa81e54b48a8417d88ea35ca0bccf6306263b420b4c1691be905ae355845e82d3392c012c4b919ad0086012802082cf3c6c7a78f3f03d211bc2d08e6a82cb11bc24e847716690576303890c82b706c4079925a82a717ac0df412da10603d641f8baa81e31f14078407982a604b403c87c5001a3d4478d80f5052a3ca421a841502b615940dc82931e160414759826b1865056e7949067054e3124a588c1c81eb04b403c8f1b0f8a021c2f6815b1e5210d407a415b852a054e03c81531e7d055e153801d227d054e03c800d1c2a3d440a8c4ad2c6d04b61468079025a3cfa0a5c03502a104b60a5812d00f2003470a8f51007612b41458f29027e06540d18eb301e65a942ff953708e249346ce414b80f200340a5415188e254da0a5ce151ea215741458f29033a04fe9bf813990562364337412d851a1f142f6808700f2003470a8f511e7e3d1c01d84ad09a2554c46c812d000211dc2378c6e825b22dc79f800d1ea212b46ce944b025715e490d412391e6255a050c0b1251a20a203cc0a10f8a00347a1879f096e01e478b812302f604e2091c00d1e860a9c09182911e0d01e6050800d1e861e7c25b800d1e860a1c783812b03f2399c00980791b3102862ed800102a605440a9879f000204fc0a585db0f8a003409685ed052a055c20a8e63055232946ca847722aa237446b8923119e02820abc2cd086a319c8f694d527d656bc6248c1d05525362096c7c5025a309420a82a9052a398a0a9c13f02960b3425585db0f8a00340a98295086a3cb420a8c5d09a22cac46e80d9110a368401a84712a6e315c29c941318c5054e00682cd0f8a0a5421a8f2d082a39bc16682c5054a307209fc14b001a12ac2ed800102a604fc0a88e1882a70b3425585db0f8a039426888d910564f8c70c8ddf0f3e0aa45ab94d5162505460a891548297052c0a98e0b02ae003478f8e61052604bc7804153851a052c0ad800d02a638620adc28d0296003470c8ddf050e04bc7044157801a055a0acc2931e1d055e0a98f1e82a31304036879f0956176c0a841538f3e12ac2ed800100da1304268815191ae05248ca88cf054618848a885b508bd052e25585db027d03c66498cc1212203c45124139859a0a9c09c94d518ce405416682a70436309a0a4c4c100da176c25b879f11ba235c8ca8923119e1884032845f08fe06ca09fc03b270d04ee189855706aa0e240cc916510b205e442a4139984e330460e41238cb6048ca4e412f8cb60abc17291a6825b324c6608c5c8257196c15791a70247249434c411d807647c2089c6370335042e1538b1281fb01ac81480a702dd03c63e087bb067a1b5484940eb89860e32066c5eb05dd024637680908043004401040c9897a2e1a063c4a11d1501c61a38070818b130411740b989420b8a05bc891016d028625b845c812712b4a5040918dbe300a047c4731935022e237900481130d2c2fb407988e621ea038c35102d1017e053827e801b00341d7402189c2005200bc071167100560a48516801b00349638016801b) (ReplayFast.packedGroup 6 0x2162389207006a003418281210baa061478f8001043601b4b478084824311c49038139024206160c294051a06398446b88db00a2444c9964121806a3c7c0908000827311c4903803500023c7c68184ad024239841c9937f0afa4e02090c5111a7204e208fc4af0956047a056cf77251a3dca039c4ad09563df201cc039015a01cc090413b894615940dc92c506d61662039c001051a036c9b082a305121304327947f20260a1401a84710412157494081c50276111c45e892300e63fea09dcf0d1e563ad409d8f4e8413036c9b082b300da128c0528208824302b401c8d1502420874006803508e208c411b8b651ea108de11b8231801a08c211ac5551c31087600081f1801a06d6ac48220824304849d28e17036a3d3a0a4c149269104860568039024200d410e800100da0a0cab093a50aba385c75a8f2b285259840f891fc843b00d47d6855d00020a0c9d28e171e560c449f1966103e320c441482a310ee3f0c8a881cf02e104869d28e1726363c32056c0ad051a07c4090821c822b0454727421d9cda18ac73541f1815a0a340568285216e07c210acfc50429048668a8039015a157c25180a30bca0484261911904560004037c5e50abe428c354806f043d048607c8000815b02b4090847126d200340478d00824304846ef41a18aae4e2a090c0ad02a600d49de8e17001a051470c40ad807211c40569369001a048473784710942157c33788d90bca510a090c4af292646340e78265000102b69d28039006a11c40568deb001a12845dd83431bc64e04273943b043e09941639294815b4e9401c8343028a02b42579493024102b6717800d043900e601c80ad037e4e940d08038840b12ac7a841a1850a0a347aa85551e19056e0368957038a0bec22f8619052d049e03684c112ae0bec0a383bd052d04567218ba91c8d02b60568691022a4e940eb4115834202b40068039216e049c08a414d9d6a0d347a74115895e00d423881151d69049e0068127009201442388f4f040a4d142ae88d902b6236a093c14d001a07c42578471000215742889493231a073c98e8f570bba049c119c28f1e5507c60d68f0c834302b4734800d216e3d220a6c4af006a11c499881cf104246340a6883725f6113a056c0ad0072068473781f1095a00d423881151c8107c60f88863045f12b42ae83150cdd085e2aa8e5e83e308d41428e7a83570124a8941a1807242dc0a281f0815b085c73440399a2a02b40d081ab045e11c40069369274a00040369589240e0aec01a8eb51e9e54fc0bf928126fe0cd48bb80392d5508be00080ad034206ac238800d26d20aec9d2803522a2073c0f2969f066a4f5c4148fc30aba4a048d18283255906ae9d281aa834302b400693a51c2d04ae32d855103420e2414091e6815b02b49d28471046608e411e812b000208bc120828b2b0909069bf882b11b24d147a8422f845e00d419a882d20320904148824fa3b63c3a120c471006a0cd44148fc3106221dcac282410aba3cb4124c38908f509069ef8334827304e419a412b806a12b4238866f11b220ac45b937f0256111211ecf55047211c49038035095a3ad4337855511b23c349c0882b09ce4dfc19a95592d5508e67a58237895a340211ac0352a5d08ce9d28e170463386414385551c1108be0369560815b4e941178231015a075a118ce19045f12b401a8471045e19bc46c938110564dfc09581451cd108be0a28dde83db345407cc0f903d908b643b8fc302e108ae25180a304460c042f28667213e47320d5c00d1e9103e60dc856501f2128c25e85110bca34d49be9119256e06aa0f6c4a3014612f4288855f05fa099410f816f219a102c4e981ed06a221b210cc2191c2d08a67e190072d09088625084c1014a157c195816f0cc61794288909f2876192a10fc5e5290508761a18e2c843712b4aa94219a642382210bc1451e95085619c8878842706842ae4207ac62117a102c2d727e107fe0568e60830b12bc0c241fd867235a20fbc4ad2bc503f61ca875501f907c61468f5482ff175c25588291056233c46c82b502fd076e25585d70a9e07da0ebce6d03a3003473741cb8ad6087a0e2c4c100da145428882fa837f036ca3d8000807300e40e541b5895634020d9c607087207145b641a787f20ff4aa7410f898a018405284a501b24aac9688e4924320d641618e8f126a08ec08741a38ad6350a0cdc76525d1065e2548e80830f59c4a388185895a3a12003c55703aa001a047c4ab011d05de15093f482eb1b2400686c6815f252c0574167806e068c8054153895e12ac6f440ed8ebe458407640f7896a578a047c4af1d2d0096012808f1e39020e0da8082811f059c0128f2101ee023c78b81751e3212ac44384ab02a62fac754415388ee17ac0de815302c648d4b1f841f195905d60008f168223010c91c408f82ce009407b81111e2e023c78983c3059d023e3b285d70956153c4138f1f02ea023c6c9417588ee142c2378607190a320463a417380ce0f82088c001022105a68c788b482cb181ca9f4111804a3c5a07bc02502ce3c5c70584ab2c7900960f481691cda03dc0128169030d03de0b481e91cda059c088802502d23d5c6a881e902ca000423b84a301ee0744162846f054a30820b2c49d02ca000207bc0b501ed05a6012816701f712ac19b40f7a8c20612012cf4103d2)) (q (ReplayFast.packedGroup 6 0x12f4036851108be188423084ad053d027e1508d6a8127023c14a8006811f008c0068da10046009e0138d5a80fb196c0d04053882a059a013c46f004e01ca011c001004601f4042803908e20034029808f0526133c46b88db1f8a209404990bf03a1024e49f8e7c80a7008c03e80530102003407c407d80460a4c040805303e20214006820508e2003426788d9116e093a011c085004601560068e1880a7014c042866d00aa12bc0eb4055807211c426788d71f8a24fc0e84053810a00347a5800d007202140118e1900a612ac2608f512bde1884497815880a7097401a8471099e1bac46c88dd11b622dc442882505aa3a2483883e700aa014c1b28d2f1a5601f2042c03908e212b49a4814b11ba2214491890a8047000401c8085004611c401a967103a102160548039059a04f2011c471004d002e0f28956800f002c02280390686001c03984a3050a02146dd8da9020a0a346bc8dc70c1e008a042c073008a00e4042800b00e6011400382850072024c1ad8dbf1b4e0a3415795b91e55024e04f8285020a0a3406440238126008c435875b117a58bcade40c99b4235a46c88d751b3e469ca8c8092813f036c260864e8127183c046407380e600e40068d5b2cce367a039c0391ab605446d04007808a00e40398007010b00346cf82850109001e01c8045001601cc003809f0001001e6ca855d012635a46d080071b39027e68a8039008a002c03980f901270d0c06d8585050a404c049947f2a2236146d48d79009e00f2049c0db20260a142c28343012603246c28dc91b8a36a404f8d788193036c80982850b0a1304036895705f6051ca078461051a04da049c209000101ce01c8073029200e40398d5b1ad225146d040738686011401c8073001a03840498d851abe37146dd95812cfe371a049c00d019211bc04940c99ab60aec8a881cf001a11bc06440e1801a0d0c0708d5f1b8e478c8b740e1857600340369151039e555c04980c91ab2359c1c486570c0e38e465f8670819304849bf916f106220a41168d8c81275ab46ae40738072024c6ad8da11b2a15746ce8121095a01ca049c0391b2a002c01c8d15000206d46ad812126fe20ac46c809322de11840f940938cde3772005c0390016366a042c5bb1b21002e04280450072024c0df800b124200346b48d951b3e3674257854f0eca195c8c785831222235c33a84412689002e01c80450016021404981bf001a35a46cf84af01922fac6ba40c9801a367c0df8d69095e00042b58d31201203246d1846f0c0e03b2049c0850016011401c80e11ad236846ca8001095e0abc1468d9f0eca19cc08f891121ae36747e2856b097a030c0e7809281c3036c6d0800100da196cb478d9d251a4e5446b88f903b5021601c8d9b008a00e404281491b2a0aec6ad814103520512042c0391b2a00e46ad81a90271002e01c8d9b001600e409f8045010a03840068d691b2a15746cf84af2c19038601c804500160214067cd691b4236542ae84af0aa20abc32d91ab025502162c2828d037e367c6d081f70ab9002e01c813f008a072400580cf1b36038415d800d027e11bc042400b8072002c6cd80e1029300346ad8d692cd6367a005c039001605060068d5b1b3e0004584916e8017131409f834301c236f46c48d631b86375c01d937f00da0e24a9a96611052002c1518b4481c3356c6d08d9502821572067c0e103de2b3c0fe8d9c810b05246b18d65019e473c255808482930d0c8b7937f1baa37640bf8dc6828b356c0008d9d02fe4dfa09fcd9b0426365209cc13f1b41001e1c48006826f04dc6c68d81189e363a09bc1370652313c25686551b5e35dc1c48557033234ca09bcdd91b6235f404f8ddc800f155c255865b055e235441f885b000d04860ce855c823f19cc056d28d12210216b0f8d6680e7155c1c4865b1a6501166c98039807200d403980ad007201cc0f48045006a34542af811f0146128c78e85e5010a130c88c822b00de065c9de411f807201cc0f48f1d1cc259ac70540ad823e02b2042c1e91a2a03e41a18f75055a3dda039c039001a021403984710242133c46c88b7015219b4aff8210824300e40908e0b001a00d423881868243000401c800d010a01cc022803508e203a409b812109ce4e02090c5eb0f0a4d8403684c1094200340c58120826f4d84151800d08e23c8478f81491e35048695f82fa810b003401c8f1f007202140a28e60810b0004022800d1a2a06d2022c039008a021208cc0a30362525c2438118815b4ef478e4085806a07a473096691e39011601c8f19001a021401c847102ca23f4039940511b222dc8fb80ad052604840228138824300e4042816511fa02b44318120815b11c40068073280a236445b91f711ae02b4763928d1e3d02b62388035001a01cca0288d9116e111427388db104a235c252834300920a54090844f036203cc09b81ab292e0a4c5cb804f25ea40dc13786d925360fbc22f80ac82430034039940511b2235c0b581211de505ae0068073261e196c78f4165810a00e40b282931cc24cdc7804165800212940b281e51a6a1314036851102d645420b2c00d045e3c7a022cec719da33ac0228eba82733a0c1a68e4482434a3477a40858072021478c803508e204840068f1d02ca3c6a090c8fd00e6501478f96191e35021601c80e91c163c6404281e903fd) (q (ReplayFast.packedGroup 6 0x16e02d817702bb12e40ae427984d205540cb8275806e5932137c8b5238109b606f81c4830f040406f818684d30a140e2426584a60962111c0a30946088a131d13b206506063b087650301098625c95e28333155c25c8199090109660fc92f32a324b32053c0a70aca05ba0d3c04901e6069c0d8915a84ab2204168424f88722f92120c609257108f60d78d150976065c58580cf047a1574af1828f03ed08f611e969d03ed08f693b92a3122215348038308847320dc4389114846f0a3c06b41cb852a072a01cc8d1007106360739013020101ae0d880f3031a01acad34235819e2dfc1cc42338c1e505496e419d8c1200cc12c95ca82b713040ad4039897600e2093c0a5024d043e146810e82e306740b842318b3e01e2048c4b32bed0206372809080e30a540404021867e01c200fc01f0041088625d8220845f3f1c1cc422d839e44bc19c422b867205aa110c2af1fd2469a10ec2a91f464a7c7f140838aca020a070d1a701c1015602a85ca82f346a441e892301ea16a47ce4001800205e210dc001079905ee000817a82db00040b6421780022e92109c0011681084600082b884130004aca4205800244220ffc0011f2d07f60008d5283ef000479241f38002330a0f8c0011c6d076e0008cc683b3000471a41d780023d0a0e9c0011a2507460008d16839300046b041c5800238420dfc0011c0506d60008d56836700046aa41af800234620d5c0011ba106a60008f66834300047c2419780023d020c5c0011ef1061e0008e30830b00047c7418180023e4a0bfc0011f1905de0008e3282d7000479f41678002373a0b2c0011da905660008d7a82ab0004757415380023b0a0a8c0011f2905360008f90829700047cc414980023d120a2c0011e7905060008efc827f0004777413d80023bea09cc0011b0d04de0008ef0825b00047c3412b80023702090c0011ec1047e0008e2a822b00047c0410b80023dc2082c0011f1104060008dcc81f700046cc40f9800236da077c0011ec903860008f5a81af00046d540cf80023c1a064c0011ec502560008ebc811b00047b4405b8002388a02cc0011ccd015616385c8800f3c5c000c05b00aa001c02c800d000258dc25592c71ea1015602a805b000e016400680010222386202ac05b00aa074402c405b82a2016c0468007095a000423b8cb90c420dea046c05b011a0c7c003408d800e025402dc05b00b20a4c02a821680b7377c02ac2ab00b2016c149808d00aa0162046c0bd0192033c04680e4819f001c064800108ee02f402c800d055e0b142378b0e8193016c1438058811b0164149805b8556016c87584af00b2003478081771e1d016e02c828d1c120164146800d046901660038059011a25a41558e6c80b3001c4b4808d1cda033c0468e17011a08cc0468007095e4fd446b846f00024b1c7a7806700b23d240a680d7246a058c2ae81b1035d0166064808d000e25a425793f511ae3f1446e888511b221c42378001258e3d3c6918d2701c23ad4152893d2742030ca4f800900b2016c27584f103b20e2a070cf4f02620382067c007011a25a473690eb1e19032600389691a4a03bc00380c9019e03e2064c0ef01920a2407c40c981de001c07c80df011a3cac00380011e1a11dc1e284392502040475a846f019103e60468e1681df3c74046d6670119037635e901f0c66201a04fc55d0aae04b2049c4a30aca027a046c09301de03ec003896901ba39ac237808c81bb0374082828901f10416082846f000e037c0858115023e001c1e28000823f12ac2378eb10bae583c7534115873a001c06f89690946518480982f503de04540ca83390365042e01f80ed27b504162dd8f0a81f316ec78140ef800e25a40498153066d03b6ae888bc81c305542ae40dd800e033e06f8ded000103261898c3a813f06e42cc4093800e4b1c000408d8b423c6a042c5151c0203ba039d1a72a320232022c7c5004b1b0c01240399f8a0602013c55d0426468a011c0e92c61001e0118039008a001c1a180271b8e478c2d04027810a024c022800700e612bc01c80270046377487593f51b62236446b828f10e23f1479582a5127a002413d82790ca60e248ef8d8c8127024c042c46f0109024e02284af0072008cb1b8d66810b0214003408f8f1e232a039c0391b3611bc0398045095e133c46c88b7066502162d0804480e700e40474045800e008c01c82cd03d235a2003c045000e0a240394039806a00e45e48084811706e42b28bbd258902169d28039059a008c0f481d7004f022c01382cd004607a4042408b804e022c0494027800e009c1448044810b02146b44093810a023e0118d9e804f009c25680230072329416681e91a0232d46f5408b8552022a011c0230001020614981048047020400680231b41020604782950126023c0118007059a02040738293019215940dc813b258a175400891550322236404f838510e20372064c0070102008c2568d950aba32ac65381d31ad1020626095890126023c25280a3010203242b2816f0cfa198c332909f2b79032600384ad00460324153855d00fa3652064d5890126008c040800d04423672049c0231b36024c011892122aa235c9468d9c8127023c14a8093011e008c0648293019e15546d640cf811e0b3407384a5001a033c69a82c50cf6042a067c023001a033a064c093287a) (ReplayFast.packedGroup 6 0x25405e8119047a039a024c197017a0094018804f0232039c04a82950526033c0d880f30092495c0e7806b067a058c913402580be013c012816a80bf0254003866d006208f42ae80fb0aa203d2012c007012a12ec2a78083106e017c01291bb0281009600f805f0b3e02540038083107623ec25d81d5013a009202fc095000e017c041c3392105017e0038095052a07dc41b8871041500c6003805f00620a4c0674031810607dc018815480bf020c0fb800700be244406b81971f8a025415486552a0205ac963822e81af025402f89111f8a46a407d405f803e017a061d2a91c4d020e0418295032d020e0038b0b01050306152856b266234c40e783850472030a05ac0b5106e0abc25d80c1230a03ea060c0b5106e4b1c9608398816b0abc027865501da21c445b80b52382055205ac56b1a620e1413e404f832e03dc04a804f258e030405a8398818342d4085404f8182025425d80ed01f20a4c06b949d2c2e21c42a6804e8183025415780bd003e0b1403a810901d9013e32d82af097620dc48f80c12582030c027812b039e12f4288845f0d3a038a084c0e70526086c1388af481ef0a34076c097038903960e492c7023d037606e80fa81c712f40a740dd8d2e025205cc8f1013902d67d1883d1246024204ec54f2331026e05c92288133159499e4097803e25140eb4095803e075a047c1ff0496068203dd559019d01be0eb824b0731019e2a880b110662ed2031d1fb019d017e0eb9277032d000e0eb80030ab9016e25b9616800b097402d80050dcd016e153825d05a21b9c441800921b5000e15394a900065982019c25100662094434820d218900ae04a819d02b1007e00f802b00b600340d580bd08e64da202dc01f005649b407d402b8056007c02d805f078a02f405480e480bf016c015923505da0f1202dc399003e0034b2a8196808711941cc4041827a03243078066803f003400f8043038a065c0209275000d01060cb8041000e2c2c067404181f60104015828f032e07dc96387a700dd0106015805b0872017c77b81ab0c0e010202fc56b01e606c40c880490f4e058c917812500be069c5d994b700f6065c303806280f717a43d7880280c707dc0bd818118c1017e2b580f303620f040c8405b8ad600ac07981b103220e1405e83490406017c07c818d046e07dc0d5876500b5017e261805f09124cc40f081e70ad603cc0d8819100921e9c051816305625a740b0922f034e2ecc03181750bd21ebc888830280c74ebcafa835700c608fc04b8ff70489010e00f81c50086065c03d802b0f4e15740a29003117a22d443b8fc3010a07dc0b682492bc502160d68083851e033a03dc02b009234540d880f32662073c0f381e1010607f403d81ad034206a4288881724b245f2041c02b266207840f381cf01e606c402487a71a2a06bc0a2847301060e642888817060649641ab8149024a1d7c19095bb019d020e07981b1009201ee02884671a0e4b6a021c1c5003e010c0cb80fb00561e9c963828903ee01be2ae814501ee0e62033c3892561010e00f81c5005603ec2b581b10ada03cc0c88043258e019a021c4c3258e010a033c56b036215b407981910092058c1448285244e0e5416e833f01d5010e17a828909120e5480486e324cd007e006801f038a010c0b58067032d010e01580bd026205ac0cb80430289019e80182151169007e006801f038a019c07d819700de08ac003816b0aba12e42ab819e80df065c01582b109ce058c0b581450972153c037819b03ed01be192809d019d019e07d80bd0056037c08c828903ee05ac0cb855d04c2051200fc0bd005613ec033806f0106404c0de807b1dee058c926808508ee05d400f85eb0b2e1fb42a2408589f606f40b1812920260bac77685970bd641b2041c0bd039205dc0ec81bf01064bbc08f4083a46a42a41e2406f817a00ac27d806703de08ac0379013037a01ec77b81630252065c3038be9044e10e203dc0df01f501be05e802b09f6019c0f7822b039205dc0df806f093a2bc2037c1d9005601bc977811f246a11dc1338e21049d01be015908f023e48d41338e2108722fa2033c13101060722015c00d0056065a02dc65704c64072021c4b90a9e05a4801402b808649b40154043805649d40214047894602f405d92c5038208ac0f794a502f62b9a021c02b000e07142398285019e2ea414481f6805700ac0cb8155007e01ec1cc40418872086c1388b008057065c023802b02aa181c01d80cf21ea07e4037402b808e03ec0cb8439010a05cc28a850f08ee142c963844b042e181c02d802b02a60254129804104b100ae1f9806700863f7425f80e3007e00ac303827b03160994064402b8872181c4c284a3040200ac0c180b5011e0a6202dc60700b502160cb86070136112c10b81c502e6145425f847728e60fcc28592c700ce038c02180df010a4d6c04c852b051203740fb80870f2e0604646409b84da11dc1f9850b0402181c4c2817300ce026c0a1802b0086071204dd461038901be7e8891510d24064107810925b9011e0378279008e06ac13a8158808f011c05480bd01ca019c23b809b048e001c0c493e280df09e40ae81c902b201bc08080ed035501be02581ab051e07dc25180a3017a039c962813900de06640b3427b832e0554076c60701da467a0aec197258e181c003815d02d5)))) (q (q (ReplayFast.packedGroup 6 0x6dc099400b802234540098479158201b4005947b0042018c672806480cf1b4c36e967308562752032c357203e1cd48f74063802201a40ef80d080b71d8c25b80b92285008e05280108013196c153862700110076153801c800b0044262839900da4b1c288943d01f6117c2308005050e45d40674005800e0014011401d803a095201bc03714f1007e0f5958a8013007c00488c680af00140e2403d978a092c0d94039898a004201ac005004f0a34003400580c60044018800d03ae1574b16838910ea215c01a8145004e090c0e78005094e44a407d40358022000c14980351dc203ea01ac0cf001a02cc0eb4003852600c4006806302aa075c2ae80cf044a00fc5a58313007a21cc4218869021a01dc273800301f500c601c8145006205ac2a7828d001a0a4c02b4031851a003401c8011094a028c262810f006215ac0e580fb0a2205bc0eb86530069015e0eb8007019e016c0b54039851a00e402b86850f0a019202bc01100c60e7401c807103720a4c2b2826b1da656fc02b8092807300448df8565037213140f2831d031e100401c40578a621594006839d018e14b4297851902f610d4a078057016e4fa4ad6405780ae019c6168c37187230d43e38dca80cf0ec462c8c6916c2372c14d81030f3e059202bc11b022e372a01ac145006a05541cc84ef0966015c23391e12386140c018855c80cb01e40a44063852a07da02fc06d040d0016239800480bb1cd46744041830a0604020405988ca43da028c0a505d1012635e82bb098e4dec06a90af00d2078c12f404580220144001c0110026000c003403bacc249bc0b8400383ae00ec0a482a70cb600ec02c80030022004c4b484a1003a055c48f817b00ca1e4494a816a807700444b48003013200444b4800300b250ec1b981950076018c0eb403b852207dc0eb855d02d60a9c25b807c8007012400181f90076011489381f0808b000c0a2803b03f247a40af8209008e57040fb403b8022004c00340038022004c00381450092000c0fb81d7008a016402e803b00be20a4946816a80bf02c403d804680bb016400e891f258e0174048812080bb0044148896880b301240e24045809207140eb814502be01140b5803b014101160af92c70aba0e6401d80668007075c0a28045000605ac25b82430ab9000e0a292c70006047c0ee81be808b0e740a280110026018402c816b098a079418e856b03461004aed900901fa3a3c11d85f10ba601141df8521039a0b846664059823a0712024c049019e004400980070022016498181f902224af40964059802201460068968809343fc0084047834a0552022c4870906434c57640118022016201cc4a5052a03f2018c56b03ca131400680a51a72174c2f492af19fa064c0748019094a538419587bc805300640078124804b034c15d831b28f63514493401f89ae0242008c0dd006200a4008809d003e00940bf814d258e087408a4031808a00e404e80310052004400f809703e2076c0f980ad0392195415494771fd600d407a81070f3a1d0c41b8839043e22dc41288c5023e119c2f784510c521114223813509aa18347ea4045807202740188029003e025c96381f1043a047a01cc09d006200a4008801f012e38f425d817c806300e4018801f017a07b41cc4039812a00e40fb8029013a017415484bb27464c248db8911074619ca01cc029013a025401885e5094607046868fa30eb620dc86b8672805300a4018c01102d500a600380290062112c0768095013a007c33686270d8200e40228439192a070cb25863704ee037c044833f05fe0a242194039850a03b2014c0ed050a033c02280830abe03b401487a700720552022c607013900e60fb8073012900c61cc808301da007c05e81ec8023025c0e28083003e075c04e8655002213ec920803900a200c201cc0390022007c0128097008a0534080818b030e0f1485a8114808b00440768039202603ec06f8006807303b40088025007208b40a24039813a004400f8025028a075c02295c3013d00460128145013a03b42518155003e00440eb8655008a07dc02381b905ea001c060803902f61d6c2f58092808b0a3c14480cf2532001a008c01101f6007c0eb80ed008a0524142812f019d011604e865501da17ac022808503ed01160768155013a011c0228048808f12e42cf822b0aba08948f24045a39a024c273875b04650046076859f013a007c33680bd01ce011407d801f03ae0144076804b013a19549a78011026e37f409f401180a203b40258011017a039c25c859f003e06e40459329039e017c20180bf03ea20dc0a3887101c202740bc82a91621011602280468073027433980391221030604e8dff007221fa05ac4990cc6199433c965e813b027407640ad812e014402e80e4813b02740cb828d003e075c9818006813b033c0cb809705260712041c025028901ae957937280bf101c96b82c8809f19cc80d900280634d3c2ae4025812e071404a8025009e1954018806b0aba154425d889504dd00c60188154804b017c0fb8025012a05ac1468197015a2f6a035c05f03ee00c40aa8025012a12ec035816b01060a340cb40838a9e1954061406b816a025202fc289004900c60128095006203ec028822100930a14067403181be0a141e28234804b025400380310976009402480c1009219b401280070062) (ReplayFast.packedGroup 6 0x202428e8030802300442cf80790bd60522008c0010006071411880010006004c00b85ff02920044273800f04ad005e11884a10d1e55d4332866309ea13e468a86ef019a06d2009c7850292005c118800d0f0a128468a81af02d6012c2af80130a1a026a00bc7790f0a00342f287bb002d00760038149038a00140eb82a700a5005e00b803b02d6075cada8148802b122405a401380720152007c0010421002601c9118800b0554000c029002607140038009073200040068005246a091c00e81d6800b0014005804d001a004c00f8021005e0104013803d0ca2008a000c013001e00340048399002a000498d80c8802b03ec0228015170100060058075003e4f8c000802b105220b4288846100920054019400f800e003c00984fb008a03ec00f81c522ba0092009c0350051003e1cc8009800e00a402b800901f6119c014800d03ae12cc0e8800703a63f94408912301fe4ecc0678701106220a4416825b049a21dc460882505224e0c5db85ef03ee4db41c384d5026a18a4a164009808a139c004800f11760712004c029001a075c0038009002607ea008d3190f0a320a000c00100be0042025c051002101060009631002100f6af78010807700040bd40319a720042017cce5002100b6a1e801080570004b1980108053004400081e8804f00049c780108047008c8d24025a6c20042010c9570021007e00080e8803700040ba4019804605ba003c001000d005e000843480270184008400f81b20042005c4c100210016036801080030044000800f00dd0006000800502d5000600b81970022004c07d800b001a075c000855d005e02a432d931b2ada033c41480ab0522084a00bc0110016004c07d9123002220a47e1883110ee21ac005801301f601b426080010aba00bc120803b019e0a0c0fb40158c16033a002c011001e002c002819722de1184a1e801a800b0044007806f08960012007c00d0056002e005801504d2005c06780010aba065c007828903ee007c0eb8865200e2d2a007c011051207dc0cb80db00021af48c59511039e003c00c81490ec2181c33b82291221005e0088269002603ec0058218802b002c0e2801101b634540008015004e130403689570042339400b9545281e11840128127005a065c3038447117a21ac00fc01f019d0096011801128fe036c0008024804f0a14008806f0022005403380db1a2a000400982bb23165444069801700d20d5c2499292804b012c0ad4015802a065c0eb80110026445c07d401f8022004c12080fa8033065410284a30175005600880db050a0a240fb802528fe000400980fb087211e48f18019202601043cb80150eca181c63c4019802251fc00991e308f2036c142828903ee009400080fb003201040b681c70f2e48b400a4019802251fc009847900ce345415d80db098a00840759511003200948c5801f19920d5c11186670c6a1abca858b230102457c84f87330a81005e1a0926a80170b3401381c48003000401881c4800300c4000800d00510006008806f006200a40008149007a002c00b403d802e0044011804f0aca1304250816f03ca19ec03c400b8022002c0fb8031007a07940e7801301f60174031805b0289018e00881e502d501760a681510ec620ba01ec209038900c6008828501b600c400581f70002017403187970079018e008828500ba181c018843901b6002c00080130c9e0bcc26086c10385017600882850062004c00a80fa807b060421c8607169d002e144800b0389005e09180108017005c1418011001a004c07d800b032d005e00b802b815200a200bc01100ba00f403181bb00ca00049f485651a2a004c250847d0f220e5c17388cb0a5a14bc27c940f2452478c01580a70196005a02ec01100ba004403181bb17de0064aaf40658022000426281e50bca01ac89a406385060044000806303ca15ac03282b70566006c03680e328d24ad2032c0110ad6079418e801918b5018e0b580010bda021c14580cf0022000400980fb0d82013c078879f264207fa015c011000200ac0a5404f8002052201ec03d002100ae1258104800300042f5802b0022036c144813a805700ac014c011002600a407d402b800215941668d15004e1afc99e80cd018e139c2ff819504ae0712014c1c524da065a000c001038a00a4015404981de4a34046402b8022004c07d931b019d00a60148287032d00a60008011002603ec93681c4803701bc008400ba642033a000c28500021af40054015a59e06a2005c0110062036c00582dd26c1002e00884390026019423c91e30c0e2cca000c01101b600c400580010036018c1428011002603ec2f4819700ce345480f801508720d5c39a8029018a4d8436686e30f8620043ad804f03ad00a623c811280030044033800b0baa036c0188d1500264deca3d80d30576462c02490af225a0bfc144837d06e207dc014847923c60002014c1b10051000621c81970c0e30ec62a8001075a0eac2c5802a80cf00445e2824b00fe06ca032c08f002100560088013056e109c949400b802200c403380db1a2a004c005801b00c6005480f82b705fe0a1465040638022036c069802100bb1304037401b8022036c03481df26f6255c03740158022008c06d8d150026407c1ab873500ba201c3a3806300ca4deca3d82bb0092003c00d82ff04e60052031c01119fa)) (q (ReplayFast.packedGroup 2 0xde2005c00700164cf400d400b8942001c68a80150032002c2738035038a003c063819500b20e62007c01b000d00260038d150942012c2af85e500120052003c00f000e0a440674007801a075c9818006801f0044009800d0002001c00181f7038a00140b581d7001e00dc153855d015e0074207943b0bce) (q (ReplayFast.packedGroup 1 0x11c9038009014205aa004c461005a010a001c00100060712003c029000e00242f5801a801306bc0058035038a0014004816b001a075c2b2855d0cb6) (ReplayFast.packedGroup 0 0xe00140a28001005200fc006800303ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34631 : (runProg 6 (evenMask 217) (s34631,get4 s34631 0) p34631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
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
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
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
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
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
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  intro h8 h16 h21 h34 h38 h52 h56 h80 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34631 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3312,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),Z4272,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1590 91),Z5377,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6923,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩⟩,⟨⟨(R Z166 u8 8),Z3546,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4588,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),Z5782,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38)⟩,⟨(R u86 Z2792 86),Z7109,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4793 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u98 98),(R (R Z6302 u16 16) u80 80),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2954 57),(R (R Z7399 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z654,(R Z4022 u8 8),Z654,Z654⟩,⟨(R u91 Z1430 91),Z5082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2348,Z6765,Z2348,Z2348⟩,⟨Z3196,(R Z7770 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z922 86),Z4396,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1631 u16 16),(R Z5547 u56 56),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2594,Z6956,Z2594,Z2594⟩⟩,⟨⟨Z193,Z3595,Z193,Z193⟩,⟨(R u86 Z1147 86),Z4652,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u101 Z1939 101),(R Z5870 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2837,(R Z7180 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨Z1347,(R Z4842 u8 8),Z1347,Z1347⟩,⟨(R u108 Z2254 108),(R (R Z6332 u16 16) u80 80),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7433 u16 16) u80 80),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z681,Z4072,Z681,Z681⟩,⟨Z1503,Z5146,Z1503,Z1503⟩,⟨Z2385,(R (R Z6791 u16 16) u80 80),Z2385,Z2385⟩,Z3232⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3403,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u91 Z980 91),Z4460,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u34 Z1726 34),(R Z5639 u56 56),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u52 Z2655 52),(R (R Z7038 u16 16) u80 80),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3642,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1195 u85 85),(R Z4710 u56 56),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1997 101),Z6068,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7213,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3873,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1381 91),(R Z4876 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2270 108),Z6473,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3112 57),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z717,Z4140,Z717,Z717⟩,⟨(R u86 Z1531 86),Z5172,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2421,(R Z6848 u104 104),Z2421,Z2421⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1018,Z4528,Z1018,Z1018⟩,⟨Z1818,Z5741,Z1818,Z1818⟩,⟨(R u101 Z2729 101),(R (R Z7070 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3708,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1233,(R Z4765 u8 8),Z1233,Z1233⟩,⟨(R u121 Z2106 121),Z6146,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2938 121),(R (R Z7296 u16 16) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z605,(R Z3982 u8 8),Z605,Z605⟩,⟨(R u27 Z1398 27),Z5010,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),(R Z6723 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3173,(R Z7531 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z763,Z4192,Z763,Z763⟩,⟨Z1549,Z5192,Z1549,Z1549⟩,⟨(R (R Z2460 u16 16) u44 44),Z6890,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3316,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z904 u22 22),Z4288,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1597 91),Z5381,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2554 52),(R (R Z6932 u16 16) u80 80),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨Z176,Z3563,Z176,Z176⟩,⟨(R u86 Z1135 86),Z4604,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨(R u101 Z1892 101),Z5788,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u86 Z2797 86),Z7139,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4813 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2194 u44 44),(R (R Z6308 u16 16) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z7405 u16 16) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z663,(R Z4032 u8 8),Z663,Z663⟩,⟨(R u21 Z1455 21),Z5086,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2354 u38 38),Z6773,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3200,(R Z7775 u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z4412,Z933,Z933⟩,⟨Z1645,Z5591,Z1645,Z1645⟩,⟨Z2606,Z6990,Z2606,Z2606⟩⟩,⟨⟨Z247,Z3614,Z247,Z247⟩,⟨Z1158,Z4668,Z1158,Z1158⟩,⟨(R u37 Z1959 37),(R (R Z5970 u16 16) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2843,(R (R Z7190 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z508,Z3835,Z508,Z508⟩,⟨Z1354,(R Z4852 u8 8),Z1354,Z1354⟩,⟨(R u108 Z2258 108),(R (R Z6340 u16 16) u80 80),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7439 u16 16) u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z691,Z4088,Z691,Z691⟩,⟨Z1510,Z5151,Z1510,Z1510⟩,⟨Z2394,Z6797,Z2394,Z2394⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3433,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z4476,Z992,Z992⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5659 u56 56),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u52 Z2662 52),Z7044,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z334,Z3651,Z334,Z334⟩,⟨Z1199,Z4724,Z1199,Z1199⟩,⟨Z2016,(R Z6072 u104 104),Z2016,Z2016⟩,⟨(R (R Z2911 u104 104) u116 116),Z7239,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3879,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1385 91),(R Z4888 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2274 108),Z6584,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3136 121),(R (R Z7476 u16 16) u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z721 u80 80),Z4152,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u86 Z1535 86),Z5177,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2429,Z6854,Z2429,Z2429⟩,Z3267⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3491,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1029,Z4544,Z1029,Z1029⟩,⟨(R u52 Z1824 52),Z5752,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2740 101),(R (R Z7076 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3719,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1237,(R Z4774 u8 8),Z1237,Z1237⟩,⟨(R u34 Z2122 34),(R (R Z6176 u16 16) u80 80),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2942 121),(R (R Z7302 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z3994 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u27 Z1402 27),Z5065,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),(R (R Z6733 u16 16) u80 80),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3180,(R Z7544 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z768,Z4216,Z768,Z768⟩,⟨(R u27 Z1559 27),(R Z5299 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),Z6896,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z909 u22 22),Z4304,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1608,(R Z5408 u56 56),Z1608,Z1608⟩,⟨(R u34 Z2561 34),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨Z185,Z3570,Z185,Z185⟩,⟨(R u86 Z1139 86),Z4620,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨(R u101 Z1896 101),(R Z5848 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R Z7147 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z488,Z3810,Z488,Z488⟩,⟨Z1321,(R Z4818 u8 8),Z1321,Z1321⟩,⟨(R u108 Z2201 108),(R (R Z6316 u16 16) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2978 121),(R (R Z7410 u16 16) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z669,(R Z4040 u8 8),Z669,Z669⟩,⟨Z1489,Z5124,Z1489,Z1489⟩,⟨Z2374,(R (R Z6779 u16 16) u80 80),Z2374,Z2374⟩,⟨Z3204,(R Z7806 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3378,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z954 27),Z4428,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1654,Z5602,Z1654,Z1654⟩,⟨(R Z2641 u116 116),(R Z7010 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3619,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1173,(R Z4680 u56 56),Z1173,Z1173⟩,⟨(R u37 Z1969 37),Z5996,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2855,(R (R Z7196 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨Z1358,(R Z4858 u8 8),Z1358,Z1358⟩,⟨(R u108 Z2262 108),(R (R Z6344 u16 16) u80 80),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3090 108),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z702,(R Z4108 u56 56),Z702,Z702⟩,⟨Z1519,Z5155,Z1519,Z1519⟩,⟨Z2404,Z6803,Z2404,Z2404⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3441,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1001,Z4492,Z1001,Z1001⟩,⟨(R Z1787 u33 33),Z5671,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z7053 u16 16) u80 80),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨Z348,Z3666,Z348,Z348⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z4752 u8 8),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6109 u16 16) u80 80),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2929 57),(R Z7266 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3883,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1390 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),(R Z6618 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3143 121),(R (R Z7481 u16 16) u80 80),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z735,Z4168,Z735,Z735⟩,⟨Z1539,Z5181,Z1539,Z1539⟩,⟨Z2433,(R Z6860 u104 104),Z2433,Z2433⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1038 u116 116),Z4560,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u34 Z1831 34),Z5773,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z7081 u16 16) u80 80),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z434 65),Z3742,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1241 86),(R (R Z4780 u8 8) u56 56),(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨(R u34 Z2137 34),Z6209,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨Z2946,(R Z7335 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R Z639 u5 5),(R Z4002 u8 8),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1422 91),Z5070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2325,(R Z6740 u104 104),Z2325,Z2325⟩,⟨Z3184,(R Z7652 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R Z773 u80 80),Z4232,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1566 27),Z5342,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2493 57),(R (R Z6902 u16 16) u80 80),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3331,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z914 86),Z4376,(R u86 Z914 86),(R u86 Z914 86)⟩,⟨(R Z1627 u16 16),(R Z5517 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6944 u16 16) u80 80),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨Z189,Z3578,Z189,Z189⟩,⟨(R u86 (R Z1143 u85 85) 86),(R Z4636 u56 56),(R u86 (R Z1143 u85 85) 86),(R u86 (R Z1143 u85 85) 86)⟩,⟨(R u101 Z1901 101),(R Z5857 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),(R (R Z7173 u16 16) u80 80),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z496,Z3816,Z496,Z496⟩,⟨Z1329,(R Z4831 u8 8),Z1329,Z1329⟩,⟨(R u108 Z2250 108),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2982 121),(R (R Z7428 u16 16) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z677,(R Z4048 u8 8),Z677,Z677⟩,⟨(R Z1498 u85 85),Z5136,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2379,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2379,Z2379⟩,⟨Z3209,(R Z7817 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z971 91),Z4444,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u80 80),Z5607,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2646,Z7022,Z2646,Z2646⟩⟩,⟨⟨(R u86 Z293 86),Z3635,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1183,(R Z4696 u56 56),Z1183,Z1183⟩,⟨(R u37 Z1973 37),(R (R Z6042 u16 16) u80 80),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2887,(R (R Z7201 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u27 Z531 27),Z3863,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1377 27),(R Z4866 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),(R Z6372 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z3105,(R (R Z7459 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z706,Z4124,Z706,Z706⟩,⟨Z1527,Z5165,Z1527,Z1527⟩,⟨Z2414,Z6823,Z2414,Z2414⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3447,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u52 Z1005 52),Z4512,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1813,Z5715,Z1813,Z1813⟩,⟨(R u37 Z2714 37),(R Z7060 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z380,Z3690,Z380,Z380⟩,⟨(R u86 Z1229 86),(R Z4761 u8 8),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨(R u121 Z2093 121),Z6114,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z7280,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z3974 u8 8),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1394,(R Z4901 u8 8),Z1394,Z1394⟩,⟨(R u37 Z2294 37),Z6715,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3155,(R (R Z7488 u16 16) u80 80),Z3155,Z3155⟩⟩,⟨⟨Z744,Z4178,Z744,Z744⟩,⟨(R u86 Z1543 86),(R Z5187 u56 56),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2438,Z6875,Z2438,Z2438⟩,Z3283⟩⟩,⟨⟨⟨Z161,Z3525,Z161,Z161⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4574 u56 56),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5777,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2781,Z7090,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z450 65),Z3752,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1245,(R Z4787 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2155 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2950 57),(R Z7362 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4012 u8 8),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1426 91),Z5078,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6755,Z2336,Z2336⟩,⟨Z3192,(R Z7661 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4248,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1580 91),(R Z5359 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2529 121),Z6915,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3313,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z883,Z4276,Z883,Z883⟩,⟨(R u91 Z1591 91),(R Z5378 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u34 Z2547 34),(R Z6924 u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨(R Z167 u8 8),Z3547,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u86 Z1132 86),Z4592,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨(R u101 Z1889 101),(R Z5783 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2793,Z7113,Z2793,Z2793⟩⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4795 u8 8) u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R (R Z6303 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z7400 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z656,(R Z4024 u8 8),Z656,Z656⟩,⟨Z1446,Z5083,Z1446,Z1446⟩,⟨(R Z2350 u38 38),Z6767,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3197,(R Z7771 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,Z4400,Z924,Z924⟩,⟨(R Z1632 u16 16),Z5550,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u52 Z2597 52),(R Z6974 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3599,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1148,Z4656,Z1148,Z1148⟩,⟨(R u101 Z1940 101),(R Z5871 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2839,Z7182,Z2839,Z2839⟩⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,⟨Z1348,(R Z4843 u8 8),Z1348,Z1348⟩,⟨(R u108 Z2255 108),(R (R Z6337 u16 16) u80 80),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7435 u16 16) u80 80),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z688,Z4076,Z688,Z688⟩,⟨Z1504,Z5147,Z1504,Z1504⟩,⟨Z2388,(R (R Z6792 u16 16) u80 80),Z2388,Z2388⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z4464,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z5653,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u52 Z2656 52),Z7039,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3644,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1196 u85 85),(R Z4712 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1998 101),(R Z6069 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z7230 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3874,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1382 91),(R Z4882 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2271 108),Z6498,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3117 57),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z718 u80 80),Z4144,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1532,(R Z5174 u56 56),Z1532,Z1532⟩,⟨Z2424,Z6850,Z2424,Z2424⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1021,Z4532,Z1021,Z1021⟩,⟨(R u34 Z1819 34),(R Z5747 u56 56),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u101 Z2732 101),(R (R Z7071 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z402 u104 104),Z3713,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1234,(R Z4766 u8 8),Z1234,Z1234⟩,⟨(R u121 Z2109 121),Z6148,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2939 121),(R (R Z7298 u16 16) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z606 108),(R Z3984 u8 8),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1399 27),Z5020,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z6725,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3174,(R Z7540 u104 104),Z3174,Z3174⟩⟩,⟨⟨Z764,Z4200,Z764,Z764⟩,⟨Z1553,(R Z5231 u56 56),Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u44 44),Z6892,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z905 u22 22),Z4292,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u91 Z1598 91),Z5403,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 (R u34 Z2557 34) 52),(R (R Z6934 u16 16) u80 80),(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩⟩,⟨⟨Z181,Z3564,Z181,Z181⟩,⟨(R u86 Z1136 86),(R Z4608 u56 56),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨(R u101 Z1893 101),Z5829,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u86 Z2798 86),Z7142,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4814 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2195 u44 44),(R (R Z6313 u16 16) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2975 121),(R (R Z7406 u16 16) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z665,(R (R Z4034 u8 8) u56 56),Z665,Z665⟩,⟨(R u21 Z1456 21),Z5115,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2355 u38 38),Z6774,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3201,Z7782,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,Z4416,Z936,Z936⟩,⟨Z1647,(R Z5594 u56 56),Z1647,Z1647⟩,⟨Z2620,(R Z7001 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3615,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1161 21),Z4672,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1960 37),(R (R Z5971 u16 16) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2845,(R (R Z7191 u16 16) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z509,Z3840,Z509,Z509⟩,⟨Z1355,(R (R Z4855 u8 8) u56 56),Z1355,Z1355⟩,⟨(R u108 Z2259 108),(R (R Z6341 u16 16) u80 80),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7441 u16 16) u80 80),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z694 u16 16),Z4092,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1512,Z5152,Z1512,Z1512⟩,⟨Z2398,(R Z6798 u104 104),Z2398,Z2398⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3434,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z993 52),Z4480,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1765,Z5660,Z1765,Z1765⟩,⟨(R u52 Z2663 52),(R Z7045 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z335,Z3661,Z335,Z335⟩,⟨(R Z1200 u85 85),Z4728,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6092,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2915 57),Z7242,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨(R u91 Z1387 91),(R Z4889 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2275 108),(R Z6606 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3137 121),(R (R Z7477 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z722,Z4156,Z722,Z722⟩,⟨Z1536,Z5178,Z1536,Z1536⟩,⟨Z2430,Z6855,Z2430,Z2430⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,Z4548,Z1032,Z1032⟩,⟨Z1825,Z5760,Z1825,Z1825⟩,⟨(R Z2748 u85 85),(R (R Z7077 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z406,Z3722,Z406,Z406⟩,⟨(R u86 Z1238 86),(R Z4776 u8 8),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u34 Z2126 34),Z6185,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2943 121),(R (R Z7304 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,(R Z3996 u8 8),Z618,Z618⟩,⟨(R u27 Z1403 27),Z5066,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z6734,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3181,(R Z7545 u104 104),Z3181,Z3181⟩⟩,⟨⟨Z770,Z4220,Z770,Z770⟩,⟨(R u27 Z1560 27),(R Z5303 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2473 108),Z6898,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3323,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z910 86),Z4308,(R u86 Z910 86),(R u86 Z910 86)⟩,⟨Z1617,Z5409,Z1617,Z1617⟩,⟨Z2574,(R (R Z6940 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z186,Z3572,Z186,Z186⟩,⟨(R u86 Z1140 86),Z4624,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨(R u101 Z1897 101),(R Z5849 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2824,(R Z7150 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,⟨Z1324,(R (R Z4822 u8 8) u56 56),Z1324,Z1324⟩,⟨(R u108 Z2203 108),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2979 121),(R (R Z7423 u16 16) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z670,(R Z4042 u8 8),Z670,Z670⟩,⟨(R Z1494 u85 85),Z5125,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2376,(R (R Z6781 u16 16) u80 80),Z2376,Z2376⟩,⟨Z3206,(R Z7807 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3380,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z964 91),Z4432,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1655 u80 80),(R Z5604 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2642 u116 116),(R Z7011 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u86 Z285 86),Z3620,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1180,Z4684,Z1180,Z1180⟩,⟨(R u37 Z1970 37),(R Z5998 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2856,(R (R Z7197 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u27 Z518 27),Z3859,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1363 27),(R Z4862 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2263 108),(R (R Z6346 u16 16) u80 80),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u108 Z3094 108),(R (R Z7455 u16 16) u80 80),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z703,Z4112,Z703,Z703⟩,⟨(R Z1521 u22 22),Z5156,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2406,Z6804,Z2406,Z2406⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3443,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u52 Z1002 52),(R Z4500 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1788 u33 33),Z5691,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2700,Z7054,Z2700,Z2700⟩⟩,⟨⟨Z349,Z3668,Z349,Z349⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z4755 u8 8),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6110 u16 16) u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),(R Z7267 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3885,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1391 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2287 37),(R Z6620 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3144 121),(R (R Z7482 u16 16) u80 80),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z738,Z4172,Z738,Z738⟩,⟨(R u86 Z1540 86),Z5182,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2434,Z6869,Z2434,Z2434⟩,Z3276⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,⟨(R Z1039 u116 116),Z4564,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u52 (R u34 Z1834 34) 52),Z5774,(R u52 (R u34 Z1834 34) 52),(R u52 (R u34 Z1834 34) 52)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z7083,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3743,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u86 Z1242 86),(R Z4783 u8 8),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R Z2140 u44 44),Z6211,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2947 57),Z7338,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4004 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1423 91),Z5072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2329,Z6742,Z2329,Z2329⟩,⟨Z3186,Z7655,Z3186,Z3186⟩⟩,⟨⟨(R Z774 u80 80),Z4236,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1570 27),(R Z5348 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2511 u33 33),Z6906,(R Z2511 u33 33),(R Z2511 u33 33)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u86 Z916 86),Z4380,(R u86 Z916 86),(R u86 Z916 86)⟩,⟨Z1628,Z5529,Z1628,Z1628⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6945 u16 16) u80 80),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨Z190,Z3579,Z190,Z190⟩,⟨(R u86 (R Z1144 u85 85) 86),Z4640,(R u86 (R Z1144 u85 85) 86),(R u86 (R Z1144 u85 85) 86)⟩,⟨(R u101 Z1902 101),(R Z5863 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2831 u56 56),Z7176,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z497,Z3817,Z497,Z497⟩,⟨Z1330,(R Z4836 u8 8),Z1330,Z1330⟩,⟨(R u108 Z2251 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2998,(R (R Z7429 u16 16) u80 80),Z2998,Z2998⟩⟩,⟨⟨Z678,Z4052,Z678,Z678⟩,⟨(R Z1499 u85 85),Z5138,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2380,(R (R Z6787 u16 16) u80 80),Z2380,Z2380⟩,⟨Z3210,Z7834,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3386,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u91 Z973 91),Z4448,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5611,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2649 52),Z7026,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z295,Z3637,Z295,Z295⟩,⟨Z1184,Z4700,Z1184,Z1184⟩,⟨(R u37 Z1974 37),(R (R Z6044 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2889,Z7203,Z2889,Z2889⟩⟩,⟨⟨(R u91 Z544 91),Z3864,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1378 91),(R Z4867 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2267 108),Z6383,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3106 57),(R (R Z7460 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z707,Z4126,Z707,Z707⟩,⟨(R u86 Z1528 86),Z5166,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2415,Z6830,Z2415,Z2415⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3449,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,Z4516,Z1006,Z1006⟩,⟨Z1814,Z5716,Z1814,Z1814⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7062,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z382,Z3691,Z382,Z382⟩,⟨(R u86 Z1230 86),(R Z4762 u8 8),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨(R u121 Z2096 121),Z6116,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),Z7282,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z593,(R Z3976 u8 8),Z593,Z593⟩,⟨(R u27 Z1395 27),(R Z4902 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2296 37),(R (R Z6716 u16 16) u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3158,(R Z7504 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),Z4180,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u86 Z1544 86),(R Z5189 u56 56),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2443,Z6877,Z2443,Z2443⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3539,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4576 u56 56),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u37 Z1879 37),Z5778,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u86 Z2783 86),Z7092,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨Z455,Z3754,Z455,Z455⟩,⟨Z1246,(R Z4788 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2156 108),(R (R Z6295 u16 16) u80 80),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2951 57),(R Z7371 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z645,(R Z4014 u8 8),Z645,Z645⟩,⟨(R u91 Z1427 91),Z5079,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2341,(R Z6756 u104 104),Z2341,Z2341⟩,⟨Z3193,Z7673,Z3193,Z3193⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4252,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1584 91),Z5363,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2532 121),Z6916,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3314,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,Z4280,Z887,Z887⟩,⟨(R u91 Z1592 91),Z5379,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2551 34),Z6926,(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨Z172,Z3550,Z172,Z172⟩,⟨(R u86 Z1133 86),Z4596,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R u101 Z1890 101),(R Z5784 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u86 Z2794 86),Z7116,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4796 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2188,(R (R Z6304 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u57 Z2956 57),(R (R Z7402 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z657,(R Z4026 u8 8),Z657,Z657⟩,⟨Z1447,(R Z5084 u56 56),Z1447,Z1447⟩,⟨(R Z2351 u38 38),Z6770,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3198,(R Z7773 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z926 86),Z4404,(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1636,(R Z5568 u56 56),Z1636,Z1636⟩,⟨(R u52 Z2598 52),Z6983,(R u52 Z2598 52),(R u52 Z2598 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3602,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1151 21),(R Z4660 u56 56),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1941 101),Z5958,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2840,Z7187,Z2840,Z2840⟩⟩,⟨⟨Z506,Z3825,Z506,Z506⟩,⟨Z1350,(R Z4847 u8 8),Z1350,Z1350⟩,⟨(R u108 Z2256 108),(R (R Z6338 u16 16) u80 80),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z689,Z4080,Z689,Z689⟩,⟨Z1506,Z5148,Z1506,Z1506⟩,⟨Z2389,Z6794,Z2389,Z2389⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z4468,Z985,Z985⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z5656,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u52 Z2657 52),Z7041,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z326 u5 5),Z3645,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1197 u85 85),(R Z4716 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1999 101),(R Z6070 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2909 u104 104),Z7232,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u91 Z555 91),Z3875,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1383 91),(R Z4886 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),(R Z6570 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3118 57),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u80 80),Z4148,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1533,Z5175,Z1533,Z1533⟩,⟨Z2427,Z6851,Z2427,Z2427⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3488,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1026,Z4536,Z1026,Z1026⟩,⟨(R u52 (R u34 Z1821 34) 52),(R Z5748 u56 56),(R u52 (R u34 Z1821 34) 52),(R u52 (R u34 Z1821 34) 52)⟩,⟨(R u101 Z2734 101),(R (R Z7073 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3716,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1235,(R Z4767 u8 8),Z1235,Z1235⟩,⟨Z2112,Z6158,Z2112,Z2112⟩,⟨(R u121 Z2940 121),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z607 108),(R Z3986 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1400 27),Z5057,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z6726,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3178,(R Z7541 u104 104),Z3178,Z3178⟩⟩,⟨⟨Z765,Z4208,Z765,Z765⟩,⟨(R u27 Z1554 27),Z5271,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),(R Z6893 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3297⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3319,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z906 u22 22),Z4296,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1603,(R Z5404 u56 56),Z1603,Z1603⟩,⟨(R u34 Z2558 34),(R (R Z6935 u16 16) u80 80),(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨Z183,Z3566,Z183,Z183⟩,⟨(R u86 Z1137 86),Z4612,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨(R u101 Z1894 101),Z5841,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u86 Z2799 86),Z7143,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z484,Z3793,Z484,Z484⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4815 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R (R Z7408 u16 16) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z666,(R (R Z4036 u8 8) u56 56),Z666,Z666⟩,⟨Z1470,Z5116,Z1470,Z1470⟩,⟨Z2368,Z6776,Z2368,Z2368⟩,⟨Z3202,(R Z7803 u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨(R u27 Z941 27),Z4420,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1650,Z5598,Z1650,Z1650⟩,⟨Z2632,Z7006,Z2632,Z2632⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3616,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1163 21),Z4676,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1961 37),Z5974,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2853,(R (R Z7193 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z510,Z3841,Z510,Z510⟩,⟨Z1356,(R Z4856 u8 8),Z1356,Z1356⟩,⟨(R u108 Z2260 108),(R (R Z6342 u16 16) u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,(R (R Z7442 u16 16) u80 80),Z3052,Z3052⟩⟩,⟨⟨(R Z695 u16 16),Z4096,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1513,(R Z5153 u56 56),Z1513,Z1513⟩,⟨Z2401,Z6800,Z2401,Z2401⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3437,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z995,Z4484,Z995,Z995⟩,⟨Z1773,Z5661,Z1773,Z1773⟩,⟨(R u52 Z2667 52),Z7047,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z346,Z3663,Z346,Z346⟩,⟨Z1201,Z4732,Z1201,Z1201⟩,⟨(R (R Z2033 u8 8) u38 38),Z6094,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2917 57),(R Z7257 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨(R u91 Z1388 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R Z6608 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3138 121),(R (R Z7478 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z723 u80 80),Z4160,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u86 Z1537 86),(R Z5179 u56 56),(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2431,(R Z6857 u104 104),Z2431,Z2431⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,Z4552,Z1036,Z1036⟩,⟨(R u52 Z1828 52),Z5767,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2753,(R (R Z7079 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z411 1),Z3724,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u86 Z1239 86),(R Z4777 u8 8),(R u86 Z1239 86),(R u86 Z1239 86)⟩,⟨(R u34 Z2134 34),Z6187,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2944 121),(R (R Z7305 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,(R Z3998 u8 8),Z621,Z621⟩,⟨(R u27 Z1404 27),Z5067,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z6736,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3182,Z7552,Z3182,Z3182⟩⟩,⟨⟨(R Z771 u80 80),Z4224,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1564 27),Z5340,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6899,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z4312,Z911,Z911⟩,⟨Z1621,(R Z5412 u56 56),Z1621,Z1621⟩,⟨Z2585,(R (R Z6941 u16 16) u80 80),Z2585,Z2585⟩⟩,⟨⟨Z187,Z3574,Z187,Z187⟩,⟨(R u86 Z1141 86),Z4628,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u101 Z1898 101),(R Z5853 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2827 u56 56),Z7158,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z492,Z3813,Z492,Z492⟩,⟨Z1327,(R Z4826 u8 8),Z1327,Z1327⟩,⟨(R u108 Z2205 108),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2980 121),(R (R Z7425 u16 16) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z671,(R Z4044 u8 8),Z671,Z671⟩,⟨(R Z1495 u85 85),Z5127,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2377,(R (R Z6782 u16 16) u80 80),Z2377,Z2377⟩,⟨Z3207,(R Z7810 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3382,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u91 Z967 91),Z4436,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1656 u80 80),Z5605,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2644 u116 116),(R Z7013 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u86 Z287 86),Z3632,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨(R u37 Z1971 37),(R Z6000 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2857,(R (R Z7199 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u27 Z522 27),Z3860,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1365 27),(R (R Z4864 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2264 108),Z6358,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3097 108),(R (R Z7456 u16 16) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z704,Z4116,Z704,Z704⟩,⟨(R Z1524 u22 22),Z5159,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2407,Z6805,Z2407,Z2407⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3445,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1003,Z4504,Z1003,Z1003⟩,⟨Z1801,Z5711,Z1801,Z1801⟩,⟨(R u37 Z2703 37),Z7057,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z350,Z3670,Z350,Z350⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z4756 u8 8),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u57 Z2067 57),(R (R Z6111 u16 16) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),(R Z7270 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z589 u44 44),Z3886,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1392 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2290 37),(R Z6624 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3149 121),(R (R Z7486 u16 16) u80 80),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z739,(R Z4174 u56 56),Z739,Z739⟩,⟨(R u86 Z1541 86),(R Z5183 u56 56),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2435,Z6871,Z2435,Z2435⟩,Z3277⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R Z1040 u116 116),Z4568,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u52 Z1837 52),(R Z5775 u56 56),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7084,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3746,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1243 86),(R Z4785 u8 8),(R u86 Z1243 86),(R u86 Z1243 86)⟩,⟨(R u108 Z2144 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2948 57),Z7341,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4006 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1424 91),Z5076,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2330,(R (R Z6749 u16 16) u80 80),Z2330,Z2330⟩,⟨Z3187,Z7657,Z3187,Z3187⟩⟩,⟨⟨(R Z775 u80 80),(R Z4240 u56 56),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1571 27),Z5352,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2516 121),(R Z6909 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z920 86),Z4384,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R Z1629 u16 16),(R Z5538 u56 56),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2592 u98 98),Z6950,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z191,Z3589,Z191,Z191⟩,⟨(R u86 (R Z1145 u85 85) 86),Z4644,(R u86 (R Z1145 u85 85) 86),(R u86 (R Z1145 u85 85) 86)⟩,⟨(R u101 Z1903 101),(R Z5865 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2832,Z7177,Z2832,Z2832⟩⟩,⟨⟨Z498,Z3818,Z498,Z498⟩,⟨Z1331,(R Z4838 u8 8),Z1331,Z1331⟩,⟨(R u108 Z2252 108),(R (R Z6328 u16 16) u80 80),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7431 u16 16) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z679,Z4056,Z679,Z679⟩,⟨Z1500,Z5141,Z1500,Z1500⟩,⟨Z2381,(R (R Z6788 u16 16) u80 80),Z2381,Z2381⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3388,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z977 91),Z4452,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5616,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2650 52),Z7029,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z300,Z3639,Z300,Z300⟩,⟨Z1193,Z4704,Z1193,Z1193⟩,⟨(R u101 Z1995 101),Z6046,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2894,(R Z7207 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u91 Z546 91),Z3866,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1379 91),(R Z4869 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),Z6384,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3110 57),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z715,Z4128,Z715,Z715⟩,⟨Z1529,Z5169,Z1529,Z1529⟩,⟨Z2417,Z6833,Z2417,Z2417⟩,Z3259⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u52 Z1008 52),Z4520,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1815,(R Z5734 u56 56),Z1815,Z1815⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7066,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z385,Z3694,Z385,Z385⟩,⟨(R u86 Z1231 86),(R Z4763 u8 8),(R u86 Z1231 86),(R u86 Z1231 86)⟩,⟨(R u121 Z2100 121),Z6126,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2935 121),(R (R Z7293 u16 16) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z595 108),(R Z3978 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1396 27),(R Z4903 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2299,Z6720,Z2299,Z2299⟩,⟨Z3161,Z7506,Z3161,Z3161⟩⟩,⟨⟨(R Z749 u16 16),Z4184,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1545,Z5190,Z1545,Z1545⟩,⟨Z2449,Z6881,Z2449,Z2449⟩,Z3291⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3540,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4580,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1880 37),(R Z5779 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u86 Z2788 86),Z7093,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1247,(R Z4789 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2159 108),(R (R Z6296 u16 16) u80 80),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2952 57),(R Z7374 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z647,(R Z4016 u8 8),Z647,Z647⟩,⟨(R u91 Z1428 91),Z5080,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2342,Z6761,Z2342,Z2342⟩,⟨Z3194,Z7680,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z859 65),Z4264,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),(R Z5369 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2537,(R (R Z6917 u16 16) u80 80),Z2537,Z2537⟩,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3315,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z4284,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5380,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 (R u34 Z2553 34) 52),Z6931,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩⟩,⟨⟨Z175,Z3551,Z175,Z175⟩,⟨(R u86 Z1134 86),Z4600,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨(R u101 Z1891 101),(R Z5785 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u86 Z2795 86),Z7119,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4797 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,(R Z4028 u8 8),Z660,Z660⟩,⟨(R u21 Z1449 21),Z5085,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2353 u38 38),(R Z6771 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3199,(R Z7774 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z927 86),(R Z4408 u56 56),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1641,(R Z5583 u56 56),Z1641,Z1641⟩,⟨(R u52 Z2600 52),Z6986,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3613,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1152 21),Z4664,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1958,(R (R Z5969 u16 16) u80 80),Z1958,Z1958⟩,⟨Z2841,(R (R Z7188 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,⟨Z1353,(R Z4849 u8 8),Z1353,Z1353⟩,⟨(R u108 Z2257 108),(R (R Z6339 u16 16) u80 80),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7438 u16 16) u80 80),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z690,Z4084,Z690,Z690⟩,⟨Z1507,Z5150,Z1507,Z1507⟩,⟨Z2392,Z6795,Z2392,Z2392⟩,Z3236⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3432,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,Z4472,Z989,Z989⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5657,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u52 Z2661 52),Z7042,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z331,Z3649,Z331,Z331⟩,⟨(R Z1198 u85 85),(R Z4720 u56 56),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2000 101),(R Z6071 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7233,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3876,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1384 91),(R Z4887 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2273 108),(R Z6572 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3132 121),(R (R Z7474 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z720 u80 80),Z4150,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u86 Z1534 86),Z5176,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2428,Z6853,Z2428,Z2428⟩,Z3265⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3489,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1027,(R Z4540 u56 56),Z1027,Z1027⟩,⟨(R u34 Z1822 34),(R Z5749 u56 56),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u101 Z2738 101),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3718,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1236,(R Z4773 u8 8),Z1236,Z1236⟩,⟨Z2117,(R (R Z6174 u16 16) u80 80),Z2117,Z2117⟩,⟨(R u121 Z2941 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z3988 u8 8),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1401 27),Z5063,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z6728,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3179,(R Z7543 u104 104),Z3179,Z3179⟩⟩,⟨⟨Z766,Z4212,Z766,Z766⟩,⟨(R u27 Z1558 27),Z5276,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2464,Z6895,Z2464,Z2464⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z908 u22 22),(R Z4300 u56 56),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1606,Z5405,Z1606,Z1606⟩,⟨(R u34 Z2560 34),(R (R Z6937 u16 16) u80 80),(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨Z184,Z3569,Z184,Z184⟩,⟨(R u86 Z1138 86),Z4616,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R u101 Z1895 101),(R Z5847 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,Z7144,Z2800,Z2800⟩⟩,⟨⟨Z486,Z3799,Z486,Z486⟩,⟨Z1307,(R Z4816 u8 8),Z1307,Z1307⟩,⟨(R u108 Z2198 108),(R (R Z6315 u16 16) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),(R (R Z7409 u16 16) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z668,(R Z4038 u8 8),Z668,Z668⟩,⟨Z1483,Z5117,Z1483,Z1483⟩,⟨Z2371,Z6777,Z2371,Z2371⟩,⟨Z3203,(R Z7805 u104 104),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3376,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z945 27),Z4424,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1653 u80 80),Z5601,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2639,Z7007,Z2639,Z2639⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3618,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1164 21),(R Z4678 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),Z5986,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2854,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z511,Z3854,Z511,Z511⟩,⟨Z1357,(R Z4857 u8 8),Z1357,Z1357⟩,⟨(R u108 Z2261 108),(R (R Z6343 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R Z3075 u44 44),(R (R Z7443 u16 16) u80 80),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z697 u16 16),Z4100,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1516,Z5154,Z1516,Z1516⟩,⟨Z2403,Z6801,Z2403,Z2403⟩,Z3245⟩⟩,⟨⟨⟨Z88,Z3439,Z88,Z88⟩,⟨(R u52 Z999 52),Z4488,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1786 u33 33),Z5666,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7050,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨Z347,Z3665,Z347,Z347⟩,⟨Z1206,(R Z4751 u8 8),Z1206,Z1206⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6096,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2924 57),Z7259,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z586 u16 16),Z3882,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1389 91),(R Z4892 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),(R Z6612 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3142 121),(R (R Z7480 u16 16) u80 80),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨Z1538,Z5180,Z1538,Z1538⟩,⟨Z2432,(R Z6858 u104 104),Z2432,Z2432⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1037 u116 116),Z4556,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u52 (R u34 Z1830 34) 52),(R Z5770 u56 56),(R u52 (R u34 Z1830 34) 52),(R u52 (R u34 Z1830 34) 52)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7080 u16 16) u80 80),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z429,Z3739,Z429,Z429⟩,⟨(R u86 Z1240 86),(R Z4778 u8 8),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u34 Z2135 34),(R Z6202 u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2945 121),(R Z7312 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z628,(R Z4000 u8 8),Z628,Z628⟩,⟨(R u91 Z1421 91),(R Z5069 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z6737,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3183,Z7564,Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),Z4228,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1565 27),Z5341,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2490 57),Z6901,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z913,Z4372,Z913,Z913⟩,⟨Z1624,(R Z5413 u56 56),Z1624,Z1624⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6943 u16 16) u80 80),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨Z188,Z3575,Z188,Z188⟩,⟨(R u86 (R Z1142 u85 85) 86),Z4632,(R u86 (R Z1142 u85 85) 86),(R u86 (R Z1142 u85 85) 86)⟩,⟨(R u101 Z1899 101),Z5854,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),Z7165,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z495,Z3814,Z495,Z495⟩,⟨Z1328,(R Z4827 u8 8),Z1328,Z1328⟩,⟨Z2222,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R (R (R Z7426 u16 16) u80 80) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z676,(R Z4046 u8 8),Z676,Z676⟩,⟨Z1496,(R Z5134 u56 56),Z1496,Z1496⟩,⟨Z2378,(R (R Z6784 u16 16) u80 80),Z2378,Z2378⟩,⟨Z3208,(R Z7815 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3384,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z970 91),Z4440,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1657 u80 80),Z5606,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2645 u116 116),(R Z7014 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u86 Z289 86),Z3633,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1182,Z4692,Z1182,Z1182⟩,⟨(R u37 Z1972 37),Z6018,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2858,(R (R Z7200 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u27 Z524 27),Z3861,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1372 27),(R Z4865 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2265 108),Z6366,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3100 u116 116),(R (R Z7458 u16 16) u80 80),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z705,Z4120,Z705,Z705⟩,⟨(R Z1525 u22 22),Z5162,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2412,(R Z6821 u104 104),Z2412,Z2412⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3446,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u52 Z1004 52),Z4508,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1812,(R Z5713 u56 56),Z1812,Z1812⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7059,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z352,Z3689,Z352,Z352⟩,⟨(R u86 Z1228 86),(R Z4757 u8 8),(R u86 Z1228 86),(R u86 Z1228 86)⟩,⟨(R u57 Z2070 57),(R (R Z6112 u16 16) u80 80),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2932 121),Z7278,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3891,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1393 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2291 37),(R Z6628 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),(R (R Z7487 u16 16) u80 80),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z742,(R Z4176 u56 56),Z742,Z742⟩,⟨Z1542,Z5184,Z1542,Z1542⟩,⟨Z2437,Z6872,Z2437,Z2437⟩,Z3280⟩⟩,⟨⟨⟨Z149,Z3524,Z149,Z149⟩,⟨(R Z1041 u116 116),Z4572,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1853 108),Z5776,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z7086,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3750,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1244,(R Z4786 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2147 108),(R (R Z6293 u16 16) u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2949 57),Z7347,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4008 u8 8),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1425 91),Z5077,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2335,Z6750,Z2335,Z2335⟩,⟨Z3188,Z7658,Z3188,Z3188⟩⟩,⟨⟨Z830,Z4244,Z830,Z830⟩,⟨(R u27 Z1572 27),Z5353,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2525 121),Z6911,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3341,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z921 86),Z4388,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R Z1630 u16 16),Z5545,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6951 u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨Z192,Z3594,Z192,Z192⟩,⟨(R u86 (R Z1146 u85 85) 86),Z4648,(R u86 (R Z1146 u85 85) 86),(R u86 (R Z1146 u85 85) 86)⟩,⟨(R u101 Z1904 101),(R Z5869 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2834,Z7179,Z2834,Z2834⟩⟩,⟨⟨Z499,Z3820,Z499,Z499⟩,⟨Z1345,(R Z4839 u8 8),Z1345,Z1345⟩,⟨(R u108 Z2253 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7432 u16 16) u80 80),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z680,Z4060,Z680,Z680⟩,⟨Z1501,Z5145,Z1501,Z1501⟩,⟨Z2382,(R (R Z6790 u16 16) u80 80),Z2382,Z2382⟩,Z3219⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3390,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u91 Z979 91),(R Z4456 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5636,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2651 52),Z7037,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3641,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1194,Z4708,Z1194,Z1194⟩,⟨(R u101 Z1996 101),Z6048,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2900,Z7209,Z2900,Z2900⟩⟩,⟨⟨(R u91 Z548 91),Z3868,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1380 91),(R Z4874 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2269 108),(R Z6464 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3111 57),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z716,Z4136,Z716,Z716⟩,⟨Z1530,Z5171,Z1530,Z1530⟩,⟨Z2418,Z6837,Z2418,Z2418⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3462,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1016,Z4524,Z1016,Z1016⟩,⟨Z1817,Z5736,Z1817,Z1817⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z7068 u16 16) u80 80),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z391,Z3696,Z391,Z391⟩,⟨Z1232,(R (R Z4764 u8 8) u56 56),Z1232,Z1232⟩,⟨(R u121 Z2102 121),(R Z6138 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2937 121),(R (R Z7295 u16 16) u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z600 108),(R Z3980 u8 8),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1397 27),Z4988,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z6722,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3172,Z7507,Z3172,Z3172⟩⟩,⟨⟨Z761,Z4188,Z761,Z761⟩,⟨(R u86 Z1546 86),Z5191,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6886 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3292⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3545,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4584,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1885 37),Z5780,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,Z7094,Z2790,Z2790⟩⟩,⟨⟨Z463,Z3758,Z463,Z463⟩,⟨Z1252,(R Z4792 u8 8),Z1252,Z1252⟩,⟨Z2162,(R (R Z6301 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u57 Z2953 57),(R Z7375 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z648,(R Z4020 u8 8),Z648,Z648⟩,⟨(R u91 Z1429 91),Z5081,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2345,(R (R Z6764 u16 16) u80 80),Z2345,Z2345⟩,⟨Z3195,Z7699,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z866 65),Z4268,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1586 91),Z5376,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2541,Z6921,Z2541,Z2541⟩,Z3311⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34631 ok34631)
