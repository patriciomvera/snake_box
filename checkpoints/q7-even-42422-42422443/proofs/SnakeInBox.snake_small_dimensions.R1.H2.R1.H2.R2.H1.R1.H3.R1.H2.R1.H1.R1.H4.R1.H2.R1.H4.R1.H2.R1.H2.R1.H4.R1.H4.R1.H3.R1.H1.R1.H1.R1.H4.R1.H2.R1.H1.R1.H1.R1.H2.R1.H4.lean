import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s26614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7084387479601361141788) (lf 57349) (lf 57349)) (node (lf 12483674284) (lf 7231916385199915925512) (lf 12483674284) (lf 12483674284)) (lf 5839167571) (lf 141304224522429)) (node (node (lf 112711552868493) (lf 1144046258022760488) (lf 112711552868493) (lf 112711552868493)) (node (lf 7084346957107568115856) (lf 8117450174931155845132) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 12839492374438441811996) (lf 3260685)) (node (node (lf 85232590831888008332066826) (lf 1112518859460280328) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138001394393243) (lf 122056126218266) (lf 138001394393243) (lf 138001394393243)) (lf 134706081079493) (lf 3277149)) (node (node (lf 35736342749213) (lf 107764152664132) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691323553) (lf 882793493264105504) (lf 106115691323553) (lf 106115691323553)) (lf 2056419) (lf 810740301567524904))) (node (node (node (lf 1089541) (lf 8412490003615593103390) (lf 1089541) (lf 1089541)) (node (lf 15906250925) (lf 8707854069482969071624) (lf 15906250925) (lf 15906250925)) (lf 1761491) (lf 17114816735)) (node (node (lf 86871083442310) (lf 1080989266974900276) (lf 86871083442310) (lf 86871083442310)) (node (lf 11363716799950966136882) (lf 103363622961166) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 105784551419033653416149022) (lf 3211553)) (node (node (lf 51129505521691) (lf 999897532962947084) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738221977629) (lf 107764756545596) (lf 35738221977629) (lf 35738221977629)) (lf 8121000009) (lf 3244397)) (node (node (lf 123705863954577) (lf 5239505895649074839560) (lf 123705863954577) (lf 123705863954577)) (node (lf 1613893) (lf 882802289357127728) (lf 1613893) (lf 1613893)) (lf 16980549845) (lf 864790094165835828))) (node (node (node (lf 10134560903) (lf 7084360464600666636328) (lf 10134560903) (lf 10134560903)) (node (lf 1450159) (lf 84671790792716) (lf 1450159) (lf 1450159)) (lf 14295834777) (lf 141304359002337)) (node (node (lf 792721505079378060) (lf 1117024662405972040) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1564839) (lf 720654011073822734) (lf 1564839) (lf 1564839)) (lf 1843297) (lf 3506485)) (node (node (lf 121508719763613) (lf 1112518859862933518) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100905906333) (lf 129757136912476) (lf 139100905906333) (lf 139100905906333)) (lf 13429788191944845590572) (lf 3539325)) (node (node (lf 1859747) (lf 7231763262812585050120) (lf 1859747) (lf 1859747)) (node (lf 1646665) (lf 1153029265336959044) (lf 1646665) (lf 1646665)) (lf 17249018101) (lf 1135030261064368224))) (node (node (node (lf 110512261177481) (lf 1080973873006575656) (lf 110512261177481) (lf 110512261177481)) (node (lf 11215908654132681343016) (lf 6493974566855176880140) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14832853147) (lf 9482770504547611443392)) (node (node (lf 10671546503) (lf 806222407751811080) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 8707745986390446866446) (lf 16711622837) (lf 16711622837)) (lf 15101304993) (lf 3227973)) (node (node (lf 88521357582479) (lf 98416626106394) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325179) (lf 990876586591518746) (lf 17114325179) (lf 17114325179)) (lf 17047617766) (lf 810733704497758236)) (node (node (lf 335881) (lf 5903651732698609958920) (lf 335881) (lf 335881)) (lf 14832738501) (lf 70926889492573) (lf 7084306414808068325404)))) (node (node (node (node (lf 548869) (lf 1080973872201269276) (lf 548869) (lf 548869)) (node (lf 4094042157) (lf 7231970428395444469768) (lf 4094042157) (lf 4094042157)) (lf 14698569875) (lf 139104127525053)) (node (node (lf 918828891648401540) (lf 6862999537914772619308) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8855301943827497287824) (lf 990868890010124300) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 139103053766813) (lf 3211535)) (node (node (lf 120407194837147) (lf 9396215820) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 107762877497376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 134155788370116) (lf 3211615)) (node (node (lf 35736342732825) (lf 999906875724562483) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197728441) (lf 9445615759235775758368) (lf 141300197728441) (lf 141300197728441)) (lf 9224480056518695862450) (lf 1008898685172187176))) (node (node (node (lf 106501) (lf 1080973872335487006) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 9445795890026731372552) (lf 103915728511117) (lf 103915728511117)) (lf 14430150857) (lf 70927023841401)) (node (node (lf 79724190736521) (lf 1080987068756918336) (lf 79724190736521) (lf 79724190736521)) (node (lf 134153036538034) (lf 122055320911886) (lf 134153036538034) (lf 134153036538034)) (lf 140202833862875) (lf 3195173)) (node (node (lf 33537319477261) (lf 12013649934) (lf 33537319477261) (lf 33537319477261)) (node (lf 33538661785629) (lf 129754989428796) (lf 33538661785629) (lf 33538661785629)) (lf 1621361843396968520) (lf 3285391)) (node (node (lf 123705863938193) (lf 6493884492663606050824) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289221) (lf 990888681219424304) (lf 117111747289221) (lf 117111747289221)) (lf 16443416757) (lf 1008911879311720512))) (node (node (node (lf 11208351879) (lf 7084387486198430908456) (lf 11208351879) (lf 11208351879)) (node (lf 12819243183) (lf 107761535320076) (lf 12819243183) (lf 12819243183)) (lf 1008923978503880856) (lf 141304358904001)) (node (node (lf 5570256915) (lf 1080990369439334496) (lf 5570256915) (lf 5570256915)) (node (lf 2023575) (lf 9445453619753585475598) (lf 2023575) (lf 2023575)) (lf 70925010329681) (lf 3522871)) (node (node (lf 990895282853224602) (lf 12013928496) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9298023808194401632412) (lf 720660608143589402) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 139104396091565) (lf 3539327)) (node (node (lf 10773132750418941853700) (lf 8707502788712033533960) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 5436416009) (lf 8707863109667572662340) (lf 5436416009) (lf 5436416009)) (lf 8523849851) (lf 138554572406908))) (node (node (node (lf 7379454317793767399558) (lf 1080980470076440616) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369129474381414440) (lf 8117288045344570212364) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 14698569883) (lf 3318163)) (node (node (lf 1261038684137005078) (lf 806232303356608520) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416524441) (lf 1152999578523009038) (lf 12416524441) (lf 12416524441)) (lf 1859683) (lf 3490121)) (node (node (lf 87421577519247) (lf 98417028759584) (lf 87421577519247) (lf 87421577519247)) (node (lf 9371810785588751483038) (lf 8191345245313766752282) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 17248952557) (lf 954848892573876252)) (node (node (lf 101716705222793) (lf 8117261021547782684680) (lf 101716705222793) (lf 101716705222793)) (lf 14832738445) (lf 68726792364093) (lf 8412471988117571960860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117024659453181980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 8117450172732132589576) (lf 59927477755949) (lf 59927477755949)) (lf 14295916741) (lf 9335178535360133824700)) (node (node (lf 25840603750407) (lf 7084387488397454164012) (lf 25840603750407) (lf 25840603750407)) (node (lf 417827) (lf 8191345237617185357836) (lf 417827) (lf 417827)) (lf 9298167940976811344028) (lf 3326223)) (node (node (lf 837756402579759250) (lf 806241099718197260) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026781) (lf 129753110380576) (lf 35738222026781) (lf 35738222026781)) (lf 1612353544697692198) (lf 3342687)) (node (node (lf 10625756950164884652056) (lf 120958292295760) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197695665) (lf 1153009474127659040) (lf 141300197695665) (lf 141300197695665)) (lf 8121131093) (lf 810742500590780460))) (node (node (node (lf 13221568645) (lf 7084324435803647606824) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877965025420) (lf 6493893502061884063756) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 16711950551) (lf 70927023808577)) (node (node (lf 97316511015049) (lf 1135039060378615872) (lf 97316511015049) (lf 97316511015049)) (node (lf 1515699) (lf 6936669404126758780942) (lf 1515699) (lf 1515699)) (lf 122610245099679) (lf 3440943)) (node (node (lf 88521223397517) (lf 846775145766289422) (lf 88521223397517) (lf 88521223397517)) (node (lf 139100906021045) (lf 122058944790596) (lf 139100906021045) (lf 139100906021045)) (lf 1621361843396739112) (lf 3408249)) (node (node (lf 7084274890716363292816) (lf 8117197971152999383048) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1026937276696404100) (lf 8707854091473201627184) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 974951) (lf 1135012668878323776))) (node (node (node (lf 1122313) (lf 8412580081105698816040) (lf 1122313) (lf 1122313)) (node (lf 12819226767) (lf 129751768203276) (lf 12819226767) (lf 12819226767)) (lf 1117015867118911640) (lf 141304224686273)) (node (node (lf 1677910035) (lf 1117024664285020260) (lf 1677910035) (lf 1677910035)) (node (lf 3825639449) (lf 8191147080333092323342) (lf 3825639449) (lf 3825639449)) (lf 53332555735073) (lf 3350935)) (node (node (lf 1302559) (lf 1466448) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8117360110635189665818) (lf 4362592303) (lf 4362592303)) (lf 1135039063399366828) (lf 702645114417414168)) (node (node (lf 10773348927599370584068) (lf 96766150443016) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 1646729) (lf 1153042459476590672) (lf 1646729) (lf 1646729)) (lf 16980599003) (lf 7379454317788934766616))) (node (node (node (lf 221195) (lf 1080987067146305576) (lf 221195) (lf 221195)) (node (lf 132503030849705) (lf 7231916387398939181068) (lf 132503030849705) (lf 132503030849705)) (lf 68725987057749) (lf 3178761)) (node (node (lf 10268893321) (lf 846775145363636232) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 8707863079980758712334) (lf 1531963) (lf 1531963)) (lf 827491) (lf 3244369)) (node (node (lf 122608365592719) (lf 882803945067020336) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862567473) (lf 9445732849527552720922) (lf 70922862567473) (lf 70922862567473)) (lf 140753663525040) (lf 131951865495580)) (node (node (lf 101166412513416) (lf 6493974564656153624584) (lf 101166412513416) (lf 101166412513416)) (lf 5436465167) (lf 141304224768189) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204359) (lf 8412471989217083588638) (lf 1204359) (lf 1204359)) (node (lf 7315234829) (lf 999873890375827464) (lf 7315234829) (lf 7315234829)) (lf 134705007206597) (lf 17249067259)) (node (node (lf 9961593105864873598986) (lf 1080987067414741036) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466531) (lf 9445732841830971326476) (lf 1466531) (lf 1466531)) (lf 69825498701911) (lf 3162395)) (node (node (lf 981886983952621714) (lf 98415686582284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723570860085) (lf 120958090969136) (lf 68723570860085) (lf 68723570860085)) (lf 6913040425) (lf 3211625)) (node (node (lf 106113677910173) (lf 135805524607056) (lf 106113677910173) (lf 106113677910173)) (node (lf 9445602264933595480224) (lf 8707863089876363362336) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16980582645) (lf 131952939237420))) (node (node (node (lf 1006706695) (lf 1080958479843557416) (lf 1006706695) (lf 1006706695)) (node (lf 11142112670088899641358) (lf 8117206980551277395980) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 16711868569) (lf 70926889394241)) (node (node (lf 97317584773261) (lf 1080989268317077576) (lf 97317584773261) (lf 97317584773261)) (node (lf 2023609) (lf 9445426598155821203470) (lf 2023609) (lf 2023609)) (lf 1008928926708973726) (lf 3260721)) (node (node (lf 121506572230797) (lf 98415820800014) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472885) (lf 14898937936) (lf 139101174472885) (lf 139101174472885)) (lf 68726792478765) (lf 3187075)) (node (node (lf 8265006124671624741008) (lf 78074452492296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14362935430) (lf 8707854098070271393852) (lf 14362935430) (lf 14362935430)) (lf 2023655) (lf 131955623592020))) (node (node (node (lf 9740205152082650513412) (lf 9371810772940340330536) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226767) (lf 693631313797922828) (lf 12819226767) (lf 12819226767)) (lf 6376087579) (lf 9482770506747171700960)) (node (node (lf 10268893331) (lf 1135043461646352504) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 8191201123528620867598) (lf 8120639513) (lf 8120639513)) (lf 15101321437) (lf 3522881)) (node (node (lf 52228882915343) (lf 16577822828) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575583) (lf 8117450182627737239578) (lf 12953575583) (lf 12953575583)) (lf 17114734823) (lf 711654512695427100)) (node (node (lf 1384489) (lf 120955406614536) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 8707863122861712195676) (lf 876635) (lf 876635)) (lf 16846119099) (lf 8264852999531353325596))) (node (node (node (lf 1206988891270258698) (lf 1080989266169593896) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751766673) (lf 8707655913298387664908) (lf 106114751766673) (lf 106114751766673)) (lf 12839492374438441861204) (lf 3326217)) (node (node (lf 12416393353) (lf 135798813491208) (lf 12416393353) (lf 12416393353)) (node (lf 12819341499) (lf 96767358402586) (lf 12819341499) (lf 12819341499)) (lf 958565) (lf 3408215)) (node (node (lf 8191210140627843104910) (lf 1112511165563125808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 96718788228421268288241712) (lf 8191147090228696973344) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 2007267) (lf 864777999537930270)) (node (node (lf 12550791341) (lf 8117288043145546956808) (lf 12550791341) (lf 12550791341)) (lf 1513262256791076936) (lf 141304224719069) (lf 1080958479038251036))))) (node (node (node (node (node (lf 90117) (lf 8265006121918684200988) (lf 90117) (lf 90117)) (node (lf 12483657890) (lf 792708306576998408) (lf 12483657890) (lf 12483657890)) (lf 14430150867) (lf 139104664527069)) (node (node (lf 112711552966797) (lf 9298275998224501112872) (lf 112711552966797) (lf 112711552966797)) (node (lf 8855301943827497320616) (lf 8191237151226128269324) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123709890977949) (lf 3293453)) (node (node (lf 85232590957989897477251082) (lf 806222408020246540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325083) (lf 129752707727386) (lf 12819325083) (lf 12819325083)) (lf 1099008066820260036) (lf 3293533)) (node (node (lf 53328528793629) (lf 107760126132292) (lf 53328528793629) (lf 53328528793629)) (node (lf 141300197744817) (lf 8117450185926272122912) (lf 141300197744817) (lf 141300197744817)) (lf 2056371) (lf 837761899331797032))) (node (node (node (lf 872488965) (lf 1080958479172468766) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 9445723832432693313544) (lf 12684992653) (lf 12684992653)) (lf 1827031) (lf 17114587327)) (node (node (lf 95667176464518) (lf 1080973874214535226) (lf 95667176464518) (lf 95667176464518)) (node (lf 103366442524850) (lf 107761669537806) (lf 103366442524850) (lf 103366442524850)) (lf 105785658228184424664186910) (lf 3277089)) (node (node (lf 33537051025421) (lf 1112511163147206668) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 12617121852) (lf 68723839311925) (lf 68723839311925)) (lf 8120999977) (lf 3260781)) (node (node (lf 88521223381137) (lf 76974940848136) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940559313576148996) (lf 8117450194722365145136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980549813) (lf 131953476108340))) (node (node (node (lf 11208302727) (lf 7379508369780556333096) (lf 11208302727) (lf 11208302727)) (node (lf 97318524477583) (lf 87970325725196) (lf 97318524477583) (lf 97318524477583)) (lf 16711852185) (lf 141304359002305)) (node (node (lf 792721505079378056) (lf 1080989269927690336) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1564823) (lf 8117288046444081840142) (lf 1564823) (lf 1564823)) (lf 53332690051153) (lf 3359031)) (node (node (lf 121508719730829) (lf 12013748250) (lf 121508719730829) (lf 121508719730829)) (node (lf 7084401006900703232156) (lf 129757271130206) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1639378441399468076) (lf 3359103)) (node (node (lf 6778363945) (lf 639585919246123016) (lf 6778363945) (lf 6778363945)) (node (lf 5436416069) (lf 8191345268403510935620) (lf 5436416069) (lf 5436416069)) (lf 141303956283577) (lf 1144037460319125600))) (node (node (node (lf 7379382255801213173892) (lf 9150485872852442087464) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369121227842879528) (lf 6936696424625011425292) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 14967070931) (lf 9482761497348356702400)) (node (node (lf 14429708439) (lf 1112467182413004808) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 9445615749340171108366) (lf 12953526441) (lf 12953526441)) (lf 141302345474209) (lf 3260741)) (node (node (lf 105014166282383) (lf 135800021450778) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819226783) (lf 999883785980477466) (lf 12819226783) (lf 12819226783)) (lf 16108011694) (lf 837755302262030364)) (node (node (lf 3825606697) (lf 6936669400828223897608) (lf 3825606697) (lf 3825606697)) (lf 15906480325) (lf 70926889492541) (lf 7379454319987958022172)))) (node (node (node (node (lf 155655) (lf 1080987066340999196) (lf 155655) (lf 155655)) (node (lf 3288702989) (lf 8117414143935113560072) (lf 3288702989) (lf 3288702989)) (lf 981902380739747986) (lf 9445872513900345131228)) (node (node (lf 918828892453732493) (lf 7084360466799689891884) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855301943827363070096) (lf 999876089399083020) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 139103053717661) (lf 3244303)) (node (node (lf 120409073885339) (lf 806229005090111500) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548349) (lf 10738073632) (lf 1548349) (lf 1548349)) (lf 1099008066820260036) (lf 3277151)) (node (node (lf 53328528777241) (lf 999906881429028932) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557105825) (lf 990879885126402080) (lf 106115557105825) (lf 106115557105825)) (lf 2007157) (lf 1026913083681701928))) (node (node (node (lf 4630618117) (lf 1080987066475216926) (lf 4630618117) (lf 4630618117)) (node (lf 130304812916909) (lf 78074720927756) (lf 130304812916909) (lf 130304812916909)) (lf 16711868629) (lf 70927023841377)) (node (node (lf 88520417992845) (lf 9298167925027583557696) (lf 88520417992845) (lf 88520417992845)) (node (lf 466967) (lf 129751902421006) (lf 466967) (lf 466967)) (lf 123710025195679) (lf 3227941)) (node (node (lf 51129505521677) (lf 806229005224329230) (lf 51129505521677) (lf 51129505521677)) (node (lf 95509714830349899919622172) (lf 140750105870396) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1621361843396968488) (lf 3391859)) (node (node (lf 123708011454621) (lf 6936606350433440595976) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964864197) (lf 999895880608383024) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9298276040562678857908) (lf 1026926277821235264))) (node (node (node (lf 1171591) (lf 1080966176425066536) (lf 1171591) (lf 1171591)) (node (lf 11879702671) (lf 9395896332) (lf 11879702671) (lf 11879702671)) (lf 1117015867253227672) (lf 141304224751857)) (node (node (lf 10403111059) (lf 1117024664016584800) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 7231916388498450808846) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 53332689952801) (lf 3391803)) (node (node (lf 8117414157133615939724) (lf 16577331248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9298023808193998979228) (lf 8707583863400931000346) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 132507057627309) (lf 16107307019)) (node (node (lf 10773348927599370633250) (lf 9445372551661757775880) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 1477224663142137864) (lf 9445732872617296904260) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 8389615675) (lf 139654084034686))) (node (node (node (lf 7379454317793767399556) (lf 9298113868637915480104) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318524526761) (lf 8191075021639542636556) (lf 97318524526761) (lf 97318524526761)) (lf 16846119067) (lf 3514795)) (node (node (lf 10330428900450345598984) (lf 1112477078017802248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 8191345238716696985614) (lf 16711622825) (lf 16711622825)) (lf 15504023779) (lf 3195211)) (node (node (lf 105014032031887) (lf 87968916832288) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 8707854079378573721626) (lf 1581121) (lf 1581121)) (lf 16175177905) (lf 1008892088102420508)) (node (node (lf 828759099802173576) (lf 8191047997842755108872) (lf 828759099802173576) (lf 828759099802173576)) (lf 15906480269) (lf 114852675792889672658288700) (lf 1080956280014962716)))) (node (node (node (node (lf 1106053) (lf 1135039057962696732) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 8191237149027105013768) (lf 59926672416781) (lf 59926672416781)) (lf 14832804037) (lf 9445872510601273245884)) (node (node (lf 9961448981879698046982) (lf 9297996777246626889772) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 417811) (lf 8707854071681992327180) (lf 417811) (lf 417811)) (lf 9298167940976811278492) (lf 3408153)) (node (node (lf 981871590655615122) (lf 846775145632071692) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311931) (lf 103365904662576) (lf 68723839311931) (lf 68723839311931)) (lf 1892579) (lf 3514795)) (node (node (lf 10625756967207516225564) (lf 135804450734160) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197695649) (lf 8191345248612301635616) (lf 141300197695649) (lf 141300197695649)) (lf 8121131061) (lf 864785696119324716))) (node (node (node (lf 13221601413) (lf 7379472340983537303592) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 6936615359831718608908) (lf 1433647) (lf 1433647)) (lf 15101255833) (lf 70927023611969)) (node (node (lf 97317584773263) (lf 1144046259633373248) (lf 97317584773263) (lf 97317584773263)) (node (lf 1564857) (lf 7231817309306648477710) (lf 1564857) (lf 1564857)) (lf 140202699612319) (lf 3178801)) (node (node (lf 103914654638235) (lf 882783596854009870) (lf 103914654638235) (lf 103914654638235)) (node (lf 103916399599773) (lf 129755526299716) (lf 103916399599773) (lf 103916399599773)) (lf 1621361843262521384) (lf 3424633)) (node (node (lf 8264866511433774596240) (lf 8190984947447971807240) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026937276964839556) (lf 8707863098672456384560) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 974935) (lf 1144019868133081152))) (node (node (node (lf 40134926082057) (lf 1080969474959999016) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564847) (lf 140746884644876) (lf 1564847) (lf 1564847)) (lf 1794139) (lf 141303956250849)) (node (node (lf 2080579607) (lf 1135039062794535012) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 8707655914397899292686) (lf 8120639541) (lf 8120639541)) (lf 70925010313249) (lf 3375425)) (node (node (lf 18144022454287) (lf 2023504) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592287) (lf 8191147086930162090010) (lf 4362592287) (lf 4362592287)) (lf 1080994217999302828) (lf 864774701003046936)) (node (node (lf 10773348927599370633220) (lf 103363220307976) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 13490495625) (lf 1062971565098647632) (lf 13490495625) (lf 13490495625)) (lf 16980598971) (lf 1080958478769815576))) (node (node (node (lf 1155085) (lf 9150593959243499175976) (lf 1155085) (lf 1155085)) (node (lf 106114751766697) (lf 792710505600253964) (lf 106114751766697) (lf 106114751766697)) (lf 53332555767837) (lf 3211529)) (node (node (lf 101715631349897) (lf 1112492471180820488) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638710399003) (lf 9445732842930482954254) (lf 34638710399003) (lf 34638710399003)) (lf 7852630117) (lf 3260753)) (node (node (lf 7010483411371519295630) (lf 1112496871911751728) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862567457) (lf 7231916398394055458848) (lf 70922862567457) (lf 70922862567457)) (lf 1007733) (lf 1116978479159509020)) (node (node (lf 828759099802173576) (lf 6936696422425988169736) (lf 828759099802173576) (lf 828759099802173576)) (lf 6375989263) (lf 139105067180221) (lf 6862963500321660567580)))) (node (node (node (node (lf 1335431) (lf 1080956280149180446) (lf 1335431) (lf 1335431)) (node (lf 59927477723149) (lf 1062924286098538504) (lf 59927477723149) (lf 59927477723149)) (lf 1098999269653364932) (lf 141304358985951)) (node (node (lf 87420906365063) (lf 1080989266438029356) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466515) (lf 84671925010446) (lf 1466515) (lf 1466515)) (lf 53332690001951) (lf 3195163)) (node (node (lf 1286173) (lf 135799081926668) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 122057602613296) (lf 33539064438813) (lf 33539064438813)) (lf 8121016393) (lf 3228009)) (node (node (lf 88521357598865) (lf 999920069864292403) (lf 88521357598865) (lf 88521357598865)) (node (lf 9445602264933327044768) (lf 9445732852826087604256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 16712114405) (lf 1116987275252531244))) (node (node (node (lf 1543577607) (lf 9297933724652820332584) (lf 1543577607) (lf 1543577607)) (node (lf 1360121175480778766) (lf 8190993956846249820172) (lf 1360121175480778766) (lf 1360121175480778766)) (lf 15101239497) (lf 70926620958785)) (node (node (lf 97317584773257) (lf 9150611991234194735176) (lf 97317584773257) (lf 97317584773257)) (node (lf 1564851) (lf 6493974567954688507918) (lf 1564851) (lf 1564851)) (lf 1144037465621479582) (lf 3309873)) (node (node (lf 121508719730843) (lf 999897533097164814) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557073053) (lf 15838576720) (lf 106115557073053) (lf 106115557073053)) (lf 1639378441399517284) (lf 3219847)) (node (node (lf 8265006124671490523280) (lf 5903597689503081414664) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15436677254) (lf 990899676335702084) (lf 15436677254) (lf 15436677254)) (lf 2023639) (lf 1026943870007279712))) (node (node (node (lf 9740205152083657170950) (lf 8265042157312772997160) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1450033) (lf 8117261023746805940236) (lf 1450033) (lf 1450033)) (lf 14967087323) (lf 9482770506747171700928)) (node (node (lf 10671562903) (lf 1144050660901109880) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 882783597659455502) (lf 12953526453) (lf 12953526453)) (lf 17248821471) (lf 3547567)) (node (node (lf 88521357615247) (lf 792718200235491354) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114341567) (lf 8191237158922709663770) (lf 17114341567) (lf 17114341567)) (lf 16175128751) (lf 756690508969213980)) (node (node (lf 3288670247) (lf 122054918258696) (lf 3288670247) (lf 3288670247)) (node (lf 12175328519692063621130) (lf 9445732885811436437596) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1144052860663316666) (lf 8412426952121298173980))) (node (node (node (lf 9887652997285959254020) (lf 1080990365681238056) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751733905) (lf 7231970430594467725324) (lf 106114751733905) (lf 106114751733905)) (lf 12839366271999406669852) (lf 3178765)) (node (node (lf 828750302635278472) (lf 990890333439754248) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138001528627387) (lf 107762474844186) (lf 138001528627387) (lf 138001528627387)) (lf 827461) (lf 3178845)) (node (node (lf 8191210140627843072142) (lf 1112518862144634928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788228421268288241696) (lf 7231970441589584003104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2007251) (lf 1026907586123563038)) (node (node (lf 12550774947) (lf 8191075019440519381000) (lf 12550774947) (lf 12550774947)) (lf 184723389923400) (lf 141304224719037) (lf 1080959578549895196))))) (node (node (node (node (node (lf 155653) (lf 8412580074508629049372) (lf 155653) (lf 155653)) (node (lf 12483674274) (lf 8117360100739585015816) (lf 12483674274) (lf 12483674274)) (lf 14698586323) (lf 139104664527037)) (node (node (lf 774704907479523460) (lf 9372062974519473537064) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8855234388183685070992) (lf 8707745985290935238668) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 139103053766869) (lf 3326221)) (node (node (lf 85232590957989897410068490) (lf 1112467182681440268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16845889723) (lf 96767761055776) (lf 16845889723) (lf 16845889723)) (lf 134156258156770) (lf 3342685)) (node (node (lf 35736342749209) (lf 135802840023108) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 8191237162221244547104) (lf 141300197744801) (lf 141300197744801)) (lf 1859795) (lf 864783497096069160))) (node (node (node (lf 73733) (lf 9150359766565317345310) (lf 73733) (lf 73733)) (node (lf 15906349229) (lf 8707863076682223829000) (lf 15906349229) (lf 15906349229)) (lf 1761431) (lf 9445881521099733975230)) (node (node (lf 95668115996815) (lf 1080989267377553466) (lf 95668115996815) (lf 95668115996815)) (node (lf 1098981675520925874) (lf 9530114062) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 105785658228184424664121374) (lf 3326241)) (node (node (lf 51129237069837) (lf 1153019920293822476) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221912093) (lf 120958896275516) (lf 35738221912093) (lf 35738221912093)) (lf 6778593321) (lf 3309933)) (node (node (lf 106113677893785) (lf 5682227753418909384712) (lf 106113677893785) (lf 106113677893785)) (node (lf 11953940565910645915652) (lf 8191237171017337569328) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16443547861) (lf 864793392700719162))) (node (node (node (lf 1122439) (lf 8264952085320225423400) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 96766418878476) (lf 11879702695) (lf 11879702695)) (lf 16711753881) (lf 141304358969537)) (node (node (lf 792721505079361672) (lf 9150612004428334268512) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 2023615) (lf 8191075022739054264334) (lf 2023615) (lf 2023615)) (lf 70925010329693) (lf 3408183)) (node (node (lf 846764701413228684) (lf 16577151002) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9298023808194401697964) (lf 140753327095916) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 132507057823917) (lf 3383707)) (node (node (lf 6778429481) (lf 8117206978352254140424) (lf 6778429481) (lf 6778429481)) (node (lf 44535120437257) (lf 8707854102468317904964) (lf 44535120437257) (lf 44535120437257)) (lf 16712114361) (lf 131956697333860))) (node (node (node (lf 7379454313395251101828) (lf 9298059825442386935848) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369129474381430828) (lf 7231844329804901122060) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 16846151899) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 12013600776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526425) (lf 990869989521752078) (lf 12953526425) (lf 12953526425)) (lf 17248821409) (lf 3293509)) (node (node (lf 122606352326799) (lf 1112496870838009888) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325167) (lf 1062934181703188506) (lf 17114325167) (lf 17114325167)) (lf 17047617710) (lf 864776900026302492)) (node (node (lf 3288670217) (lf 7231817306008113594376) (lf 3288670217) (lf 3288670217)) (lf 13758931085) (lf 70926889361469) (lf 7822176177757792567324)))) (node (node (node (node (lf 286727) (lf 9298167905236374257692) (lf 286727) (lf 286727)) (node (lf 7315267629) (lf 8191201120230085984264) (lf 7315267629) (lf 7315267629)) (lf 1744981) (lf 9445872513900345000124)) (node (node (lf 918828892453707908) (lf 1080962878158569516) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 434227) (lf 1062926485121794060) (lf 434227) (lf 434227)) (lf 9298167940976811344076) (lf 3260687)) (node (node (lf 102815008776339) (lf 806232303625043980) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 120957017227296) (lf 35738222026805) (lf 35738222026805)) (lf 134156258156740) (lf 3293535)) (node (node (lf 53330676293661) (lf 999906877402497092) (lf 53330676293661) (lf 53330676293661)) (node (lf 141300197728433) (lf 999887084515360800) (lf 141300197728433) (lf 141300197728433)) (lf 8389599349) (lf 131952670801960))) (node (node (node (lf 565253) (lf 1080989265498505246) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 5682236762817187397644) (lf 130304007577741) (lf 130304007577741)) (lf 14430150809) (lf 70927023841345)) (node (node (lf 97316511015053) (lf 1080989267780206656) (lf 97316511015053) (lf 97316511015053)) (node (lf 516119) (lf 140747018862606) (lf 516119) (lf 516119)) (lf 140202833862815) (lf 3309861)) (node (node (lf 51131384602653) (lf 806241099852414990) (lf 51131384602653) (lf 51131384602653)) (node (lf 106115557187757) (lf 13153992772) (lf 106115557187757) (lf 106115557187757)) (lf 1621351947657871400) (lf 3252619)) (node (node (lf 106113677861009) (lf 7231754255613330292744) (lf 106113677861009) (lf 106113677861009)) (node (lf 954875284611965060) (lf 1062946276331094064) (lf 954875284611965060) (lf 954875284611965060)) (lf 991351) (lf 131954281414720))) (node (node (node (lf 1237127) (lf 7379562412976084877352) (lf 1237127) (lf 1237127)) (node (lf 11745419407) (lf 120955675049996) (lf 11745419407) (lf 11745419407)) (lf 1117010369560772760) (lf 141304224751809)) (node (node (lf 14161240211) (lf 1135039062526099552) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 792711605111881742) (lf 1515577) (lf 1515577)) (lf 70925010329633) (lf 3522875)) (node (node (lf 990895282651873420) (lf 16577429564) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 7231916395095520575514) (lf 1564735) (lf 1564735)) (lf 139104127590573) (lf 16107307075)) (node (node (lf 10773348923201055637508) (lf 84671522357256) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 1646789) (lf 999920069864292432) (lf 1646789) (lf 1646789)) (lf 8523833403) (lf 1144050654458658936))) (node (node (node (lf 106507) (lf 1080981569588084776) (lf 106507) (lf 106507)) (node (lf 106114751783081) (lf 8707583855704349605900) (lf 106114751783081) (lf 106114751783081)) (lf 9224371956933029675162) (lf 3547567)) (node (node (lf 88520954929289) (lf 806241099449761800) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622809) (lf 8707854072781503954958) (lf 16711622809) (lf 16711622809)) (lf 126459139874978) (lf 3178833)) (node (node (lf 122606218076303) (lf 846775148047990832) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356162593) (lf 9445723842328297963546) (lf 35738356162593) (lf 35738356162593)) (lf 17248952497) (lf 1026906486611935260)) (node (node (lf 101166882300070) (lf 8707556831907562078216) (lf 101166882300070) (lf 101166882300070)) (lf 1062970472097415308) (lf 141304224768237) (lf 9297915703657241051164)))) (node (node (node (node (lf 1204357) (lf 6346436652957855711262) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 9445615746041636225032) (lf 4094009357) (lf 4094009357)) (lf 16443482325) (lf 2089087)) (node (node (lf 9961593097067773902854) (lf 9298023798844391161900) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482931) (lf 9445723834631716569100) (lf 1482931) (lf 1482931)) (lf 9298167940976408625308) (lf 3424537)) (node (node (lf 981886983952629915) (lf 1112492471449255948) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 33539064504365) (lf 107763951239216) (lf 33539064504365) (lf 33539064504365)) (lf 1892519) (lf 3539297)) (node (node (lf 10625756967207516225560) (lf 122057803939920) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 141300197630113) (lf 8707854082677108604960) (lf 141300197630113) (lf 141300197630113)) (lf 8389566517) (lf 1026915282704957484))) (node (node (node (lf 107761535877253) (lf 8264916056523206393896) (lf 107761535877253) (lf 107761535877253)) (node (lf 26941189316623) (lf 7231763265011608305676) (lf 26941189316623) (lf 26941189316623)) (lf 16711868617) (lf 70926889590881)) (node (node (lf 88520417976457) (lf 1080987069293789256) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515687) (lf 693632413309550606) (lf 1515687) (lf 1515687)) (lf 140202699579551) (lf 3211569)) (node (node (lf 121506840682651) (lf 882803942785318926) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100906021037) (lf 140750642741316) (lf 139100906021037) (lf 139100906021037)) (lf 1941613) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 8707493781512778776584) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503909065) (lf 9445732861622180626480) (lf 15503909065) (lf 15503909065)) (lf 2040055) (lf 1008916277358231624))) (node (node (node (lf 9740061028098481635332) (lf 9150449844055423057960) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1433743) (lf 6493947545257412608012) (lf 1433743) (lf 1433743)) (lf 6376104027) (lf 141303956250817)) (node (node (lf 1677910023) (lf 1144046262049292388) (lf 1677910023) (lf 1677910023)) (node (lf 4362543129) (lf 7231970431693979353102) (lf 4362543129) (lf 4362543129)) (lf 70925010214945) (lf 3408193)) (node (node (lf 52229017165851) (lf 14899634270) (lf 52229017165851) (lf 52229017165851)) (node (lf 8523341883) (lf 7231970438291049119770) (lf 8523341883) (lf 8523341883)) (lf 1135039063399170220) (lf 1008889889079164952)) (node (node (lf 11745435815) (lf 107761266884616) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 1153043558988234832) (lf 745551) (lf 745551)) (lf 17114816731) (lf 1080987066072563736))) (node (node (node (lf 1206980094170578948) (lf 9298167911833444024360) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 97318390276241) (lf 8117360102938608271372) (lf 97318390276241) (lf 97318390276241)) (lf 68725987057693) (lf 3227913)) (node (node (lf 10805780617) (lf 882803942382665736) (lf 10805780617) (lf 10805780617)) (node (lf 67624059232283) (lf 9445795893325266255886) (lf 67624059232283) (lf 67624059232283)) (lf 7315693637) (lf 3293521)) (node (node (lf 8191075032088930599054) (lf 98418102501424) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35737953509409) (lf 792721500716531744) (lf 35737953509409) (lf 35737953509409)) (lf 111830139851395718072385586) (lf 1134992877669023772)) (node (node (lf 101166882300040) (lf 7231844327605877866504) (lf 101166882300040) (lf 101166882300040)) (lf 53331750412361) (lf 139105067049149) (lf 7084324429206577840156)))) (node (node (node (node (lf 1335443) (lf 7084324430306089467934) (lf 1335443) (lf 1335443)) (node (lf 12685025453) (lf 1152996279988125704) (lf 12685025453) (lf 12685025453)) (lf 1761367) (lf 17249067231)) (node (node (lf 96217938927759) (lf 1117024660526923820) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 87970459942926) (lf 1482805) (lf 1482805)) (lf 69825498701855) (lf 3277083)) (node (node (lf 18143888236557) (lf 990890333708189708) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 129754184122416) (lf 68723570860061) (lf 68723570860061)) (lf 8121016361) (lf 3309929)) (node (node (lf 106113677910169) (lf 999920071542030428) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602263833815416992) (lf 7231970450385677025328) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16712114357) (lf 1135001673762045996))) (node (node (node (lf 2617319431) (lf 7379481348182792060968) (lf 2617319431) (lf 2617319431)) (node (lf 12819243183) (lf 8707502790911056789516) (lf 12819243183) (lf 12819243183)) (lf 15101239449) (lf 141304359002361)) (node (node (lf 720655664502898824) (lf 1080990367828721736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466535) (lf 6936696425724523053070) (lf 1466535) (lf 1466535)) (lf 1144037465621446814) (lf 3326257)) (node (node (lf 103914654638221) (lf 1112511163281424398) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100905971885) (lf 17180917840) (lf 139100905971885) (lf 139100905971885)) (lf 1639370194860933164) (lf 3391869)) (node (node (lf 1335331) (lf 6493893499862860808200) (lf 1335331) (lf 1335331)) (node (lf 126458200129670) (lf 999906875724660804) (lf 126458200129670) (lf 126458200129670)) (lf 2039929) (lf 131956428898400))) (node (node (node (lf 9740205152083657170948) (lf 8412616109902717845544) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 35737416622125) (lf 8191048000041778364428) (lf 35737416622125) (lf 35737416622125)) (lf 14832853203) (lf 9482770506747171569856)) (node (node (lf 10268893319) (lf 1144052859924365436) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 8117450176030667472910) (lf 12416622761) (lf 12416622761)) (lf 15101321377) (lf 3178821)) (node (node (lf 105014166282395) (lf 792718204798894106) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325103) (lf 8707745992987516633114) (lf 12819325103) (lf 12819325103)) (lf 17114734767) (lf 774704907478728732)) (node (node (lf 3288670217) (lf 129751499767816) (lf 3288670217) (lf 3288670217)) (node (lf 1794253) (lf 9445795936206219739228) (lf 1794253) (lf 1794253)) (lf 2072701) (lf 6346436651858344083484))) (node (node (node (lf 95117487743109) (lf 1117024660258488360) (lf 95117487743109) (lf 95117487743109)) (node (lf 132504104607913) (lf 8117414146134136815628) (lf 132504104607913) (lf 132504104607913)) (lf 12839492374438441861148) (lf 3195149)) (node (node (lf 32437673631771) (lf 999897532694511624) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 10335420442) (lf 12685107355) (lf 12685107355)) (lf 7315693637) (lf 3195229)) (node (node (lf 8191210140077751713934) (lf 882808893070671932) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691421857) (lf 8117414157129253093408) (lf 106115691421857) (lf 106115691421857)) (lf 2007219) (lf 131951999713310)) (node (node (lf 102266259734690) (lf 8707583853505326350344) (lf 102266259734690) (lf 102266259734690)) (lf 184724396580942) (lf 141304224653533) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 286725) (lf 1080969474154692636) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 8191147077034557440008) (lf 1417261) (lf 1417261)) (lf 14698602707) (lf 139104664395965)) (node (node (lf 918820095555379332) (lf 9372080988917983051816) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8855301943827497320592) (lf 9445615748240659480588) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 121510733455517) (lf 3162383)) (node (node (lf 102815008792731) (lf 12013633548) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856923) (lf 103364830920736) (lf 16845856923) (lf 16845856923)) (lf 129757741859012) (lf 3162463)) (node (node (lf 53330676293663) (lf 1112510067393658948) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171361) (lf 8707745996286051516448) (lf 106115557171361) (lf 106115557171361)) (lf 1859763) (lf 900812294115098664))) (node (node (node (lf 4630585349) (lf 8412580075608140677150) (lf 4630585349) (lf 4630585349)) (node (lf 15906218125) (lf 9445732839631948070920) (lf 15906218125) (lf 15906218125)) (lf 15101255893) (lf 2105473)) (node (node (lf 95668115988614) (lf 8412724209487914467392) (lf 95668115988614) (lf 95668115988614)) (node (lf 134152768102578) (lf 120955809267726) (lf 134152768102578) (lf 134152768102578)) (lf 105785658228184424395685918) (lf 3178789)) (node (node (lf 51131384569883) (lf 1153057303689166860) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311901) (lf 122058407919676) (lf 68723839311901) (lf 68723839311901)) (lf 8120770601) (lf 3342701)) (node (node (lf 106113677893777) (lf 5903588682303826657288) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 8707746005082144538672) (lf 125908377215173) (lf 125908377215173)) (lf 16443547829) (lf 131953878761530))) (node (node (node (lf 10134610055) (lf 1080962877890134056) (lf 10134610055) (lf 10134610055)) (node (lf 105015240155279) (lf 103363488743436) (lf 105015240155279) (lf 105015240155279)) (lf 1117015867253227720) (lf 141304358904033)) (node (node (lf 1812127763) (lf 9371972933313251541088) (lf 1812127763) (lf 1812127763)) (node (lf 1368215) (lf 8707583856803861233678) (lf 1368215) (lf 1368215)) (lf 53332690051105) (lf 3424567)) (node (node (lf 990879889489084556) (lf 12013797408) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9298023808194401697948) (lf 7231844337501482516506) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 139104396091597) (lf 3408255)) (node (node (lf 6778429485) (lf 8190993954647226564616) (lf 6778429485) (lf 6778429485)) (node (lf 4899512329) (lf 9445723865418042146884) (lf 4899512329) (lf 4899512329)) (lf 17249018041) (lf 136355549151352))) (node (node (node (lf 7379454317793297612932) (lf 8265096200508301541416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369129474381430824) (lf 720652911562194956) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 14967070875) (lf 3252619)) (node (node (lf 1253401) (lf 806229004821676040) (lf 1253401) (lf 1253401)) (node (lf 16711688377) (lf 999877188910710798) (lf 16711688377) (lf 16711688377)) (lf 1153045214564941984) (lf 3342661)) (node (node (lf 122608365609119) (lf 87966299349024) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 1153006175592775706) (lf 17114325151) (lf 17114325151)) (lf 17047535790) (lf 900805697045331996)) (node (node (lf 97318121824393) (lf 693629114774667272) (lf 97318121824393) (lf 97318121824393)) (lf 15906611405) (lf 68727329366109) (lf 8264898035527627112476)))) (node (node (node (node (lf 286739) (lf 1080989265364287516) (lf 286739) (lf 286739)) (node (lf 33538393350157) (lf 882780299124572168) (lf 33538393350157) (lf 33538393350157)) (lf 14832804051) (lf 9445872513899808129212)) (node (node (lf 1171471) (lf 9297969755648862617644) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 1152998479011381260) (lf 483379) (lf 483379)) (lf 8265136760400524181660) (lf 3293455)) (node (node (lf 120409073901723) (lf 1112477078286237708) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738222026797) (lf 122056528871456) (lf 35738222026797) (lf 35738222026797)) (lf 1892455) (lf 3318163)) (node (node (lf 53330676293657) (lf 1112511166905303108) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197728417) (lf 1062937480238071840) (lf 141300197728417) (lf 141300197728417)) (lf 8121131109) (lf 1134999474738790440))) (node (node (node (lf 9463472261) (lf 9150611968144450551838) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 5903597691702104670220) (lf 130304812884109) (lf 130304812884109)) (lf 15101255881) (lf 70927023808609)) (node (node (lf 88520417992841) (lf 1117024661869101120) (lf 88520417992841) (lf 88520417992841)) (node (lf 93696104730989123072213014) (lf 6493947546356924235790) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699612375) (lf 3326245)) (node (node (lf 51131384569869) (lf 1112485874513608718) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187741) (lf 120959433146436) (lf 106115557187741) (lf 106115557187741)) (lf 13282196221107966115880) (lf 3375481)) (node (node (lf 123708011454609) (lf 630578719991365640) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026932878649892996) (lf 8191345257408394657840) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1040503) (lf 1116998270368809024))) (node (node (node (lf 1368199) (lf 8265006128515753967656) (lf 1368199) (lf 1368199)) (node (lf 1433767) (lf 122055186694156) (lf 1433767) (lf 1433767)) (lf 1117015867253129368) (lf 141304224686305)) (node (node (lf 945853788618670227) (lf 9372063005305799114848) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825639465) (lf 8117360104038119899150) (lf 3825639465) (lf 3825639465)) (lf 70925010313297) (lf 3309885)) (node (node (lf 990895282853224588) (lf 13154803780) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4362592315) (lf 792718202181648410) (lf 4362592315) (lf 4362592315)) (lf 1135039063399366860) (lf 774706001822973982)) (node (node (lf 10773348927599102148612) (lf 87970057289736) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 13490495625) (lf 1062970465587003472) (lf 13490495625) (lf 13490495625)) (lf 17114833147) (lf 6346391613663047041048))) (node (node (node (lf 122891) (lf 8412724196293774934056) (lf 122891) (lf 122891)) (node (lf 97318524493969) (lf 9445453618654073847820) (lf 97318524493969) (lf 97318524493969)) (lf 1810525) (lf 3383707)) (node (node (lf 10805780631) (lf 1112485874110955528) (lf 10805780631) (lf 10805780631)) (node (lf 9150449853405299277976) (lf 9445723835731228196878) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1876069) (lf 3211601)) (node (node (lf 122606218043535) (lf 1112492473865175088) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738221944865) (lf 8707863086577828479002) (lf 35738221944865) (lf 35738221944865)) (lf 141303419347121) (lf 1035913685866692636)) (node (node (lf 96768366002312) (lf 9445426594857286320136) (lf 96768366002312) (lf 96768366002312)) (lf 6376005711) (lf 141304224768221) (lf 9371702679952213475356)))) (node (node (node (node (lf 1335429) (lf 7084306415907579953182) (lf 1335429) (lf 1335429)) (node (lf 7315365933) (lf 990866690986868744) (lf 7315365933) (lf 7315365933)) (lf 16443416773) (lf 14093889002893577470014)) (node (node (lf 9961593105863866925062) (lf 1080973873275011116) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1532083) (lf 8707863078881247084556) (lf 1532083) (lf 1532083)) (lf 1826911) (lf 3490073)) (node (node (lf 981886983818403986) (lf 882803942651101196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33539064504349) (lf 11811815472) (lf 33539064504349) (lf 33539064504349)) (lf 8121016421) (lf 3539303)) (node (node (lf 88521357631633) (lf 129754385449040) (lf 88521357631633) (lf 88521357631633)) (node (lf 7121298999747529801888) (lf 9445723845626832846880) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852564533) (lf 1035922481959714860))) (node (node (node (lf 1105927) (lf 8412490009113151242280) (lf 1105927) (lf 1105927)) (node (lf 34637904994319) (lf 639588118269378572) (lf 34637904994319) (lf 34637904994319)) (lf 14430052505) (lf 70926889590849)) (node (node (lf 97316510998665) (lf 8486529204579442917448) (lf 97316510998665) (lf 97316510998665)) (node (lf 1515671) (lf 8191048001141289992206) (lf 1515671) (lf 1515671)) (lf 1144037465621479638) (lf 3244337)) (node (node (lf 103914386186381) (lf 882783600276701198) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100906021021) (lf 14764703824) (lf 139100906021021) (lf 139100906021021)) (lf 68726792478821) (lf 3506553)) (node (node (lf 8265006124671624773776) (lf 9445363544462503018504) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15436792008) (lf 8117450201319434911804) (lf 15436792008) (lf 15436792008)) (lf 2089207) (lf 131954818285640))) (node (node (node (lf 9740205143286557491204) (lf 9298023796645367906344) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419407) (lf 7231817308207136849932) (lf 11745419407) (lf 11745419407)) (lf 6241869851) (lf 141303419248833)) (node (node (lf 5838675991) (lf 1117024664419237990) (lf 5838675991) (lf 5838675991)) (node (lf 8120705081) (lf 8117414147233648443406) (lf 8120705081) (lf 8120705081)) (lf 12987084341976316379168) (lf 3440961)) (node (node (lf 52229017165839) (lf 15839158380) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953575611) (lf 882790194729222170) (lf 12953575611) (lf 12953575611)) (lf 1135037413527748780) (lf 131951597060120)) (node (node (lf 15503532199) (lf 9127460872) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 1153051255569743952) (lf 876623) (lf 876623)) (lf 17114816699) (lf 1080989265095852056))) (node (node (node (lf 1206988890263601156) (lf 9371954888128416448552) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132503030833321) (lf 8191147079233580695564) (lf 132503030833321) (lf 132503030833321)) (lf 68725718556701) (lf 3293449)) (node (node (lf 12416458905) (lf 98415418146824) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 87971265249306) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 893029) (lf 3342673)) (node (node (lf 8191210140627843104918) (lf 135801497845808) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862469153) (lf 8117360113933724549152) (lf 70922862469153) (lf 70922862469153)) (lf 2056437) (lf 1144000076923781148)) (node (node (lf 11745468579) (lf 720650712538939400) (lf 11745468579) (lf 11745468579)) (lf 1513262256791076936) (lf 141304224719085) (lf 7379472334386467536924)))) (node (node (node (node (lf 89070240841860) (lf 7822194193255813709854) (lf 89070240841860) (lf 89070240841860)) (node (lf 11879686285) (lf 8191345235418162102280) (lf 11879686285) (lf 11879686285)) (lf 1540295949585891350) (lf 17249067199)) (node (node (lf 783713206245908614) (lf 7084387492795500675124) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7852236853) (lf 96766553096206) (lf 7852236853) (lf 7852236853)) (lf 105785658228184424664186958) (lf 3178785)) (node (node (lf 33537319477275) (lf 1112510063635562508) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738221977645) (lf 140749300564016) (lf 35738221977645) (lf 35738221977645)) (lf 6912811049) (lf 3195245)) (node (node (lf 106113677910161) (lf 1112518865231642718) (lf 106113677910161) (lf 106113677910161)) (node (lf 565315) (lf 8707709976285125509168) (lf 565315) (lf 565315)) (lf 16980549861) (lf 837765197866680366))) (node (node (node (lf 9597689991) (lf 8264925063722461151272) (lf 9597689991) (lf 9597689991)) (node (lf 11879702671) (lf 9445372553860781031436) (lf 11879702671) (lf 11879702671)) (lf 16711852233) (lf 141304359002353)) (node (node (lf 792713258540826760) (lf 9150620998433449492552) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1466519) (lf 7231844330904412749838) (lf 1466519) (lf 1466519)) (lf 1144036915530088606) (lf 3391797)) (node (node (lf 121506840682637) (lf 1062947927880466446) (lf 121506840682637) (lf 121506840682637)) (node (lf 139100905971869) (lf 122060555403356) (lf 139100905971869) (lf 139100905971869)) (lf 1639378441399517228) (lf 3416479)) (node (node (lf 1368227) (lf 6936615357632695353352) (lf 1368227) (lf 1368227)) (node (lf 15436791942) (lf 1062957271447371844) (lf 15436791942) (lf 15436791942)) (lf 13872528070710259515448) (lf 1117015862554853472))) (node (node (node (lf 92918464454789) (lf 8486403086197690269736) (lf 92918464454789) (lf 92918464454789)) (node (lf 35737416622121) (lf 8707556834106585333772) (lf 35737416622121) (lf 35737416622121)) (lf 16846135515) (lf 9482770506746634698944)) (node (node (lf 10671546515) (lf 806221308240166920) (lf 10671546515) (lf 10671546515)) (node (lf 12416622745) (lf 8191237152325639897102) (lf 12416622745) (lf 12416622745)) (lf 17248821469) (lf 3195205)) (node (node (lf 122606352326811) (lf 846775146571595802) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325087) (lf 9445615755937240875034) (lf 12819325087) (lf 12819325087)) (lf 17114652847) (lf 783712106733486108)) (node (node (lf 401449) (lf 140746616209416) (lf 401449) (lf 401449)) (node (lf 1786060) (lf 9445795937305731367006) (lf 1786060) (lf 1786060)) (lf 68727731888189) (lf 6862945485923151052828))) (node (node (node (lf 95118293082253) (lf 1135039058768003112) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607889) (lf 882782498147827724) (lf 132504104607889) (lf 132504104607889)) (lf 12839492372788973043740) (lf 3244301)) (node (node (lf 85231410240267290920763402) (lf 1062947927477813256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16845873339) (lf 120956614574106) (lf 16845873339) (lf 16845873339)) (lf 130307497681093) (lf 3244381)) (node (node (lf 1318945) (lf 1062952878165819452) (lf 1318945) (lf 1318945)) (node (lf 141300197744829) (lf 8707709967489032486944) (lf 141300197744829) (lf 141300197744829)) (lf 2023651) (lf 774711504548495400)) (node (node (lf 11678351522) (lf 9445453616455050592264) (lf 11678351522) (lf 11678351522)) (lf 184724396580936) (lf 141304224653501) (lf 7084360458003596869660))))))
set_option maxRecDepth 524288 in
private def p26614 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fee5fd871e9967070410245798af216043084cb18c3a1592657c5990c2132b622d83de994f04c465380869957131423e4ca9990206e2653c3dd0225329600d82049947005408b4ca1881a11fa342c6d10d09327e209848e8d471ca43514c9d8462080237ec73b0df9326e391870108f912ee26d84ba9933029c64bc03f0189325601f80a90141324e096847c99230f241ff4c8f807e02bc0504c8d88ce044a645c3e9015604fc0434c7d804601da637c269166b1aec37a472587ae1c9255cc5bb0b6e12da4c7c02709f6078438ec71d07451a6603a867b0cfa1ce439d86990ce60404005805887532ae41f0898f07e22a9c1d48ab91317012c63443a995720f844c783a913160fbc1fa83f117b62bac26a804b079a2e4c5da8571175e1edc0578c89143d2ae61f783f11572135459a8b30976b02cc6024b3589822c241ee8423097205945514ab987522cd24c7c3a913160fbc1fa83f108de133c2688ab918de263a55cc4c11572012c5da8b9b18d30f346164bb58096130463483cd077631f405980af176a15c45138c8983ca07bc4304c6987ba31a255cc3e507ba28fc5798ac908460f3425c84b7076e057c2ac8ab90f6e04940cb8808990f077402c4c8580460162639c2fd02291a76394869c98db15942b68230986b108c25b43a998da0ea22fdc03100cd17c62f885fb0b112cfe02283cf07752b660ef8c288e4b255403b43a993160fbc1fa83f107ae0f546398b3f0752012c55445db8bd2086c097853f17da01e21d4c3e107ca13041e683b9077616ec21084250bb610341d4842b082e144c28a8c7f0b121864640865d0cc217742f887250ada2b6461a8af115d62b44108847f0a7e1c0e62f87028e4b31f405780b30e4932061c28393059531fe14d8299003d1c962ee8725163525565f6853e8e4b2d0c52782130a7e1c94387868300ee008c4ed45db89820f341dc8425084216ec1dd83e50a2614544aa8c7f1902171c2e082cb0b12176c641c2530ac9176e1ee864b060a176a640c45101ee03d416583850cc215b42ad8c2f190202fc4e38ad103ca1e1a640cc63014d31fe30c861f0b120b2c2e080f708a12cfe1f78b3f09a22c3a59fc3e1167d31f6051855b0f6d309e01181e5184d31ee12a80a698f3198c2ae865c98eb0954051498b87de0fd41f883e307d60f9c63a898b18f22b7c5e18a83009615a426887b7170a0954053815b032e2d6c092880898f331b463ac3e707c60fbc1f884c107ba263c6378bc715ba13546348b8298df0fc426083dd099e13445718c691711263e5e584cf1785262e1f383e307de0fc42608c6f18da2b7c5e1898f1316012c2b484d1170a095405380a30ac615941b3816103360ed428a82cb0b8e112a35dc70f0d7531b62118c6c98df31bc63a4c778c3a196263ac3e318e70fbc5984c7182b6044a637c42918db13041ee8c6b8c3a12da634c42302ca12e2633c3eb011931961f383de98c705840b182ca98c313441ff4c5f8e1e1c922ebc3e501190d862db83610bad18962db862498bb00c41e983b08d0f1a1c39c867098b729840928b7698b31b7c3774c578056315603b83f918a71a1436886f68ceb1cb433a4c518e761c7a5a8c12b16a11d1615b82b302e51d0e3a28742989f11640ac8100835706ac1cc4c4d834e0e62625cc4700ed1b7e39d86de98932fc433d4c478d0a1b443734c458e0e1ce437649e1856607b219cc12513c10a962cf82e3052a0ce415246938d260a82621c0f500c5310621184b88e6b103c2c4473386b20e6a1b2c3650ac50a8614682a08e631b5c39a87328db3167c30642c38cd61cda154c295055105e635f873082eb05d416181788cdb19b436c46c3988203aa34ac7350d291a4e07486930d7f1cfc35f45d78bae1892337c66f0d860aba620c6950e6a1b5a61fc12b15ed30f62e785889877169c1534c3981ea019a34bc125023a2c32335c66b0d2d184e14b85b70bae162217bc29505490a9e14a82a6851f0a3c17b42a3852a0a8a307c6130aee183a420c7e110820c5c4244bf98b3e1844369c5810a0914362d086108a0f0abc5fc86d2873b141c2bc850c87330e74159839890ab2164427862f10a930de15982c103e1236e45788d90c5a236a61aca3b15d604bc56c4c33827e30c60198086985f0ba40f9439187220e0c1654c2d88460ee2615cc1f09ea1c76372852d0cd319a438e4be58e421b8639686e08d8f00cc5f2423984720abc358c6b10e6a1b1a0fac03307ca02220f7c1ef056a07d2614c0290416309e03b8263184b19f439d86b498470284051806500c6038c1b182e903ad30861208562983f0e7c27a80270745199e03b867f0cce1b841d14c1d8d021c06394870098370e7c27e802d0745306627b81e10399305e01281e100b130560e085889827089c2a94c118dca1ab638786ac981f118c2c44c0d844e1552605c46707bd30260ec8beb80522fac03bc06d00ed025e0378096980f00b40ef84fb0399301611f80a2980701940318c0185d207b25ffc2e507352ff639f872a97f71cec3394bf98e8a1b0a5fbc67b17eb1ce43434bf381da0b2a5f8c7390d312fbe34d873b0d112fb6392870f0d052fae0e6867f0d571cb435542ad89ee14f2155c2ab055a0dea5f4c34f051e0c3c17b41d78b72075c1654be786c2175c1844be587ca0eba5f1c27500fe08c25f0c04d077d) (q (ReplayFast.packedGroup 6 0x6041324dfd84c601bc6fdcbf50d6537e62d382f69bef0e8c37286e70d5a19e46fac1cd1be7003402c4df18ba633526aac3eb1aa9304660881cc9bdb02b410f8dec9bdf19e402c4ded847e028c6f5c01b03fd37a627585889bcf11941ef4de588ca118c6e54de3805a13f41d24de1884a0ee263bc56d18ed325664a8363197d377e2508ddd883a0ee26edc3d10da301141dd86d10771376602283d1185937060178dc09baf1784269848081f303e466c4dd597e202626e9c3c11859374605b8dcf845a02226e6c46b08d2372e27f85010b1137262de82ee9b8f104c1e683ac9b8b087c0464dc380660f946e0c0b7043e02226dfc4ef17d536f610580750d061ab460340b1807e02c26ddc03107c633fc1d684ff1b5e2fca6dcc0f901e20b2a6dbc59f0a0936d622d8c649b0b361403d4db389b2123a66cc24d19b136c60b78171059503fe26380fe9b5f11ac1ef40b1816230126d6c6730cfa331a6d5c1e100b536a615981769b4f05546d2c459013105ae26f848c82d305ac0b44da3809e0b2a6d0c3f302ae02526cfc09517ee01d26cecd8500e9365e1f58d969b3707fc00b808c9b3300bc05a80869b2f089c0464d9587d602e4116808a9b27082c03b4d91838213b26c7c2e303d936361f9815900dd362e0578d89807e31d26c3c02b041613ec03b8d85988e0e8a6c1c6890cfa01da6c0c5a7055135fe11086c49afb07042844d7b8a1e158a6bcc255040935de1f183de860f11ac18381169aeb0f1c67b4d738442154a6b8c443037535661f98d589adf117c2308cd49adb082c0ee8d6b98fa338c6424d69844207fa6b3c00d17d5359607b81ba99ef008c0f08d3b19ee32126b1c15b014d358623485889abf0f9c2a786038c0635765f383de9ab719f463e4d5982b202526abc3eb005e02d46aac2270111354e33e807a9a6f00c469b4d518bee16226a7c5fd0a9d353627d83a29a9702ec01880f51a6d352612485649a8f18645f94d458b520bda6a1c0a3032e029a6a0c63d0c1934fe2b585529a7b0f343634bf38822105c2c440ff88aa11ea079c0f317e502463428074802301b4119820103fe0bc40de80110cf601d2008cbf10022024407f40e5884a039269dc4fb078e0e8a0e1c1c307450d761ae8cd4982b042c234846b182a080a69cc3e30a02155c2d083b29a6f0f3c02280629a6b17641844d3381be038400f4d3197ea0252697c2c103d9106e2d2841a9a5b17842a14d2b8172087c6948017010934a610f86c49a4f13dc2964d25875a348e2d285049a4313bc20683b29a3f011400f4d1d8bc214fa68dc42d0771346621183b69a2f13bc0e64d1599ee0e8a689c0f500d1344605c8d1098630f946184d11843e07d2687c395036d343609280789a170e5405d81b88d971b2c36a474988ae0402366c6cd0e91342629f8d0787b211f2682c01703fd141e283837a9a07166c275850481db03b438e4d01806201141e78064999f103423d4cc98176333a663c02300e9313e01c80949857084c63e4c238166263e12580a48e7f00e404b473d809631d239dc04b014d1ce603b8001012d1cb60ac85af0e57002c04a471d83ce07a4165471b80960282389c45b18811b6e1cf871c8da300fc6114667878e263a30bc02b0ccd16fe1cf8cc88b670f1c61545b1873e331a2d7c071189d14462d88510874b0e7c1d243a3873e0e8a2d6c5ad0b7d107e2d9841e820b16bc30b410380e2041207fc07101fd04060388102813301c4080406f80de0262049c06f01250256037809480eb01b403a407980da01e203dc06d00f51b3636d86cc8d5f1b4435746918da21a421edc73b07b51aa639d86a88dd31c4c374470f8e7e1caa383c73f0e791b2e39f86ca8d9f1c3c36746eb8e5a1c6a008c7390021199639c870687b71bac1ed40118cca0042676c39f078e13d40138cec99ff00c41d74c1f878e307a067c29b019d33f6059872980963012385c7290e1533ee00e81fb022d33e61e8806299ef1b7c3394c9f89c2327a5f3c45f17cd327e1f08c9e99eb092c2b14cf389ee150a678c03107c2104c677c3d30759331e0158219198d33ae05a8cea99db0e8c5f2cbe50a7933ae1f4813f186700bc04346798da219e25fec3e1186501ae11981fe80d301a4009806a8d8b09040ff45758bd211f2157c2af0aea2ff43624ce98092095c0514ce7880a11b20b4c16905952f9e22e858896932f9c65e46b1969204a43584b4994ce048c5a446c9855e1b6c3644caf8cbe32bc330469b8e761a6a672cce5024e04b45a44ce59716047c5b0411388ce05b40894ce38ce619f639d867c99c30a5c5f341138226337e00c80a099bb17543124cdb8bd214fa441c02303ca01dc61282688d33008c34c462f910621d4317888699b309441654c9b8c3e09642b24309852e0d7c18447b387ae0f542f48c9a8f5f077c0e647a98f661ea431787ae99af134c23e4cd5852e0c22669c25503fd33461b78264999f03d40dc4ccd949604bc59b46bd8da21af2665c4030b11326e64d853e8e571cac2ba4cb784aa32da358c11f14b108ee15786b1047533260158cc789ea199a662c6fd0ddd1c7e0a4808680bb1c7c39d86ee80b70174000805a99870d9c3124cc18b56162265fc03f0152028a65ec2550ac912ee30e84ba8d4b1b443524cbb8792321a65cc36f032532de102801b014d32d601883d3075d) (ReplayFast.packedGroup 6 0x16bc344800f000a0a4c06480c70d361aa45238907121204045f381d1039a0bcc17a84e9059e0a7c0ed82ae9c4b0e1472d8b1708ba117c7128b151292372a712c4ef1c49397635d8e589cb701e434186bb046639660ef82629c4b0f0c6454d539b1a16bc34480051aa536762dd85b50895253633387070482037c09f814116922532645c02b1b392e7e49c83c31269252e22d894a96930a640e08be68e0f2e7c730466788c2117c06f8141027e122414b8ce119aa0d5c32f82c504a615a42b68be7038208c40ff41fb84aa350c712801b03fe081414b8b490ad208c206fc45f08c2037c12a8b9f03f6322c72c85fd070a34d43838e6083f7037c309845d08c20e3c3008223037606d424880af0136058433385a908320d1c067803503f6007a333c6010922088c12a8b9f1cc207ec3334be18a260efa333c45d08c2104c0678035003d0e7e1cf8666973f16e42db85668c27095422e846103fe080400d82990382028c053819f1a6a18041a584910b522f9c30985b50cb92abe2d482a6928b082c10a8b9e922b2f9c2fc841509211d1e1c78601054e0d1a383c5f90b4a1242049c039012519361b185c986be0812292c5c90a3217ac3838746836710545f340df88b611840d98525092217f430085f91a6a397448a817d057e0b2407080df17ce39840e08241003e080c225864d1cbe06ea48ac2c51cb514960d9846108b61054292817d058a0d8c1af8e608a4b06cc20a82bf0592038c292490187e201ba417c385046114962928be69013361c55745258a262f820d9c525092210540d9465587e20fea291cc5907f5148629085228c932c745998d8714a10e161ee85690a9d06ce29281b508c2117c1c78357072a0e4c0d983dd070a15a42aa82270a0639841278569017e0f742a7849103da011432483a70bf51926022850909d619161e883ba8a0716e42db8560870b14940da838f072a0e141c988090c8a140c32485670466093c24881b508c2117c1ab836b0366116c4178945122a02fc6cc82070caa240413286b50d661adc35d8c5117ea19d437a8e67154a39a41fd83c10792238c49582ca9cd30f5c1564e679b1a276c7338b389203274458b88a3153d195658e82650d6e19d432a890112822664733c1e5079239960128e63807201626ccc3dd011a005c101491588b60f746cc891514a2252c103820303822f9c105897a92972d0c5558d8d0d1e1aec1328b1c922b116c48a894b17ce07044a6c2310405252e4a582650d6a1acc33e8bf51cc625bc4a64e63920a3634491496f824601e248ac207040607045f3821712de084c48a494588c2251432acbe70caa3642495c04d0775228e1e480391c6520be0da846108be0d5c0d9845b07ba0a642c38957040608c4675807d0a0a07b463f8037105e258449588e7079238ca417c82f0782228a417c3af0a2e13dc417894302b2238449c83c51269250e4ca83c911f920be40c8527105d140e0da88090c8a14942b18233049e140c4a14617873e185a4a1c6590b6e06d45f083b7077e32041e080371147254471989288cab104c1ce45038ac6093c32286590b6e1244230845f071e0d5c2128413085232041dd82990b0e01141018503040e255c32a88a312fa23c4452c3c519d919564518b228c8b191432a8560901316e40da838f08c2117c1ab85251cc2144c5f3849111a210fc2ad89430b722f9c4ab84911012104c28185b917ce228e14a84f7114920262488b23082620241e1897c9013228c40480fd1051229646988a5063222825f7c3c309ea22e22d7cd8d17de16ba730c20519660a645f348d18abe156c32c4525836a121432686430ca215841da844a8a43148443e852511a11486293852110f1148e43088b90a46230272fc07d04610ed61da84509cbb16ec230845b01c605f469a8e5b85760d8c6598be69917117c23083dd04aa389472c8d35193a081400b8c8a9cb306d41ab8cb69a6300e4698867a9caf0ffc29e83c109de0ec272ac72b0131394e09284570131394601780b500c5393e60e847a87b711541f783da892b10ac1dc449189220f7424a4e4d823a084c03c4e4b821e081271fc67d17ea38fc03a4e4980563862723c06300ca07546dc48bf805e22fa722c2e903e125564aa807a8973119c0af84b88da300c41e786d09c87089c1014e4198a60ff271fc001012938f61ee82fd1c77045c71cc01d040538de0928e03805601d26e8c2fd022d22fe1f58dd0917707540f645d18ba20f7a45bc25902c60292431c02909ee380a1abc35719a9217e0bb817d032e1cc602580a28a3317240824433808a0ee421980628587164407482c30b590d4e1a9837a8613041c18445178a32218c42f851710b9146628c85230a3a22da28cc8bf0a3222ea16bc63705ae16b4398837a99db307c67686e11c6b0f5c37883fa9c670fc41fd8e11012d38c62e78624995711546554e2f8052086403b4e2d800201d2715c56b0ac538a627b8bea9c4f130c1fb4e25847e2ed461183df0036056c69a82049c4704d4710cce10acd387e0958e051c153876230848e9c37008c70cc12b00e9385e07b80ef0595385669886709c27049422b847a9c231a4437b4e0f8dda2fd46274e0d82a60252705c4d107f11abe35787269c1319e437b4e078c3a12f2702cc5300e9380e29e8bed97da01da700cc5300ed37fe0b28c228303))) (q (q (ReplayFast.packedGroup 6 0x33da444c2fd040520be1098076904b0f5c10c853c8e0b084c392409188fa0244382481f8156059438d47f5989201d23f9ce4f00f10b4e16985ac8fe3007406587cf8c9a05ea3dcc04d1b451e9e1f283ac8f3704e470e479783a219ea3a7c45b096d1d1e10a80768e5b048c0e8470780660eca337c03d0cdd199e1038e008c970fbc5a1463f823a380a309c04b077116be33a86f107fd16ae1e683aa8b230f141fc448787c20eca220c151014d0ca61f8831a864b00b469d431b87860fea162c3f107f10abe0ac8c4e83f7085403d41998b2216b2077c4fb09ee2b8206fc3e90286023206cc7a30f5a0c343d340d1864a0ca418d889e80af015c06487f1061a1fd2064c05706220c5c44540878072385402c40578fe622241908890806b00d444a888f061a224a01ac03511220c64445403586260c8c4444011806a18042fc80d100ae12242fe801108be118422d82310c26021c0648b4905920b140be81b701ea02fa068c461048215b43838ce10ac9032631f81fe810f17e4300845f08c219441ab85031692080a02bc0350bf2180402b845f08c2021c66a8ce1058a094c2b3851317cd021e01a85f900ae07ec0088707049e021c2dc855f0ab603bc3304087802200d42fc870704aa12246cc823303f634ac2fe820719d61214064805701b2039c2dd844707820efc01b808703c2016c33b86bb04c625ec4bb8ced12e5021e4718e3311f100d60fd801108be11841ee85ab090e192c2168035155e037c0688199035a021c0098017040a23441df419983f616ac243803508c2117c3258aaf01be034463c84150e0d037e1c785ae806b16ac064805703f600d41c786630cba15a42db8559082a03665f3839d1b2100d632585ab03f6032402b801108be118406882af0ad2066428185a51cc22d2406f8309006a0362077c0ef19010abe0fd846108be03441578c9d11a200442d5842d08820eda325c0f7002116be111834a8193104c06485ab892204fc2d540c98586015c00883dd0bfa17e40648033076614142bf81c109d603642d784611c42398206cc0dd01b2007a2d7c0f7061103262fc85fd0586117c23083dd019216bc1d940c98bf217f422f8461002e03242dc863f1cc207fc6708c6c8c7f0904129823119aa080a2d7c505038213ac064c5af0ac2158c67080c88b5f15b431f82310ace0d7410145ab858607ec008845f08c2124415780d1034a198c63c85691939015e02b857d052e1c1c1208299040607ec1ee83cd0826371c1618013006608c41dd85fd11a1015e2be85870a12015a28bcc5907f113a6015807680af15f414b870704820af4008805701ea30ba24ec3f1012d0bb617988f7078e260202bc19908b60afc23082bb0afa0a5c383825502fa090400880f505da015c179c3c3079223d202bc45b08c200440fd8299052e080c2be87070482066412a82bf057605f407a8057006e31fc22182311cbe04fc0db849d0922194417987c4893b121422088d10a2d110e2be82b1052e05043a3405780220a5c2be87070482066422d82bf08c20aec12a817d0466039c1768443088a009402b86730dbe0bcc1d144459c662382221ce3312690bb64cb88f7130224e44ca896112ea07740ac84fd103107ee2da85c100220bb423080ef088607ec5f382c3061232cc67085650c960b0c65984910a26388a184c24f04a60b2a161c1410c0212420fdc295052e07ec0a0838f0c020d1a0fdc5c10b0e16d45a482970406004407a84450872110c0fd850908b603bc23082bb0e0e09540be8241058612442fe864b0c7a0bcc45c88d5118620b424e894285eb077c43c42f389ee13ec59942cf927e24e44708935173e33b2161c489027e20ba0fdc3dd075a004c1dc41998bfa0e1206fc24f04a603ca064c203048208c2008c0c908c2117c06f8141027e12240cc801104b60b3c06f811b058600440fd821300f21a0c35d80c9091208cc18441fb8586004412d819901920f74230845f01be050409f81fb0912121c179823304a6335417a8231128a080c00b83b30b3631e41b5894b16050c26132836b0b8231e217ac0df02820bcc119801104b606641618b330236380c34186bb128a3962179c01104b60664064846108be037c0a0813f09120b3a161c19901be04fc1618a50859f32742e080d08587004412d819901920f74230845f01be050409f8489090e0b0c118820d059e32740ff80d1002e166c1d942cf849e094c66a8203002e0ecc2cd8c7911a2069c1c987970f3607b428e877e8587096c2e080d1193a31e41c9839d054616aa0edc6ed07f9004606485c1002107465f88bf507e61cb2008c01103320324230845f01be050409f8489090e16ac15780d1193a31e41c982a2802311841ee845f01be050409f81fb091203242cd82af03320744243811b02fe189c00840d199c20d5c32e401188c2116c54f8b1b15f229142cd8159163a08c410c8d5300521f3c3a781db01a20042157c3950ada198a0ccc0c901be1224243817f0c4e15a41c285a70b36198c0d381990f461d5c3dc877d0f8e0b4406982c2853f13d41e183a2852715a42aa41db904a207c3e782d9058507460cc830918f23272064c3dd08c2037c0a0813f03f6121c3338707048236745a4894d0406081c2448487028204fc08d83851b3a08cc7128a2b08c2290422d8a4509de293c2298d8d02b2) (ReplayFast.packedGroup 6 0x388453b4cd184223342778c02d0a453ba60aa8cb89c6b00fc71a80a9005e31fc6ed4e35810238d4536802d09f63ae46ec8a969c6b02047788a611dd2306a0bcc17905a52abe60d802d09fa08343708e35155d3bc601f808107a20eec28784f5005a077c36d4ee98dc21bc47108dd914ed32e608f8cb882e305c4770c2590e75337e376899681033b240404cdb8422336a328c16d19be0462040cee11dd20f0c32886e50d5a0e847788ef3073a07bc27a820d03be301c12a8837037a1cc439d82050446020460883de9de70f1c50d4ef1878e280a770cee907863b82774c03f07823ba4448802f18fd3ba61e18a73151a00fc1e083b90ca21b943568dd9084a083460381bd04aa07fc39d82051dd208c276ec4571db93bbe11987308ca319441e1895099470ddc6518d2c9ddb317c6964d9b87d2050c1118d9a9dd7328c2a14edd824211ea76dc377099a064a71ec15508b21282651c85104d1023611182fd026e38f46cc8ca30119214662886b48caf137c0d9434985fa0d22328c3a107863bac770839d03de0f1c76e8edb140613d41068de303be21e420688370ae2088c12a8b230e620dbc03f88510fd2194432b812d0922285a775c3c3078222445254ee98c9a3b9e17e8176912300fc054802f11213b961bb82689127224c4cb4ee387d23a4a770c3c7135d3b7e0d9848f0c0e2f9a0d9c4930366124276ec3c313ed3b6e1e18a1a9db304a40c94ed789a630fe1b9819295ff04a458546978d2e30fc57f4ed589620efa769c129025e2e2a60ecc1d00f53b4622b812508f93b3e0948ec49d9b0e2c1a54ecb87ba1552764c5b90b76012c1df4ec782522c92762cb0d025e2c1a45bc1231399160e22b845513d50a1626184cf144d0386059824b050a22dc2b5856501c20a1c2c183950c493b0e0158e019c020fea760c9ff099e27e275fc4c3099e2e6a75ec5b9077d3aee1158e609abb0f9c6ae40ff825603fa2b7c56f049632c275cce911c413ade22b845516c53ad611f82009d670a6c14b81169d63132c26a8bda9d5f054430a84a49b7b00ac6de4d6188d63582756c3ef1d2d0d76101835d03fd265e26589969d5719f47524c5998b20ffa754c01d02213a9e1ee85569d4b1bbc5cf4ea389960fbc7204ea19c8201d2142c1650149075e2bb85810a1103861258e2b180a15941428287014a03841b382e303ad3a7e2dd80e305953a762ff8e309d370a1414382e303e13a0e1c8828298930e8c62c8e2690c7314c70a404181760102366c02d0d991ce61f8873881a7061406947f1824a3122068c7f102e9032606880c888670f4421945db8432218a036c06d0bb533de0908cf692df086c4b7401189c60042715c24b1c553a061128e82994f0fac7404be58156329a161c4e305852abe5f283a28f4f00cc3d3470787ca1c1a16fc2df155d3a661d18c590ca93a5e1e18e959d220fea145c0bb07160a2a749c46107bd3a4662c83a29d1f0fc42914e6187ce3982746c45509413a2e17e8e3902213a2662284a49d0f081c3624e85878639ee71386ef0dbe35322ebc24112850d961b285608523133c1fe428d8cfa39ea079c0330bad03b6148828d00520722021c45f1b950106020806301da0192020c043008203cc38e80689d070be41004e81845e022273fcdb900cd39f670a8c531cb1310e01f80af188539ee377865499c7338c02d4e2787de389a73cc0391b4139de22a847c9ceb0f1c739c2130b7d39c61e381e5051e307a056c0ad180939be1e487b69cdb118409a8c9e9c43132c1ff4e0f88aa11fa705c3f3111d33be0188cee9bdf07847104dc787c2371a69ac3f11c1e382a3cdc3e90f3530460878d348d9b30441d146c38066104c3d3469182ae0fcc26384550d2117ae21184488b9b0fc4705435587e60252147cdef0dcd04161aa85cd051e1b3408245cb8a120f8c28243538b9617aa069c0d305aa1b0c1a94af995f204945224e6b8b460bda6d6c63b05a7164c1694d319a62331a16bc58d05ad31e62f8865c9893115c63c8c4900f1016601180391b5a016261dc2dd187503567358098818f035406980c71cd70f5404a4e698ade17fc2aa4e678cea0152730c6090aa9329e0ad8cdf194d397e1348c2500f11a4634884a09cb70ba41654dfb80de37ec1324e59825601e265fc255197d191602286449c9f088c06f4d938052364a695c3f1007207946954dd188c237426efc5f91bbd391e303858898e7118409d8c729c67338425e40c7818e034c04c466f807619ba712c4250a2a0b2a711c20911a90abe1f982ae9c4300946a94e1d87920fea70ac4d107f9377e2f785889b47012c38d83b902a2107425042a385be0a8a3a7c4230e9d344e05d8d12998b331423e4d8d808a0eea348c7110d2202520fec1fd003a045a6a9c3c91a770fc401c83fb1c120162695c3c907f638246424cf788ae054c080423986a208e2676c2dd05450216111813d010932560968cb898f3049404c4c6d983a01e2617c0a70342028a5cfc4c3132f0fbc1fe43a987f60ea41ff497b87ba154a4a6c0310761252e02585130775250e17e8200926b0f9c656890999ba0f7a291c3c30a460a7a47ac3eb045e022a46ac36f04d1234622b81210131227e01783e519dd225609684c708aa15d2449c05d0a79224665f8c951c8d223e22a866517ea131c6d08157006e377a445c3c70072)) (q (ReplayFast.packedGroup 6 0x7163c281c50f413f4e1ec847e9fa3242c4a44fcf806631fa7e6c675182d3f2e10c8fc980460f247004e3f8dde38fc3764dc187d237027e3c02f1a3d3f161f88153189e2fd47b7c6ed1c29242e14c82971edd1c4e26084cb0e26248208cc151052e0a6c481890b02ae046423389209f87376446f4fc185320a5c11082029f7f08cc1024fbd8cfe1b841e18ef69f770a647c44fb9823a3a8c6634fb7879223ea68fc2990536347a328c4670ca13ed601f8f989d6704ec7594fb3808a3e627d8c22f18cd3ace2308eb28b9317245054faf823a2d527d6c3c50b613eae277840d07611206096848090c7218c70d4fa9932e1bbc33e8e2e9f4f08fc10e81fc819b1084066440b823a2d62066c0cd08153e965f983ac808711740214fa385e204626e7c3eb1b9d3e8622b812119ad3e7e17e814e890317a424041fd88c204ec0fe4f9d8b460aa2621c03107a6310a7cdc6850e213e660188c7e9f2f13dc3e24eb584423ad27cac12303f700a40fd4e059c0a265a7c9c15109413e4626a83fc9f1f00a45244f8d8dd61bc24acc95912ae0b2a7c5c4fb0db53e2611f8d689f0f13442618a6a9ef73bdc37086f11c4130ee61d834485470a8c0344f4f82563dea763c12b1d8d391e7a7867e8beb17d47234eb189a23ac27c0c4d317992ee60958b3691a3390403b48c19f022b0c0948ad686730ce4095811d13d122f646088bd0a3a218245bc8b713a5102e207840a8cab23442d88ef70dc21bc432a8b3a91a316c4555472b82a61cac4684b7f96fe04a40978b9496ff2dfc0958bb89f0b0cbc08c41fd85fa07f27c1c12503a10a161428a1f0992288a7c0c12b025e2af260ec02b025e30747bfc5e5195517ae26e85ea9efb055455a4f718a063dc27bdc11d16d53de62778d7296972e540928b4a98b331641d14f7789aa288a7bac60907ce155a19cc33913f13dc6165824505120d6c2b24aff95fe2c8a122c24504920b2a6e8c13b1ba13dbe12082049edb136c6354c418c3a1efe1208564850708fc39d4273871a0a0a11ec6150f5218c431987be83cf13241fb415f82be31020ddc1e71eba2cf47b38f6f03b23d7427a821900563db405d80f51ee22c8c11e87210e4e1aac34281cd00f606f408d812f166e1b142708273037508f611e8b229ee707340de8f6a9ee316c47b38f6d017603d41e08d05808a018c120821d1a093dbe2d883c11ece344c7b6cf5d13ad3dae10e86c49ed309dc3e24efd9dfa1a0a7b3c3c70b613d4602283bc9a17201c31b881088f3115423c4c1b89c23d425f6c3d908f128362f187c88b931154506444989fa3bfc60d423d8bc6150a0f3c2190b622fb41e080bb072a00ac27a83c309ca03d40dd8d0b023601ec33f86e101ea00ac1d2840d089202ec03481e903ce0114031801712a23a7c11e85c89ecb16d42db86609ec70fc47004bed9eba15b42d883c109ca13d41ca83c711ee23e410c8e250bba2fb42a14f619c2e11425f6c02b17d93896331865f0b8e187c3dc83b91c4a0eea7afc02b1d1d1e4619187909ebb0f0c2d84f5b837a0812661c3df0aca32b422f8cc28e6b105439a4f598256335a6bdc2551af5335e2f08cd69eab314c6634e05823a3812671c1dd19c6364a73bc4c71ced3b9e1198c288c93043406740818c922c5c7aa8081005620bc33f86e10c923b9c60f89d69dcf362c3248ee7171e13d404083d1007e0eec287802b03be084c4178ad90d06317c35d86ad0cd2150c13481d30a560d4419182d682d305a439d4f57801e369a3fac11d0fea369a773c08107a200fc1dc84251bb219240158b3b042620bc34186bb0d5a09540ef8c0704d21cec0de836f0c9a08147738b229c0f136c7034da7823a369a7aacb3b0c930f0c3244f538b3e142a7a8c14109213d3e3708ef69e9b0fec3778f4b8cfa364a324c0810c9216c458e4f3f8056148a324c0811ce6020403983a10c913cde26a83fe9e170a5c14c82048103020479b8f0a97cb3cfc5f24f498dc20c920b2c165014d3c2e7858a4a9e8f056c63d4f458e06150a7a1c7010de6389a7a0c41d02a23a3279fc0130156056c0504f3d809631fa654c4e519513cee02e83f69e17020479b8f0a9e7313d41ce87c49e6f02ac39e4f358b7616dc25e4f3389ea3c961088f249e6302ac63a4f0b87863c2c5224f2f899e0ffa796c1651e57095439d4f298bd2049c23e4f078dde1b7c77b4e359c2e32040da4df38b6a113a040c0811c6a3c1c6f94f258bd2150a6f9cdf3162d3c8e1b88b909e3b17742484df393ae2cec0138c1b09fa08340ee86e70d9a19e46f94f0d8d461ae2783ce3501023c347838f1d1e463c9478483ef16353c9e7108bae9e4b3c84791cf1d1e0e27c401684fd1e463ae45034f2398361b843788f1b18c2281278ecb1d1e0f2abc7834f1387de148a783cb111e263c745578f071c423c846308bd89e43012c78fc423077e143c1cf4eaf84aa32f475780a69e3b2abc7898f071c423c6c5a14f059e0a19ca78dc3e919593c6610888d49e2f0efc28786da888300dc2204f15898627ea789caaf13b93c460258423077d3c3e10885e91a1304b46844f0d9c6a031439e4f0b955e2942784c0270a453c1e3778f058dbe0c92781c6ef0dbe306a71accbf1c693c0630a85669c6b38d45254eff8dca3bf662f85429df7145c60d4ef989a22eba77bc02d1a993bd601f8c7a9de7) (ReplayFast.packedGroup 6 0x33e22c7c5cb0759163607a804507a239422b9c5e1195514761db84eb1b5e162222dc4fb03c21b321bcc45b027e327a1a7cfc11d9d0bde0158d831b410b4e00b8d28811300bc0548088854b00fc674806300ca1ec406e8e5a84e3090410041998ee606643b6858f0b5906663b982d30ee21dcc2d3819905ba09c417b85ad06161d7c2b9858d0eea0a94198833d0eca1d8c1a7875d04ba2fa436583788333169c3ad87730a4e14743b3876f09d614241d381990ed10b4e16987609fc3046c6cb41d3805604bc6c241cb804a0152003c1d3000e072a7efc5d906b91b4e0ef81e1140916162bb86d28b0316142c0846c862b1bf46288314986f30dc144479f89ee13ec5c3434f869e0d443cf46a78d4e301a7eec159010d39c60138e709fb70fc448985cc9fb313446484ddb8152376a7ebc3e319dd3f5620e888f87e604ac447463f823a18fa7e0c0010a4518fe0e8867b0c7d057e26e846702bd1f0630787c09c8f391c0fd425984b2029a782cf051cc5236e1b082048abb157425e48b385ba39aa14ac29505ba0b2a39bc8bb11b61cdc4594e119c4238446d04ecf9b4238444cb416580961cc40b280c49d7f00c41e7804500cd2c960958b249acb13946b248bb8c2a22ea6edcf3d1bb53a2e1128e8a9ccf134475f496986163b3a472c3eb11c9033623480cc8da33ed4368469980de25a2038c0710d3138b60ee80231b262fac33f800d1ccd223e44786910cf638b2611c15b18453ef61e48e269f7700cc6e344bb88ce05b425d4d658726359272bc7f30d0619f42068c5f0dde395a2a0c25502da150268dcd1b1299244e37789130dd93c1e1e18f0706353e2601683c309f631627acc1530fb1321e0128c869e933d2433f4e6583ba3992773c3f11e11070e01386750dc2070c7314eb38216080a721c5850a0937ee2b0836519b936ce1bb8b2a9a0f10441d64cd198ea095400d83df014a304410245d7843a175a64bc03107a6018a4a2cb4d174a056456548dd8432251245dc8db11761cde3188736917718a445847378c6e2372374c6e90e6d09c613888ba97fb13bc7ba4b9d844603ca4bfc0ab17f925f6261845508f61c043798b9e92db1084236495f89de1c1a4acc45b082636ca4abc5131a45253e022894789d60eea49fc4eb17e524c604080be925308bc06f49138d362fd4395490d8112005c1ae48ff88c6119430e85690526154c2b085f71bd123a62688e150dde1bf46288f0e91cb08bc424c5ff052521061098e590d061a0462f87011a3a0f647ac4801996a348c67747ff824a331a3fec7ed00fe1e3a2a0c03f014d0c566838540861f082c10a8b9c8193048c54d405780ae032418a87fd061e1ffa18ac31f062a200201ac2090069037606d80dd01411f0e11e87c2892b10fc24a483187c232b23d8c0a306c60282254c4a907bd1eae1f385fd05251ce609280748e27048c107807a86ab00e41aa4319805208642ed83d71c010bce02583ba830b06144ab82f3063203f47858119122d0c667e0897085e7255c7e0871312ae061401680fd05e60c64785820704661eac46f88170e711eae7b187ab1852077440b88e08f57205c49647a5827a23d239cc9111206077469d471392ae061407e8d1f00421ce438987a5038a0ca603b867d0dde0ca23d2c0fd1222161c2be82bd05620f0c1e8850903da13ec0ef885c8e73161c2be850912920af415881ed00de02bc27d81df0f151c4e49689030a173ef46c942bf816202020c2c957030a0afc3d28fc101fa3c2c476811911bd0afe1e98fc1057a0ac40f6806f008a03d42fd41858a16061449f892d01fa1adc48142bb857a0aec15882bf12b1142e2858185830a3cf2285cfc1127d061628582bd05760ac415f818512b1142e389850b00661ce448187a580720fc404d809717ea19c43d047398a1624a4010873900ee19fc33a871300721e861e48c168e73082c10a896d1f8225fa389c03111c9142e01880330a16237c47f8fbb11da1ade08c8f0a85370a5c14d815b02660442285c033120e255c14c8f8912923c2c0ee8ee6823308cc56c406f902e01bc04dc2331e1501be4a38fd10632081c04d892907e2046439c806f0d0619f435d86ef04ca061c1fe41198d121a3c5fa867d0d761bb403c8265031a0ff204dcfd10632081c04d82bb057e243448183f1023237ec037836f17ea244c3768e1507fa247428587128233240c0a981188a173acc0b94397814e325c05241c5840e0c620c2c2250631026e7e386b706323f4404d87a1030a096c15d82b1072e0af40f58207044e07140f28297052a1e043c1830d108107164be897f078a2aba0c2c25b05760ac41cb82bd03d6161c2be829511d223c4104836f0f2607140c287ab0a9a142a3d0cfd104b6030c07e8fd104b6026c040894e8137026c35bc22306330a6414b8202830b0a5c14a87a10f4a0c643d8409b81fa3f444a3825b05760ac41cb8fcf05320a5c1018205040e08cc4188fc71fa200dc12d82bd056223c40f581dd004a026c13186b70cea012c02a8931030a0fc46fe483185320a5c10182071f9e096c15e82b106de3f1c0f5884105320a5c1028233006e077447f8cd10d662fd440b849d11c1205e14b82991af103f614c82971c85026e15d82b1072e0a5c14d88310f0a212403f80c301361f84088881701fa257a420c297052a20c4420807f0f09)))) (q (q (ReplayFast.packedGroup 6 0x38267048e268aeb04bc2ba4f3b8bd214fc3d98f3a9cd7150c003832304d135462bd846c98df3cbc1b88c6e8bdb17b46a845a988a2332c22742a78b520b74153433d867a39aa692cd2519fd40be081800b1ab140b60ac83f3024a367a815c20b09d1332e2d28ccaa05310b475f50278dde3f62812c22303e9408e206894ca0430f0c797501f974a40760408ad0a03736d41b04df985ba37e264ccc9901812d4662d811d16a1316e62d8af69feb3fd43315019808a0f441dc5017879e184a754c2fd02663aa41025015896633726becd7d03fd3ece1c786629aa7085c6a94f058252086c03c4d8582563c12223c5bb088d33966728b229a8304dc7d845998b9e16646a04cc1805636122d6c61919810b6616c85ac81b7036c7d9501394d217a453140d5823a0352734c22b1cd1404602283b8a01f005c6aa4e259eca389247fc3dd11fd36ee1e98dba9daf04b476b500d82b22bda57dcb2115f6048c524500b80522342804c0a3033e029a187c30f14f6082453850078b3614227a2c56b1ae52db65b68bbb09aa2e0a782c1571b3d01ae0358ad89d07054463d491389a2244a71dc027164934761f88b47805613ec74a40d5801e00345f88bf501a92c960f083c71e09291e38e8e828b570f8420985aa9487118463246d585fa089471d40d582a603520f3c3ef03cd0aae59e84c5167109b6155826d0d8304a40968a4c8b6b004c21083b8888f16d422346bf9bca0f8c1d74117968e045a23fc7a70d8e10342778f4508fd19ae129820503fe0be4118461198a21bf426785e117da34722c9c59302f10aae7628a428543174c308426d84da2c945238a7c84db3b1453140e986420a8436086bf0cd61b5415580e883ab09b40ea448b89161432467c10706be233a802c4130921400e1e985fa82f305e41504bff898a130c5b341ad835a2ffa349c5930d25291e0968a468e8f00a43a3500187c60eb2489c3f112260ff2382c5e1099e1c1272fc36f0252397a6f9c5bb1be53ffe267805d1a593ff6112855491a30fc446847058e0a17d27fdc8cb119a18dc4544ff98826306a7fbc3d10a263632720ce411b253fd62ac865c9dbf0fbc26485f59c8220ba207c1b31dbe103c2fa4ff38b7616e41db404380863a9a7f8c3c9063138b61058e2c9fdf13245af4fed8ad615527f5c2e905d6113a7f4c1df0f193f9e2ff8225052537966f28d769fcb13bc74a4fe387b214ea7e1c3c51bef009c6fb4cb1844e09540ff82010036029c6088cb09f8302ac3d24dab879236aa7dac137045203ca7d9c35902f50b5e1a882d69d770ccc2ab4e73845a319a2b9c5e11e8a15ca72ec4a5046637c630a85649aa708345894d1584aa0592658c3eb07bd075617181d503d530d60f28d5292eb0fc4783497183fe08040e082ff17e5257e04080c2925b074437d41c3878a00e40e1868b093924863d88176922f009c68a8e62809f013c28a83ba9223089c0ff490b878639ca044c3eb044e0222483c5e90891240e7558e2e91eb15ac75d48ed8ad232c228bc517183d167631e8e3086b70d6c66e44b788ca12da075c0d701d50b862ce82e1054d233e19b8df090bb10344af4855828623d2222c5090a9d0a667e3891884d70a644a880bb07a6344c14b8185043201f43cc826b1e1510fe22a84c3012110ee2ee8ca08637136c61a42ed823a054c3ac42cf89ee21e215ec43f0876198a14cc06f12a10a5e4a8806f1a22241a03ec1c500f907ce42a862f0c5a18dc31c88ce80fb0c6c07e82bb12160ac415e890303e60c6c2c3857d00fa252427b81df0a0a1e2a03ec299052e01f4476897500de02ac7d9892c80fb0ac415e81f30b0e15f40ef850505da0f3415882bd03e6077c2be85870a0a0bb41e084f7106e01f463f8f3d006e0b3c42e88f70136111242ec0251ce234ec4c042ed8d8e13dc176885c92073f1c18dc91112e2205c35b891912060fc404d831b1cba1bd218dc0510636245c7e18cf112422e7c48e4971902e0a6414b89711232237c4818fb39f7e228a4b8c6b71223205c4b8890b12ea24b448888ed1eb30fc47e449719eb20aec40b890b12ea24b448883f11e7e3ecc4b84f598a6a15ac0c289749e9f0afc7da89809e3b08cc5fa849c9d87008c700405d80ba0ff2625c683074a317c2068f1d0a852db626784d31701235e08e8b6c90232de446b8b76874b00ac62583a48ec7202c3b188109a5f09f4697839a9ca321a423b887e8b1f163c284440b88162a02520ce5114911a5e34b8a411499396e0908f58978b13dc5e24a41948604845204e51965e04ac5844b4b9e9e2d2a435c0c5057e03023f2c05101f51da60408ba688eb21ac3b4847508e21f92435c86b10ea11cc3f64daf8416083454947698ed21f9a6c1c02f01bd102e2058b8297732ee45854d2987de3c1a67cc1e1135133a61f183b297d30f1476147738eea1ddc3148772968f007410248d7898e130c5ba48bd87e223a2246c461091921ee5c184cb1775219e43d88671706047c5ac487b976e2d540908b7a90cf04b40938b468edf2c8c0938afc8edb2c4c097812714a91da6433847710e91d9e5958b2709922c8a3b1c63510251ac63588b228ebf16d42db86588a4f1d7c45e851b0a4e21ea3afc8bd11ae147c43e42438c5221da04fc0490486027a3aec75d041e086c5d9475d94ee084454b46cd81521b42365c04501ea) (q (ReplayFast.packedGroup 6 0x74c5d18bc3178e082c81141d38052437c842820b0cfa3a945d241b1a1ba05f40e98c5721c206c428582b11a8a0f0c6604c5798ae06c48714c578a6a061402281b1061e37641e88ff70772109421085ed18ae2edc5ac8bc3178e048c0ed4c578052437a0d8c535030a01142b580bb0a0603d41e88069077205340f484250e3a09141c0856506ce06c20e9d0dd21c2315c87281d30a17142c56741d385620f0c0e950e5808a0f441dc84251fe603d40158535030a15ac05d8d130e3a0e04124815d040e06c408d834500f5074e0e98aa098af0fc462b90e385620ca262bc04507a20ee42128ff301ea14d40c2856b0176344c38e8381049205740dc820709820f0c62b432980560ca268ec3c31a39438686e8535030a01140be8dd907a23fdc1dc8425084217b4551802921b20c3c03b86830d76437c5d18bb721922f1a86fc0770cfa1bbc4688b9f099e2f2a86ec17d1492436e4ba8a2a8bdb3fcc027856909ca32042f68e249ad315ac28180bb0a6a06140228d68a1b315ac110827106c21efa800c50f0a610a1e05d838b050d35a636583d1002e344c1dc81e9084a09146b442878ad60904110828683b70fc40ed43458cfe1b846a6417d99e205f2158c215200105f61e78045185a352c1f18cef079e01141dc8cb509fe3fcc027842d1d7e07b415b82b105660b7417184272162332c0be81b5029a17cc1ef85d9044a0d1286bcff512fa2a642678ffb07be15142ad85d9040140061058b1298030f3c69b8d01009e30026fcc03107a61044800424984920e0414347a58f4a0fac113900f011604c483548ff91fe0f7a6a2c12f024a2ac2674c1e91bf2351467440c981922a82660c4fb1981080e1128202a1ab426c12a8cbd18ea338465250d39d3a154261fc4cd187d426e63a82252135366e12a8d9b1961406e287893584aa159c2b18569203624d41b38cb68ef300bc4948b2307ce32b46758089044e2b0455a817515ce1eac0aa82090ef1434634382aea19b00bc8668d96a19f08bc73047799e460e643bc881d044e0302866c227005e35543d58c4d1e462072806c1572019432e59e90c983be40d21adc35b0ac930966129034a18f39642748b80a18b08948624da1970236845de50c59efe2c8a861c6651be143062a08bbca17f2a9465f8a4a9be3054404e8df1094942f639c8e1915ed42ee3a385d7164536562eb8b56827b04f46ca50ab87c634e42a985570ad242aa832c5d71569329e83280c3194d42e60ff8553037a36fa476c8ed167111de23b84710fba06a441a50b79b0e283a0ebc1d70c8142d60f98b3c8c831604236857b0a11173e2e786410c1935462e88d510c1934be1718d2ea16713ec0f08df6a16337341ef50af83be2c4a791cb231b663c8c5ba50ad83c2077c50150ab8ba21832204c01f0812033a67cc1e519f10a3e013828f0745422e26f908aa15304944e650a78466250a852c3e11815428e0958b40a1430204555505f82fe32541b7815120be098284fc5ef02d53ca60628cd083c7078c1ba826884cb417c132462197e6188425b4d4f87ce15a46a74479898611e2180c4571e510456099830102293c06265866508b20554780509d8ad21e3284dc01b19a542662728870a12f08944a15095a0b62c9a849ceb9147542461f18cb4a11f28e4846ccf11469323e0ad8c8e8dab0c3c36a8ba2922b137c48a508b8c024012844c3191665421e2eb8b28974f0d9c12c46d5974e1b545a64c97817603d464b50859b262c52841c04318c90c16110830504010f6e1ed8ea4a10313440958ea09fa717a47e9806ca0ff17dc2a744a7997a129c63d507d9b6a2a0a811c4c911a13dfe0978f7e9fff082c01484cf11a1184626783fd0dde3ffc30884ef204541ee11887989b8b2fcc1d542d385a63712830c02f20c141e622a84c3198a2e7a83bce21178541d609880b9186141ce6788b14a0e302ac6684ad381022c523b4c76915a541be2648b1ea0db079478c506b9fbe0f7a834cded137d419e6f28d3e973b04f45ce5065827a3ec2719c2271222080400b900f1b2e06a409e8e329d770cdc75d45af899216ba831c6bb09961bd41ff4d2d8d76388a690c1df1c45336e6288d2d1a4218425f6c5e917da336a830c0b50109417e1198396a0bb0f946054fe38abe196a7b6c4671ed912067f1885d09013f8e2f48fe31925129e0a88615094d3c0678084a48dab118436a505b844a3dd236ac13b0da9416610380df1aa536ce6d98b1f06e62c4a2d7c5af190d0c5610b85e9025a0c52684c5e909a2385437786fd18a2342282bcde7181d3ed60468b26826f3ed409b80c31861324e2f48c92a0ab1744607505382a23bd2609c3eb182536ce1b78db29d0713441bb8e150dee1a947418192981f140c60783dea0a315b41394d4d87863532826c56b2099413e11087aaa09b08ac2f985548cbf186432f420385fe080a825c4ab09661982824ccf114d1094617c825104013e162338f85191933b67338b96854733b415141d389f6074a823c56d188141166788b72891f195c48a85ef0e6a123a02ec5e3099201742a141db83a213240ed50438a1a1142820c02f0292365a7efcfdf040539ae27b81df1cd540fe22a84c308f940f60ef8d2688ff0f0423f503b8446334281cc219042e298a81bcf8714d13f0e0f08fc2a06b0dc41345033844e1eaa818ce2716f1) (ReplayFast.packedGroup 6 0x251637b86a50dda055c26581d103262d541b78b4c860b01ac06781db0a6a06140f483f107d60f7c22988bf008a302c18283c1077210743868b2717862e940ef8e23166a3852386c3f110121c3438586bb0de6251470a8d21176d25165cf8ba2860b033c45f806b0a6a06140f481db07d6302c3ec86ed0cca1bd435d83df08a601141e883b9083a0c14404c3f102ae132c25047d98b9a41da182cb271a422e920f4c3eb07be0a2c0f4904083b7376401787d91f62046c472830515ee14d40c281e9170a076c5c441e9879e3fcc0f447d9a0820c161f583df117e14d40c2817d181611ac234828b170625945b98b7b170a08240ef8305173e0f0437a8d8d0d76144c81a8589171217dc1138292860b22fc5b981df041200bc6378b890ad2089c6aa889700c220e2145ccb5079e3fcc6e640cf80d6033c521828b060a251458387d911ea0f0c5fe88088fb3290c3ec8b0695630fbc2658e211c7a0f046ee47d987862ff43ec8ab097fb0f0c08e84fb19152c1e0158af71a9a1b9c3428d931f2a2aec47a8abc928b0c1414580cf00d636d41e184fb005a424c5174305819e36d44a2828b019e290c0358a9d060a2acc56f80291c092516145908d019d24b60278c028523380474a820717f90a3626f8e24851725d40678db5019e290c148828b07ce0c1414688f507e200a44968153023a367c03a83df001619ec2298dd4925b00a45ad8b4d0996195e10588d0851b033c145829100d6290c182828d07823634289892d1fe60fc452183e70a6a061433d86810cfa1a8c3778f91128a04740e88bcb0bfa051432b4945948614d40c28b5516b62d7c0ab84cb0ad217f426f8ed906d63892146c3f114863d3414688f5174a2d344a28e21023a38fa146ca43051a24b601487471f5e01d2148c0cf1b6a033c14582910a6a06140d88a488523290c1488cf114ae047c53d4291948633c452b8a8314f6054c26581d10d3e32e461f8a71209e2a1a145c0cf00d633c458440cf9bb224b4067806b14ba0a440158b0705162baa583c02b068a3922148c06b019e24b452e8291147529765618ac5148f00b47424a41918207ec55e492d9bb2033c0358305146a2afc56e8adf121f04ac01484d107de3a82067c975019d1f660948e46888b2a44148c02d051713ec1e18eb8850f090486c87bf0442187c52340cf819e14d40c2806b051606c46ec829117862a04520802909960a1a148c3f109a20f4422282908be7386470f867b0782382a145cdd9019e0a2c5268305176e2f0c10a84cb20150c1602283d1077210947f98ff70a6a061403583e319de2fcc2168d371d7e030413783050e390a2e06784d107e20a2c222c12b00523a82145c0cf09a214d40c2804500d60f441dc828b05232a0c7058cde85170f447f983e319de36ec213826d029e05d472d87d902ae2972067cdd9019d094e01883cf1fe61afa067c9750a6a061406781b100d6094c5c141b180d606c2129c06b019e14d40c28253005206c45c284c314820a1e1f88ea083630f447f9804507720f8c67781b1085a030469b42538a6a06145328a6b206e243c6dd869708aa0f8c6778dbb081a2bdc496847a819f01ac067802d050e094c5be4287805a0a1c7428b26850f0924127c02d049d033e035828716fa2e0c5348215019d0a1e0358b0700d601141e883b9050e08543a3867d0dde033c5cf8b84819f01141e883b907c633bc65a80cf085a13bc0de8c091d7d0a1e1e88ff30a6a06145328a6b206e0f8c6778dbb084e09b40a78175201a1f62129ca69049f35346238746849300b47428a6a819f01141e883b9084210947f98535030a00c46dd80cf003d080e0ab90cc83d3239411383eb113e42446fc89711b96094c12782030be60bfc6dc801b0aaa400c6978c3a83630f8c8488df9209a372a0bec02f1a8101ae6ab817d03623fdc03583e703d2092430482910afa01f422242499646074c58b8cc1149507a612d8fd103d101ae02283d1077210947f981b1050e0a2c1248a4b162e082c27d81df17d606f4112806a983b077c27d820b17d622260de82251111092612d8fd104910a2e0d8817d165909262b580bb045609241454287808a0f441dc8421084a3fdc0d8817d16460a1c61289510bda292c6ec8215183a330610a87470d061aec8654c1d963e2ea460e8baa984b2c8c53f898117420c3c2f681df210a30945e04c578d7640d2143c04507a20ee421084251fee376412d8fd10bda4362124c2490e3906c629a818503620f9c14882870362290c29a8185008a05f46ec83d11fee0ee421284210bda315c064802903d20ac403d86830cfe1aec37082b11a9a2b5456590c915c507a61e88045077210847fb84250bda3fcc27083e70ad6344c0f4871d048a0e046618cc898af28d451d8a3f005a2bee27d83c31d22079a143c1b107ce14d40c282870523050427083d11fee3fcc20742878362290c0be8d6903a637641438d1d00520c3c57d80770d061aec33d88d105222e9459390c917950a460e88fee850f25d41878a8715062bec53d8a5714e207440ef86b32069074e0088c64836314d40c2804502fa43740d881d3050e37641e88ff70772109421085ed0522142e1e1850a85232b7456f8ae3210a0fbc62982908a17361c54f41d3a1ba347486e81b10a6a0614022817d050e37641e88ff70772109421085ed0052))) (q (q (ReplayFast.packedGroup 6 0x5fc56c81df0466397c4cb873b164e3a040bb428780d605f410180cf005202c414383ef09963a840bf907316a10a1e6ec8b1a819f37640678203005206c41434259807e02c41cb825919b236e42e284508143248405042b38782389a143c0cf040601ac764817d0a6a061401f80b107a236341dc804f084a362c57b8b7907863bdc37386e10d0a1bc47ca81e716262c7c2b485ff19360b2c0bb83890b8e3f8c1cb4267805213ec1e186da819f3764101817d00d6033c01f80b115b208cc398873b015e0f441dc804f084a05dc15981ed16120f8c8148cee819f033c03580b11b1641145bb40cf840605f403580cf1b2619f43778ad904662e7c39880af161d033e2378029016236240578af7217a033c62d881108ae1a041f18cef0e02333a101cdd904ce080c035817d0d4213ec1e18ef70dca19a414381df088a406c29642878dc21bc436e8665007e02c452a8ab114ed099e6ec820300d605f41338a4d19e22922133c26708de05fc01f80b1050e0f8c6778cb5079e2cfc6bb9017081a013c202846d085a125421385d11d7e1a5c0f682e321ad0a1e268803f14ae2a0c22b812107de265c74186ed1dea31d454386650ad237c2133c0b114aa29c453b812107c633bc124c40d12f9080e6ec817d00d6080c0168d8b0d6629aa101c2031b164124532420388de362c5358a6507c633bc206869712f906c61a28d9282fb01ac2a081b102fa01ac521802d09f60f0c6a686e70dc21a1437882031b0e3ae46308a9084070f0c0588f271c320f0c0588ef2836301ac2a0817d00d600fc058828b148606c40ef820315b2364c10582330cfa397c3778997212e2c9a101ca430362077c5408a8309a20fbc22a8b9f0dea1bb435d86651c463abc53d8569150e0ddc7728267040e429a0d8cba51746243c538417d80d6290c1458541191e02c4067817d005a0f0c6a686e70dc21a14378902b20622dda0bec24914d1033e5c18b7314ca2e1404cceab1b2501ae04c817d148606c445f806b0ef22b32035c06b013205f452180cf036236d41018175005e24a459188bf02a643341048b16840736d40ba802f12522c8c45f8ab5169e2d8c10482028363033c0be80990362290c525811d15f906c60be8db501322a940be8a430362033c04c828711ea0cdc2e9863f1671174e5a78b631b7a082c00682f6866f23d41f38a59151629cc0a9845907e60cdc76d8fe7151d0a1e035817d019e290c0ba8287018205143ac835d82a6055c580428782fa07a682790d8836305f40f48db5036107a6067817d1486026403586b111ea03046008b57023a29fa0d8c17d148602646788adb16ae29fc5de802903a219ec03d820704161eac86c8ba082fb05f404c8b3682fb37640be81e907d60f7c01788bf03620e840678099008a01ac18281d719ca13ec1e883b9009e101c601846d0ba2155c1c2807f1b660e64402417d819e02640f4817d16460fac60588bf00e60f4459c90bf02ae131c705869f192a2c5a0f4c1b1019e026403581e915ca2a245dc8dd9050e055c5e64287979a0fcc27d802d1322264c0228c8b1b3e0f0400683b9009e36f42128ba90ad60a1a0f4cdd901322a94067809903d204ac52541e9836213ec01680cf013207a470c8c8b0cf60f047058b3883d3026452541b1813201ac0d88fc703d22cb20d8c0cf013219140d88a7f15b60d745dd41b1808a174c7cc81b08ba70f8c6778045079e0ee4035814b085a026459183cf1fe601141dc83e3196a13fc677803100d634dc75f80c119d209d413d826b1fda015c2e98cca8d7322240e6464581320a2c5dd80cf14fe2b6c1aec0291c320d746ec8bbc86bb19ec1e88e0a851701141f18f99051635da0edc07f1041033e0358b0b013301ac06788bf005e02640ed835d125236d435c86450e1b0f0c01684fb1a9a077c75c86e51a5a2c9a35ccd2915891ace27d8eac86bb01ac067809903b60d746ec8d2915d61a862688f888c8b0f0c7bd8ad086bb22fc55d802d09f60f0c0ef86db0a1e191219bc6a10d3e1a6c5fa8e54860b0fac11783051f61076e4ba8099819e00bc45f806b0132076c52189291b6a33c45598ad515be2afc5658209099605540ef88d51e1a32e20edc02f117e0fac29a8185008a07a455f8add1596077c0ed8ab306ba2b54117833686bb134471186b90d463ba46ec8ade83b722fc56583eb02fa302c56a8adf1c462cd45cf4099819e0fac1ef802f117e01ac0ed8a43125236d4678845f02ea0d741f583df19e236d401789291486114c45f804501320f041dc841d162a1acc0a9870d164e0dbc10482271aaa365c3d58c4d10391c3626588090e221a947748b208d672d6c3ec88090cca1aca04cc3eb07be33c46da802f1252290c1f884530e1a20540a988290dde1bb434d8bf51c1a002c7f0809890533cdc1ff84cb17960f442b48828902b2d6c83187d88e1b33c46da802f1252290c45f8ba516262d3408f89451e6e40cc58f435d87e22dcc5bd8b8503be08248068dfd0466089c1ae8201102a06fc4f08cd483b701ac0678535030a07a41f5802f008a076c117817d066f3ec46ec830587be075c4bd85570ba20cdc2368407077e156c10041db80d6033c0ed8535030a07a41f583df08a622fc022830510ce376438647d99a422d52386c7d907820ee420e870d16b6244c5e147d98fb225145ad8fdb1785) (ReplayFast.packedGroup 6 0x6144fd8e19025619ec33f868117e21b843518d4d0326284c1f18d771212114c7348091164e1774189854f0e9242c44f5434582fa01ac22284d1099e0d140f7825503c20f24398873b02ca03140a8815b0a5e115c5ad86a116e1115e092845700e114be27d8d870a8e322a1a2c04b0a6a06142b5824b1c562ed42b2873b0a1e144c1a2852f0ade12cc6bb8b888a5f3b245cd8b85079a18646bb861305ba25b2222c1e1079205f4035844503de14bc32d828704aa012c0b28d431ac630bc3f38547824a2d4a297c25503c21cc439d8165018a06840cb815b0fce04947c48b5a888b07841e480290ad6092c2b2873b06ce11141f18d7708a612cc66e8e69164e04bc10a80911ad617740068dbf0a9d1116125873b00962ed40a88e2b0a1e07841e48029068a2cc42b7816d217a19ec33f867d17e219d43778c851e5e002c7298b5e868b07841e48029064a13ec6ba86e50dce322c006803b0d5a19a433c812b025e073c29785671b5505f6035817d1362111451c8547152200e41f88025123e14d40c283c903c21e8404386730ce219d40ac86df17ea1bc452d8325012e079c5408233152a35dc1f190b10ad20e1423584690689151e01c891f0a6a06143d086730dbe0c9420a8a80888b151c1f7804b00d605f44d883c903c2111426584c914d22a545da856903de3c1c43083cd15011116035817d136207841e48547088a07bc7c486b31501111624b804b0a6a06142b5824b176a1cec2b28a6906ce111454083e30b1f1714484454782fa2a4403589b11a2a2a442b5824b1c561cec2b2850f096635dc1cf8a8085bb0f8c858846b1b8909ee025856b049630146f8873a82fb0b742c7806b0792078413d81ef02fa130c2a386b38d2e196a2a3c2dd079205f471386ed0cca1bd433480251d0a115426183ef092e01ac2c7827b03de07840258eaf0ad22a1c31f825504a715a402587310e7630bc1298151033e151c252884f0d3f18b443a463f818a139c3c4417d80d6163c16e827b03de07841e4817d0c7e1a7c2678d1515321a861e6856910c11a7e2c7806b05ba0f240f0827b03de05f431f865b03c20f2434bc3cd00960bcc430885b0ab630ba32dc0c50c8b0f343c3463f9a2a2a0a0bec27b03c20f2419286e10de2408468a8a9902fa15a46bd427b83c20f24764804b0a6a06142b5824b1c562ed460282030e76159428785150c7e0e7c5418a65095a18746d8816d09a22a1c52b8f2f08ae048443886ef04f60bac37e88a9119618dc23e463f9aee12cc527458f80d6163c05f82dd079207840f787871bde1e342b48a3f099e3e241e68a348bf708941f1897103fe005c1d6458f85ba163c2e9863f078a00942b58b25064a28ec37085fa8c7f0b742c785d3004a3a122e9cdef1469163e16e858f0ba517ee3788f2f188228fa2e9c56b0a0614d40c28def082a28ea2e2ce690a81163e29a81850b1e0f042d6c3370a81163e16e8e270de219d401281e11cc628aa2b3c2d10d2515061f1856b0a061efc11082711ae642c4670441598d20f3400986be872f0fc45fa86651cba24021a2c5f70b12144c2b14127824e074219bc3e30ad6140c115904d1a7e372c27f8501082216d42c742dd80d6268a145c3c91e990a1e6c9825998a63242129c4970146029c617815102c6067c2528909109e159c31890008407115426183ef049615ac04483c9006e389c60280a721861bb20d8c0391b09033e01c80898f420f24704406b80d6022416e81b10516094c03582031b6a31945218ec9019e00fc1058d930d061aec3568259132a077c6c38ee5180e0f045ea81bd0772252c48a82551dea1934212885e84b30b740d8828b04a601ac10180cf1b2619ec5f886830d5a1aec1058db5148605fc764803f03be361c7728c070782003c1dc804f1296369c4b08b671aba109412c425385ba080c0358cf11b6a290c0d880cf01622d5c5de8ba1023a0554014820b03be01ec341867b0d761ab45f88ee51b4a2f040078d171a9d080e16e81b100d6033c1018253050e05fc34b8e030d061aec19b820b03be3b9412a88ed16790cde701867b17e22bf47ab8dbc84a70b740d8828b0406033c0358b370162094c2a08b3884a7364c34086a30d061aec10584c703be307412942dd819e292a129d05f1645080e101828b041600a40d8825302fe033c34b807b0d061a0435d870105ba37640d8833703be3b9216ec2dd166d0cde0358ec9019e00fc4ca8bbd17aa0f8c65a8d77202e3f5c2b484ff1996125421385d10baa196216ec0ff081a3f5c596428b819e01ac143c0b1162d094e10181b1019e01ac1458bbb0516430414580b11742077c1058029025601ec34186bb1dca2f042b48c9b0d021c0435186ad13023b2401f84c701fe39dc82f840d0bba2c8c1e88ff70d720ee402784ef0842109416585c70712148432d82dd0b59080e0d8817f00d63b24067803f016224645448a7f07c633bc65a83cf1b7635dc80b8253085a125420884271b96013c2fd8a59151617442ec85d503da0a9c1718121098e051c1a3865d1e46200a0d8c0cf00d6362c58540cf80d60224067417d805a3e2a067c06b016205f41018029019e0a1c0d8833684b310542b48c9b09be05dc12c4337805213ec1e1817f19163ae45a8811d1b6a2d4a143c203019e01ac0be82871b2619f4377820b007e0f441dc84251bb2)) (q (ReplayFast.packedGroup 6 0x8941a543459d92156c1fe87310e7613041a280c48697334463d80c503420d160cb81b2858b0fbc1f383df08a614d40c28ec908de0b140f0828b1d86081c15887ab0c12398458f80431c3a132436a86f50dda3ee412a86690cca094c5b942c587de0094162820705623f947ba42c587de2fa2133c08907ce0f7c22e845f1b6a14d40c28ec904f60784133833707920b1219bc20704160ac45d28dcb1ee90b16044827b03c2009463e82391ad61a0c33f84ef001a1ab43348675039236ac073905b053a02240358535030a07bc764804b07ce24d46688c7b0a1e1454062819f18c6372429842879b9616aa133c9350a1e099a13dcdb503d108e66b38d6a839f15ac28183e7009638ac1258c050a261cec6ae86031abe330c2cd855504f2137c7fa417d83ca14b2044c06b011205f44ec40918ad602420becdef02fa073c12883ef051607841e4808900d608e456781ef174614d40c283cd1296184c3c38425084203142f6906f0d2d08e60be81cf04a207841e4808904f62b7429a8185047109ee2b584970096092c6028bb50e7615940a883670c2a09ec1f18d771212114c734828709962df41e682151d8a053c3fb82750fc50a1e1f78e8907f109ee1f7802910f62e0c62a8fb9042a2d642eb8bb684a30f241f78b46839f37bc0be808900d6073c1e481e103de09441018acf017e361c3c383cd15b909460f083c90052266c4ce8baf1b26082c56c828719c635b43418883001a00ec01e86ad0cd20b541a88beb039219bc36484f10e5e1c5c6d685110a61080e0358d14839f073c0f083c90ad6140c29a81850406094420a8adc84a30f242b5804b04962ed42b7873b0aca05b42598d7717062f1c2058f551e6d080e2b585030a6a06145758bc30096092c7158bb507c635dc39d85650a262e4c229815106ce24247348ec700e22da41e682dc839f07841e48029064a13ec6ba86e50dce1b846fb8c8b001a00dc01d86ad0cd219e43788207042a073c6d5829d05a2080c79b86930a65080e08d856b040609446208aee84a3092c5da856f0e762e5c0b688d6840715ac5758b2717b61efc128838d1d3a0d2a048c24b07be1cec2598564811305f403582030112024405f81ef04f614d40c282c512ea0d141e08ff3066e077c7ff83850f1a15a450a841505090e160148656868b0fc429a81851e9a23bc19bca07082a2802162c0290a6a061447189bd138e364c33f86e11a9a10544e04091811205f40148535030a01ac2b58503066e0b1424b84c31d0a02441a2838507c6402c10385530aaa42c42ee90a9087d0e161e0856b0a6a06144fa8221184243643628513003611141dc434588aa130c1f88503005214d40c28e2718aa1bbc3768207042a19f41cb873900ea054408d89cd070a0f8c1a243859d162822162c2c507820e141e08c2d003635fa1c2cd1d0a6a06142d68a12858b34742b585030a6a06141c282c5099e10542b58c4114290b1601482c50dde19f439c89cd18160f8c4ea43859a3a14d40c28a1307c60e142e28284870b0fc401482c518aa1bbc10a867d070a1ce44f543858bae2c9a19bc08904060cda1a2d0b10aa50cde03589b881230fc42f94089840605f40358089017e37bc1e4809107de3d3454f409183c20f2403581ef0f0e024428583cd097102460f08091050e1e3426884cf0ad22b22048c0290a6a0614568892f1576386433f86e1064a10545654089879205f410180290a6a06142b5850301220fbc26180891d0a389c62a80390dde081c33e873915460f8c69f90b1153502466f781e102fa080c29a8185068a0e1404884b90a8e1d1c55083cd066d151e2b585030a6a061433f86750f4200dc20a84cf0a6a061457983cd07720eec289844481230e140f084b907c615ac28180290a6a0614048873900ee081c69f90b10a8d02461f1856b0a0607841e48535030a19fc340867d0cea1c0437787a107f200341ea8091040e3fb469f85dd21623b442a3c415156d02462b5802917d613bc69f854f04561774048812f154112e656f83c909ba108c25c8ab30ffe115c33e81510dde381c297cf2f15c50e162b585030a6a06141c284d10a5d0e162b585030a6a06141c2852f957e105456243858ad607841e480291c3204ac70f867f0cfa0f5433a86ef01221e8479785dd001a00dc1c283e31fda153c1038dbe870b2b7c571842309b61874635838517c2401c32c434583c20f240be820300520c9427d8d750dca1b846458df7001a1ab4378811b025604bc10381cf1e5e0a741a28aa11d9a17fc55643458ad629746208ac884730f342d6420382fa01ac1a28203047209ee04c89d08473115426183ef009600a45da827b0e1219f470c89ce84070d1426183ef02fa00a4035828b07920784044820307f200ec01e81ef0dde1bc433e86750e7236ac12a808f0e621cec06281a1033e056c41f884f12b6257416a8238888b108421285ec868b05f40358345088a07bc29784d10a8e08cc56c8a071e5a27c22a3c4450a5e1cc439d8165018a065c0ad8a07050a27ac0ef8569024a1faa297cd15140e077c56c82330e621cec06281a1032e056c3f3812513d51116764804b0ad6092c5da85650e7605441b3852f13f61344222452f8096092c39d856b0aca2ed4014856f096605b425a8d77217a184c33f867d07821b843778ef71e5e2852222c0290a6a) (ReplayFast.packedGroup 6 0x279a06bc56b04b63f44050c3cd01c502461f1825b1fa215ac025824b0122029c2b283670b1d016604481e903c200a42b5850304b63f440508207042a2c8c06b80e100b20f8c833405995b62eec36285d700362d5c0928dd300b1038607083e31092436207fc0392059038656d8bbb177a00e48168d9481af15ac715824b01c21454289873b0aca054406b809101fe12d41f1861317760f0422b40d786ce15ac0358e9d0aa23fb42e585770c4a175c1398177056e07c2050c08903d215ac281825b1fa2028420a8b2c814307a404480a1005201dc06b822b0782096c7e885ac84730f8c01480770d021c0475b81250fe2003c5f584ef0a9e10ec1d5422b87c600a403b867f0cea07842b58c17001a3de45f540e387c6140c8588d770a9e0ebc1d580130b420eec2898d6081af19fc33a867b17ea0784014825b1fa22b6c5de80391cc60fcc6d08097078208cc11c90d8814315ac281825b1fa202240258e2b04962ed4289873b0aca05441b3861501420f04309841d096a038c0bb822b1776431c7cd80d684570b746bb40d797762e0406b8bbc81430224115856b0496159439d836702a238ac289804b176a30140f0845701422eec1f18090845715ac12585650e760d9c0a88e2b0a26012c5da8c0501fe0282076d0b120fe3582050c1e1005201dc341867b0cfe1a0435686650cea1a8c38080ed182e00345f584ef09f213c405040ff84961cec048816d07c62d5a050c56b014208ac86940a18c2a15ac281825b1fa22c8c76980a107c635dc4848d3f0a9e17dc13a8d6102961faa050cbbb13062e045de84c701fe028422a84010945094e82b90d883d3022403581e904a609ec0f789af1486296413d8a73078e078401683a1058a081c10487ab16462a3c6da8a8b057a28dc8688e62857b398482d8609009624d412a909b18f615646be80c5033e068415e42c5935e0f1c859425380d6094c04481e9058a280c10590ad09f6290c4f388f911ee0f9c1d090b71b262fac1e0867b001a06f46da8bf5143235644e1804b1296334c301838c858b290c4f388f711ea073c59189c302463e5433d8db503a22862129c08903d2094c47a8b23042a3d2427441e9811207a452542678096095463a80a7018a05440ad8e5313cd07a60f4806b0112275a0f4c1e90112094e19286e70d0a364c58b4221898e417a0f4c08903d2222c19283c715ca1b9c34282210d8a06f422d82151c6e419459142518bca3b5c1b981511f460caa11cc56b0ac6144c2b2804f0a06139430f8395088a385c712863d089d07a6016804b176a13ec19283c70dce322c34290bb217a2e2c08e8b6081af115426384a2814311542638e77094606442ee80d7083e154437c822b0e1e177c591408980d602240f489a2811300a404481e90a6a0614035823907823fcc12981ef04ce028405f83c304a21824162830f040e420a187c3ef0a6a061403b867d0dde0c3c2b483fd0992277a187c3c11fe60f9c187854e858b280410581df052308943bf425187823fcc0148a430a6a061415880770cf63194128845f08ba0a1a050c23907823fcc0448535030a0f9c4a5860307be117c179826707de125c1298029148601ac14880a10a9e3dd4333834481430f04309804b1fe614d40c28ccb1836109406280a0852308e41e08ff3011214d40c283e71296180c025825300d60d2a133c06b04a607bc11c83c1011207a429a81850786099c05f8db51426281c10581df0efe1e342a285aa84cf3fcc1f383df129636d422f845d17ce284c6e58419075508e604481e900d608e41298267058a36d414842c5805214d40c283ef058a18247008207041623bc8418a008523281c4e383f11e99099e1488db504cd0a4601483ef05220b161f7802905623802133cd87140d094e13d808884a327044f2872d141108e604481e90a6a061403581cf1b6a276c1f78f4d13a107a61e4825107de02245218239004a01ac133825303d207bc05f8cf90f0e0f3416241e984a207a404443379a9e0c3e28084ff1ab90b1651a8fdd14ad094e1338089047214d40c2806b039e33e4129808907ce0f7c22e845f0a6a06140e78ec90096081c1628dcb0086180c2428513090e005c27642c5840e1eac03581ef061e2a1c49a909b04aa31ec3048f751cc215640628c2f1afa067c15ec59b03e5094e0448ec90a6a06141f383df08be1174143806b011208e412882670a6a06140e783e707be33e40f7845300960fbc53882c5057a2a1c0f384c90dea1bb435d86690cca3b941318eaf14ca08cc12942bd8c1215a43c68861018a306c1c782bc858b0cdc35d86f503ce324454384cb05890cde53d8a71206a388c54382c583a629920f4c49703d1099e69482518792094411c808907ce14d40c2806b04ce0b1467c83df1b6a117c22e892314ee28ec5418dcb1cca353c33b909515321aec1049034858b14d40c288f50a8241f2133c251047202240f084fb122e36d451d4251847202241f38535030a3b241ef8db508be117412882871505094680d839e8473022413d826704720f241f783e70a6a06141288ec30516081c15883df0c1237bc565892f008508e61e4808904f6099c1f38535030a0b141ef8db508be117411c820b12f20cda11cc1e11d8608e41f884ef0b562b7a162c0251b6a2c946c38ad084cf022413d806b03de099c1e482c4871b))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3a070c04b1296095c5f08437084a0b2c15482ee81af089c02140a1808614d40c280a10ad6140c1f5822d07be3b2c2e885530b3e183447f80d70c8214d40c2854081af0fac76585530b3e14d40c28c1481ab134478a40a187d60b4a048c5030a6a06148588d6109d6158c11988a315ba2b7c1e48f43207d022601283c507461b8c38085dd207e2c94554404d86ce38c2021c08903d201340488919123629fc050860918ca089402140a1812201340448b230142082413d8a72814302240358091135e03540f0804d03d229fc0448a371646290c52c891b00d626bc48c827b14e636d454582af066e1a3c62b8a8e81230134044806b012223d430490ad03de028406a80bf18ca0a441058977040e071402140d5809a028440b83e707be117422f8ec9050d02860f4808916590246014804d148607a4044806b1646085404880a1215a07bc05f8db518ca117c22e80d701c6048c03d875b0d0619ec24484830d761ab4070903501ca15a46a7875f03a613bc6e581cd1272035434c40e595d207445ea40e192ee0382071ca4312c2258c14340d796ae2b6c5d08bbd02461e5c38940a184f60132048c04d01220f9c668806b01420f9c1ef845d08be3b2406280d700fa0a1a06bc1d31b6a0f9c12a80d681c3252414340a184b63f440e7409181122c8c10a8029009a290c1f381e900d6283c4c08b5703c2073c5d087130d061aec81a8bc103a63ca2026c089009a292a02cc8750c5a21da026c06b00b207bc04490ad009a028405f809101ca03840718a0281c302fc07080e31751038605f802901c625244bb8acd169e00e481680e081cb0244035805903de022485680a1017e2c8c0768b6102460392076cb23025e03960a6875a81230134035805903de022485680a1017e0f8c0148c0b0122285c5018a1904161e3403b877f0ad21a0450e87012189024602683e300d601640f78089215a028405f8d770122039410381c5041625dc85889430f1a155c2ad86051b223582072c06b017e0a42071c20b052102460448b3700b201ac05081ef017e022485682b10efe2c8c0268d77025e1d6c0858783012215a42a4878f0bca0c4c4418b1e812301ac05f8d7702161e0c158802900ee19fc33a86830d76022459183e31816140c07180e504c21e14119809106b5039618683130f023e743c740919e1632cc04840e392922b3407183c11cc5028602683e300d601640f78089215a03b40508a170232279c09281c9005201ec34186bb1406012c0e5856915b209a450e823306ee1cc439d816513ee06840cb80e51431072e014807b0d061aec7f38a1d1dca2b643f582331a8627da0e4c089164600a403589e7024a01ec34086a30cf62fc434186ad0d76280c02583e304062864110826719a231ec4fb800f02a2067c0cb81c90e920c343f0411980d6022402c90ad03de01341f180ed0142280c08c810881db012c103820b056221245d48b1f18ea09544a18c7b018a05945a781a1032e2eac09280e5898a1f9a050c08901422cda06bc73b0aca058c48440a1814201341f1806b00b207bc04490ad01ae0394076856915b2220c11987310e76059406281630342065c48481cb03e2049415587e683e32ffc5b3883510ee152434f41cb96c62f5409287e70c661fba076c3e304aa089485c40e5805201dc340870107c60f7c229804b169e04940768569163e03945d584c5195618fc3f98c75044a11da076c125005201dc340870107c603945d58fe7163e32ac2ee8ffc81cb2524764841481af00a403b86830d760f8c1ef804b01122c8c09780d7206a03942b48e5f15b2220c5c882330e76350c60887df0fba0c4c2a487ec81cb0224591812f07c6012c0358cd103e2031206bc089164600a403b86810e023b244a480d70ad22c7c7bf80e1882a2eaa06bc089169e2c8c09783e307be114c025820318f6054403883c1047102860358059021208cc02683e318160f7c01481ef011242b403b80d70d06038435d80a101ca15a456c80ec8213012c3988d63018903b60258b1f098a3d1c31f40e185361a6406280e081cb0f8c605804b175626540508569184e2f541198ee51ac62e3206bc3e307be012c044806b164604bc06b8f470189035e06b871a81c31c6c09580d782121d6a026c06b00b207bc04490ad03d22e845dd820b009a080c05f877f01ae2d5c092875b044a053206bcc0b0a961e32026c1e9011201ac5078ba1041631f433f86750cf62fd434186bb1302261401490ad177a035c05f8adb0072398c15783f31b420d540e583c116ae1cfc0a880e7009e08cc84b8b23206a2f04654804d0196039206bc1e9011201ac5078ba1041631f434086a30d061aec0f790ad0096035c5ab812501c203b42b48883184e2f041bb8233098a2e046a18c2f0fcd03b65ab812500962e8410580ed04aa08946a187dc83e3309c3f582331a8503b606290d481c302245d08b23206a08845e08b810ad209546a187ea81af012c0f4808900d6283c5d0820b01ae15a44418c2717820ddc1198d631701035e04481e900d642b45d0804b03de035c08c8d6281af03143c6405981120164525409187c603b202cc1e9011201ac02c8a0f01220f8c12d8fd10ad6081c10a8d3f1fda2c8c27f85010bfe094a048c09113860f8c014856b0a06096c7e8807701ae28646f28f4481af19ec50b80d71f06) (q (ReplayFast.packedGroup 6 0x15ac1168fed0a061eac30180e38a2637ea067c40d079a1e9a01ac0e30a6a061401a80cf01da010c472806b0246288c5088f891e0e13541f889f91e5a2712091c06b008614d40c28035019e03b4071813d11ca048c65380130042374c4ea84fb1d2a31641f884cf1395048e0358043006a033c29a818501da038c09e822f07d60f7c2318de711ca012c7648fc11e22374c0b8850f0a26048c2c486051d4e13bc1ff86f50cd2077c296413d8a6a061411783eb07be114c60588e50ad604f46f68fed0bba181482a85130ac6158411984a9095e12cc1df83b7002600dc1e08e73023605f451189e913f2271426a8153105505f60b8847d0df61bfc5fa86e1093a3bdc4e0417189a23b02071c535030a00d406780e301db010c117806b006603b44c58ca681db0fac2b58d3f0a063792071c0cf008600d403580e301da0f240b88ca70026005c78f8ba315ba00e473286711e3a24420b8c04307d600d411788e5019e038c076806b0da60f241ef84631bce14d40c28ec91f823c4428785130b12181475384ef0a5a1c6433486df0dea0c941ff8b6d178d03b6071804307d6033c1ef8de7006a08bc29a81850ad637b47f68605181e144c2b18561046612bc5f080370f4219cc33886df17ea0c9424e8adc81c7009402180cf006a01ac07180ed194e004c6e981e11a763c7c55140ed80d6010c01a80cf01c607bc1f583df08c6379c472822f0a6a06140258ec902e23c4428785130b1218142aa8ea701da156c2ac84ef0836166c39d84b109560ee41e081e10896039c0d6805b03e619dc58f866902f9038e1f583df08c6379c472822f0a6a06142b58ded1a7e3fb428184ef0c0a162428985630ac208cc2578be1076e00dc1e081e10f420a3c338867517ea1bc424e852e819f01ac06789d900d6010c01a8535030a070c06780e311ca0a140e38a4713a9071e7c48a12819f010c01a8535030a01ac0e180cf01c700cc65380e1879a3b2412a85fa819f010c01a88e5038601ac06786d301c23f040718025078a34ec6948aea81c32cbc6948bdb172613547c440cf808600d447281c3004a071c7e080e1019e30d455140cf974a033c56541c7808600d4472806b09ce239473381c307d60f7c0f781e1038e02340eb41c7845e20d41f5855710de071c422833f066236620e1c8e521b102861f583df1bce15ac1168503039500d6044804307d600d46f38c0b014201ac211822720d6243400d801701860efc6cb84dd0392065c25e41238086207c0358a0113e200b427d84d118b102463c68839109601fc3f5831706220c74423885310fe0b6c19e4057844e048a01ac08900ae028402183eb00d602440e18033038a0fac1ef8535030a16041e68ff30f4e2fcc2ec85d1082e0aa401982270f4a365c0d389d1006a274a0e1c043012204661f583df03ae0fac1ef822718263a9c2b48d50812302240508535030a010c03581c3023202420e1c06b0142015c0e786d303be070a0e7c06b0142015c04481d10086073c0e9828503d23e2450841e9838608240f4837104d21aec37a83fd173e0fc44e341e9942a291c51341d382620fac1ef8535030a15a42728503044e304c6cb8d990526167c009810f1ac2144c5f083bb0ac210dc32181b483a326fc4ba8a08839f01ac05081ef00ae0224061909d050a073c1cc84e71b66213a0e7c9f913ea291c4fd41c39402291c50340578142010c1f583df0a6a061403580570112070c6f3822720d624340a480171b2e06a40cb80d79e6a23fc06b84230aba38ca0a4c0c30292022a0b3c1670c4612f20e5c8ff01ad070e02183eb07be015c2c08089014201ac0e18033039615a46a881c50a6a06141e68ff30f4e073c2ec8bf2839f07bc29a8185079a1e9c363841717e6151415485d503ea03cc0d381a903c2073c02c84c9099e2c9c01a8bae80b3016442741cf965600d458f41cb8086070c02b83eb07be089c7ef801b1d9617442368407079a0ee20e4c55f19c208020e2c0c30e3d070e02b804307d60f7c0e185691aa2075c1138ea68387015c02183eb07be075c60940ed80961cc438d855b1da9035e2a986d91d95015e03580a100ae010c06b80ed02330464091c1f501e604c406141198a8a34f2076c04301ae0fac29a81851d9242c469e40d780ae15a402183eb07be119c050806b0112035c07240e387922b745d18bc3178e00e42d740d7804a0f1406b80e10da634ec07140e59bde2a8a070c3c5004a13ec62c8e950986133c1f88af281af13ec7e140899962010a02bc04307d6035c02b859f1819015e070804307d60f7c2818535030a035c05080910112046c233802500d6358427583650ac22424072854d0c86173c633808b0026030c5f083bb055210dc1e081b502a2043c02b8b27215e0fbc0438ad51d0a2b5a072c3eb1819038603580a100860fac29a818501ae07bc2778091011203842cf85a50aaa081c7e181e11ca22cba070c043009601ac05083eb07be140c29a818501ae07bc27780910112046c2338d6109d6252c5f083650ac615842148437085e1094484843519b20aa417786430aaa081c7e181e108ea2cba06bcc130085024628183eb2162304a044c50300860fac1ef846b08ce028429a818500d6035c2a98ecb09de167c2ee86d903de358427583650ac6158411985990c86038404880891f86070c071cad70412) (ReplayFast.packedGroup 6 0x236c65e42a780861ef2149c2070422360c5914291801e2faa11dc0310762340c59f418b85be0a9c03340db9aa6241a048cb1b1672062c048823b1792036c512423b8122062c0c1c1df030502460488b42812f00ec01e835104750246148818b012e07bc0ef83cd0d8e1e9c6918513173a2c9c1088091107207e42b142919672062c04b81ef04f6077c05f83cd0096218417983c91366289c47e84e509ee2b6443c823309d640246db8e248317025c2c6818a84c30e747cb418b96862ce40c58097073a03d41e884f70f8a22e405783c3150608b456f418b812e163459c809703162f7c15d8a9718862bc41e78045133e0e1456c84c104660ee47fb825301ea2cfc2b285c70c322fcc1da425387a6071c30f8c82831700c462180f507a6062c68f8185008a08b44918a9909ca013c1dc8ff7167e07b42e38393076a351c330422d87e20e1456c8d9304de1304119867b001a06f40ff820517ea0254118833302a20cb40da418b87a628ec579893d127613940228ad904de08cc0de81ff07723fdc1188421071e17c41164097812e2d0a06dc081004e30d4578409796720a4406d809704c20a4a0c1c39d03de0b3a06dcb8507862aba04bc09705222ce465f839d09ee1f1415882ab04a6226c03f880f0306062c0c6882d0fae036c45642ab89ee0aaa158c4f7005e230c15584df1c9e1c345e542ab87a222e41e18adf178622f456f8bc305373ed44898b5a8523025c12b82910527030c13d4291812e0a3e1e6828d8d8e1e9c4ab82f284af0f947fb8800812f2d0c59c8097051a03141478a8304ae3b9c4d9428f8426242c5098d2b184e3bbc56f428d812e2ce41468a83078621ac1e887b6851b2ce404b890b166106b61e88601035a0e241bf81c6812f025c143c0c504f707bc7f44273879a39ba12cc2591855025e04b82678182300204bcb3907a636342878ff704ce2ce41e9803119e236342878045077210847f98ff7009e01bc04b81c9038e36e40ec82eb059a0b8c1398a4f00de2b6472082330982010c2b283b501163fd2139c4f7041a0f5c1fa82ad0bb61c84391872714d62a4435586eb0d461af4003852b20be164a137c21303be38a2133c0310742077c27b8d250a5a3e341d4426181022cc212fcf250d5e001a12bca83010228ea129c2070422360c59341d18ba2109c32c81d107bd090e00883de847b0f343094239841a088c44d422f8056084c77e882e845b0f3c712422b83de42b4440422787de13247204225825e41e2110cdef1359082605f820383de42b43c641f38f921eb419187a282d33b240b4417188de05c20f8c25b1aa503a60c480e8811716dc045419d88be427a06dc19d01b503a616880e883d30f1c28b406b964e01ac59141d789c203d439a845083a703043de41d18b6e17542c48407080a11320d6c3d10519061602283d11871010e0218185035a3e045c641cfa01a3df456041cb82aa2b7c5c2815316b505568068abf02aa2aca0e4c04501420f440278e7e8293011405083d10291071e02781c59fe605220e1c62f0c5618d444241c18f5208f43e1863b0f9906b626684c51715061626a8e6709922e4a0bec17d098a133c5d5417d975e13245d4415d9022132c77c41498f723784165404380862cf2091c1230f5904f66668b2282471f1c31887ca82331e4c3c8879c81fb1f243e386370f59015e027805681db057402b4097812e3b82070c8070fd6097c3fd40df8c5e090c43940d786ce2422050c5bb1d79025e1b383630ac9022e2d08c3c8113132c4fc406b8996130c5be40579d3e1ee41dc40439d6233b201ac043006a015c03580df00d6010c01a80571dc60fac1ef817d0086366c01a405784b63f44091403580d600d44eb804300ae00d403580a10112329c01981ad154902260218057009602247e780e081130224025804300ae2394117803500d6028485681ef07d60f7c669825518f6005c0e082011f620c144678ebb065e12cc25585090b3642d2044c043011a015e02180970066022402b8035164601ac05090ad03de0fac1ef81c5044e03f47ef87a51b2e34e4855801b0382069c0d182a901160f047f987a7077212542128ccb05de1764184820081170f3404540978086028407e808900ae01ac1f583df044e3f7c0a48017201e365c0cb81a90232379c06b408b9066213418f884280af0284044808b008601ac02b408b808603f401a808900860fac1ef8467027a0284591808b026211a4235806b215a089c6cb8013002e2444119809707823fcc1dd85130ab61624609859f0aa9025e012809701da2b6a04bc03907e6398c343809681db2b3427d82091bed022e035804307d6030c113900f1d66022a050c04304b63f446f680350142070c0768185035b38ec59640a18086096c7e883eb045a3fb42e88d3f07be02840d685410c8106b6021825b1fa2028401a8ded07d608b469f8fed0b3e15ac28183df1ac2373428985630ac216640c28039046604f41f980970d1619d40d683c10776004c6e7826f0a4d06b601c8c16830b00d4552413d804a2b9c5928bbc806b01ac0218535030a00d4091813d01bf08bc06f90cf10aa182400980171b36030c488855b07760efc2148c1a827b010c29a8185006a048c09e806b07d60f7c771817d88be0fac1138fdf121a005c061813f1b2d04f60218d9b0069048e1f583df1b6a))) (q (q (ReplayFast.packedGroup 6 0x31461781ef10e1094e1f78e4109860a2c508408b89860fbc3de84e503d226da02fc09100a6022c02f8081041a0e7427a825312322a3c48d8f3911360b3c03080c104620e3c13942538122014c045805f073a02041f6825304f721ac79c4253841a13a434186ad0d76317c27a86170782094c5e889931322077c004826916460dac139c4e50411094e10684f5074a13a42068617078219ec5528b3d12a625447c183df009e0b3c07a8ff709ca114457e81ed0b86358202fc3ed14fe2eec6c986830cf6317c35d86ad17ea017c56d8f8316ae0f7c1378ad9001200340de8233164636847258ea880bf29fc1ce82cf04de13dc56c81bd0f8a08cc77a866b07be02bc02f8e4b1a6605da0d8c4f50f15062e1f981b08117014c59689d71cea292a029c08b0122062c13980530066371c1e78c01016a0bfc1f28cef19fe094c400405384e600cc6e380910316022c13d8273079a1e9c36385a500660f9402981d11689014e17f87a7081a030c61887b70f7a046c0f7843d12fa1e343ab8053144109ee045818b01222d1427283cd1682130c45a83c913b909ce1398cf1050e09cc20985ab079a138413d80bf05e613ac6818db708a2068c24842ff8986132c5ca4273811629440458b4103160264048426787de3902104c04507723fdc21082088363008c0d841f7879a139445a41b79aca03b40db408b8116095c0fb425389d63d44213842b116a232428d88ca801308447354003800600241ed41f7811600cc6e3808b031602440fb8267018630c408d83cd0f4e10344be825284cf022c048818b173a0f3436387a709de103412984c304ce17a4792870308f1099e0f790af21322caa129c1ef0da60bfc43041f7851e022a0fac04b00660f940558be503ea1cc438d816103ee10241ef40f99e4a21745f6408b84a6022c13980310316024418282730062371c139826704a6022c0c5809107de405c20e830f0da20ff437686650dea1aec3778c511b5e01bc07c8c9902a212841ec82ac84cf094c04582730316024423782670122062c2618273079e022c03783ef173e1bd437686bb0cca0c3410680f9a02e10941198ec904c6076407c8ebe860b371c133c0c100620c3c0e9c43303a5094e045827304ce09cc1e782f30a1e02440c58f4b0d6a1bbc38c89971b261a0c3568c5f0426077c56c84f71cd609a42a180eb85ae14aa045c2730316022c04840d383be13dc00680010399022e182808b041a310c018818503b20fbc1fe86f50d76098c13483510dda19943778c5101ea05fc02883a104a61f5444c80eb0462423c18582ad01a60f641cb425389ca294a075c7d511320b54118830b06f6034c36b8e8d0d2a03aa045c031030a03d467883cf060a1304261891d152a094c1c98feb0b8e108422886630cc23fdc045425399e22474129430587de390426180f5188608b46788aa684e7062c0488305061203141898273136d0c4e06283ef079a09cc4d384cb132e1ef437684df0cca26c422a8da31342055c1cb430f899640da184c09103160c14062830904260fbc1e687b7079227fc2658e7d0bea288c0108dc68613084c3cc806f079a08c4139830909be422c300833b1c490c261f78e410113130c0444305831602441848305061d0c4627b8df4861f249c49283cd061e2a546e384130b5613840098017009e19ac1dd8e171a061142187c9b703ba08341f784c3173e1bd437686bb0cca098c119830d017e0af2182c18b061202444ef83ef06090c363098f410e750c26048818b03de0c2420982c3046208340ef883886130f34272830d042607bc04c86d3107208c41c78308861b07bc0ef886110e2130c1e489b0861307bc04c86d30f1a218405f8fb704073d94101430584263f2217fc3c913b10bd61e489c4859b100c80842ab89c605041c782d91ae20b0a115c08b08a1062e0c58b3a83a33b2479e81d0841317c471242039c4a184c4a584210be1062e0c590ad03de080c04883cd04121b0c36387a71a4615fc2c384eb05fe149c27285c708560b3443683bd093612643dc881b06ce08aa104c18b215a07bc101820d107208c4104841305862cf2104c20303160bd4547820904de06f415542f5a15a07bc1e6820d107208c4185817f09ca0e3c1668853060a0bd4434820900960bcc24a89570a410c161068a89142e135c61384f70e2a0d44716866d05aa0dea17fcbd1173a2c8c30785e910fd0bd623984710fd60d0443f42db825e0b6a16fc0b518010b76168870685b731b42ba42d989c618047d942d18af6390a0c5c2030b1a3fdc1068031040606140ec804507a603d416d82d11be601441d08d2318fe12540c582dd111a226c44b87d3113a165c1e586e905b10b765f9823105ba0bfc547826f185206f47df42dd88222fcc1c785f10cbd0b6e10183d301ea08ec22882d189ca2cf2166c1ef215a21c2101c2d104060b320e8c04b0c260bcc24a8427085a13ac0e885a884070f343d386c707ca00cc16d80c304050b6e20b83cd1d92012c79e861305e6125421684eb17e6074459e42d184ae0b32167c4f705e90b3616680c504050b365258cf116160b34206821301220ac459b42cd98022c2c04880c1079e01141dc841d00620ec42778213166e131c72c86830cf6317c332853d07ae129a162c1e5057b07bc3c642bb837a09ba158c4550256131c3f942ab84aa) (ReplayFast.packedGroup 6 0x14a09dc257018604ea0d6c001162a02040488001022e2c5c5828305153d067620e901882f702345a641399c163dba08bc05300022c7c048811700660f9458b82df0272371c1e68a050d8e1e9c20b81d1028737bc567413982722c5a09fc58107bd04e616f83cd0f4e1b1c26184e503ee07bc69188710a26147c4644117822e02440008b1f00a62c5c7e8813902f625cc5d1813f033a02ac398824d028506765008def159505ee58b817b03070fbc784417b940a0fa412141398122000408b8139162d050e055871b1aca318a09ccb1509860fbc0f489d0822f1634029c001148a045c048806100a6000458f8143018a04e430084df02f6104c1e68dc70b56004c1dd83b91a0610941da8663071203ea0bdc3ef02f6132c3de4139827204ec1e681811cde281209dc3cd1cde27c209cc13907de060409d413996e62ddc4f8802b078a04e20a1c11700c20244000814315a633c458c8b05030304ac26583ef1cfa3a84001d0790a72000a0a1c0c1028600c4678815d03a505ee79f8b7282870fbc79f8b14827313d46244117822e024403083ef00a6000458f817b027229d4261818114e20f340bd814314e906060f489a882f70b0c16c84950556012c05f41398002045c048806100a604e41e68b19163e050e1c784e51fa2130c3de8203017d04e60008117012201845698b1f09ca0fbc05f813902773cfc5d1413989861ef208bc0530002045c58f41278432402a08bcfd1071e13941e88f650411022e10c82910fe101860008b1680a7000458f80911626014c0308b17022e022c062821720f5022e5898cf114e2022c5b94117822e018458b8b13024e085c7e883e109c6104c1e685ab088e06741188799017e0bcc2758d03002a068c2d4412787de29c47e58a00822f41cc03040cb8b720ef2045cea31e09018658b8a451626018458c4053800202440408053162e032c53083051461014e000809100a6032c5224053812200045398219163e014c274867f0dc2022c60f8a0281172c4c0408acd14e605845a781350432138c02289771fa213d42df83a5078210341dc849108423fdc6ef405f989613a2029c0010122017c0458b130196298453a812d00a5022e5898ba914e62dd422a8219098e0b6a02fc08100022c7c0488b170116017c58980cb146229d452a84c3024e1bec18040cb87de3cfa045c09100022c5c49880cb011629d2065c3ef162608645f480611409017e1d083ed1fa2017a030c5e90449017e1ef850308d211ac02284e501ea0f447fb83b9009e35842128c810b8232bc115866280a717a483c400180a6017c0008b32802b137c247400186260004065801501520fa4619814319a10056065818300be00040298091007e0fbc6c58061002a045c26589970dea1bb433486651c82295c71e841d077e184c28783c12079045e03781ad171100566c58061022e00544cb86f50d7604ec10687f90f3200fc09c809d03f9005610683ef0029045e030813b08c233ec17e8d78802b374400a84611f1e0bf4639813b00de25945328e0107820a9404e81168273029c41182330301032e0c18001019633ac1f4805f00a6024409c817503960f7c1ce8453105a03bc3cf84cb132e0e5c376413981963b8c00040cb8306017c0008053041a075406081390f32076c230813b19f631cc17e8dd1019605ec1b1820483b705d40e5877c81a3034463941d580c2075422181ac83ab2b8c54381cf81ea08b2030c1f100c106c627b882480c313dc030418380a6017c59641618e5a19ec4b740d181a2374202fc28700bd04e6118820d0f31017e59d805f0272014c0d841398122014c000805f02722cf20aac20d05ee0034137413989be02041ce84f504f60a4c09c815507d211843cd8493081a177477f8de2827304e40ba81cf03b61dea0aac175039e20b202fc05f00a6094a02fc05f167901861ce82311135017e000805309ea0e74675820d09c63ce444d82310c02110c1c7875f059e0184104400180a60004599800100be2d0206ccb111c32294202fc091148e2cec000c0530122017c11c828b02aa03645c189970dda19945fa86f50d7621ec1f7820d0002284473c81dd15ba3c640258bb7011a2d6422c8eae80032e0c01780011bb62b72000c9970dde1aa4767800d00022f143d740d9930e08342c68a11004a077461a8add0156012c398871b0f321e343d8824d03f207540b08223052a03645db4155812208e4145805300be0c240c1802f1bb60e741f78155157e03bc474820d062e226a0aac3d102a9034e767820d01a505565cf86f50d761bbc3548c510dda115426183971c160554046800916f50c26048823900a6017c1848182862f088c56a4309816a1d343a583db005e0214184431380a6060a184c4c30f7a0e743e285370f921394307430587de0d3a145c239050f34a404841b192be42b40f7839d0361094e85681ef073a13d443c423980a62cb459b805f00a6094c1ce84f50471094e59185e9042213f41ce82cf03be094c44d88d311662f8c77588a10642203a129c4f50f8a1f242bc8f528443324c3818f2480bf094c110805f00a609ce1e8839d17dd094e0298a4900be02440298099165d0886029822112623ce2110c05f00a602441398253044228d2129c09100a6094c02f42738096094c54089ad041a07742618b9f0dea1aec13182330e62)) (q (ReplayFast.packedGroup 6 0x5f2056c04b015a08944c58a6a844b0f34309841d04961cec0a881e70e161bcc7de421f8bc241e2107c01b1ed50366125803519fa012c05680d914da083c4c58a96841f0f2426883ef1c4208263768665079a0c3206cc24b19fa012c056803501b219fc10186750412262c0f4c03503d22dba104c73b006a05b45a1420389860fbc33d867d0cca1bbc159830c81b3008c06c41e9879207843d0844108ad079e1f784c31d1907761f285d1091606c65fc8706810b37bc042416782ce0f347f940cf8c3e186431e8bf31ec102160d98085019e06c40f441cf84360b6a0d8cff11fa224141e683c902ce04ec1fd86f50de219a433a87a1006e0eec287817d83c2349a0b3c3cd009e13742118d1902ce144c70b86210bd5021606780bd010a05f40fb83f110c600d401c83cd07923f6c69a8e1114be054454b84670846346425f85590f6d05f60f384d1006a28f470d867d0dde00d41e683c91e5e389c3da8af509b62bc2042cdef019e05f404287ff0d06317c10c81b0810b02f451780851466073c0128fd909ee078437786a91ee5073e10382411ed606fc7ec8e9b0dde15b437e8fa1147d05f60e78a2d02fa2bda0e7c46f03ba0c2c04288c1198e086c0e740858bd228bc268808483bb11bc10181dd0bae2302101c20303ba073c6634203843207762eb8a32819f3444067413f87ca0f3436387a71fe6348c0fe813e819f07747e880cf1f8a0fc41e483fb0dda2fd415783cd1fe607f458740cf953a13447ec86ef0dfa033c76e41fd879a1e9c36383e51a32379c49f41f98d8e24fc3d341f7806a2c420f4c0351555079e01a8ac683bb076c6f78a9a83b70f940ebc21f04e20b4c08583de836727540d980e59bda03920eac2171a1106ce0d98a48810b085c0968084836706cc4ea41d39c5e19f4377868318be13dc4128e14836706cc07241d19bde2b820e7c68318be06c60d88fc8836705f401a8cfd1fe22e1a042c3c9010906162f4872482fb386c33e9026829317641ef40db89ea0e7406d87db00fe1dea06dc39d09ea208205ac06109ce0a9a034c1df09ee3baa029c5430a7e13bc1ec8ca1076100ae029806100d200aa04cc2a11939017e097820f00f21a0c3408c5f0e0204bc7928fab1fa500ae01a802b07a603d4029806109ca37cc03e804f2032109459f8c810ab62cfc1e9804f19e21634018818509ca03d411881ed0b8e11447fa841705420802015cd8b00be2c5404c8d5700be00ac5224099813200ac02f906114890266015805f013233ac52240998366017c589802b148a00bc05a80991dee1b8437883fb07e21da406d8ace81330f0404c402b80be2c540d9805300c2017c03e802b039e05f40a441cf849e2c4a015c02b00a601a4030402b80be06cc01a83c3162600ac46e8f630ed2241c56741b380be2c5a0d6ce39060d05f607a84e307a237cc1f385fd0282416c4a781b280bf00d402f805300c2052667580690462138c02280a100fa40641e88ff7084a013c6c68c810ab2156c0ff8017030a07b417581d70bde197202fc58d00be02bc02987310ab60f44179405f829229240a48aa3029200d402f81cf166505260a490db00bd052602f8d1d0a1501a603e83d11b1a15642ad806881330114496405f8b1a017a030c0350ae1017e01a8053008a0f441dd855b0ab215c403e806914962c8c02f806080d301141e883b90b7610940278c8109ca10841dd8ff701ea17c47fa85c10b8e16240a481ed05f601a41b482e1032e0d1a02fc20b164613a43418c5f00be3ccc59d4061977e2eec71784f70d06317c792405f8d5a1aec62f8009179d014e01a805300c22c72029c05f19e2014c0be805f00c20b7c6ec81ad188629441c28aed01322bc20d6c4cf09922f620bec0611675021679d87b307b233141fb406180be0b7c02f8cf100be0f3c6218053010a018401880f50d9637640be81ad14ea04ec53b85e107fa115437786ed0dfa199423c840d18ba08ec2268451083a36340d7849f09d636dc45d41ad843200a471788d10cfa2b3c7528ad0810b2c5c030c08500be33c41e98c4301ea0184029820d1d7e37640ec813b0c222a4426483fd0dde1bd43768c510d76199413484c909ee40641568543083a0f64316849e82770fc41f78a3a810b017c030805319e2310c07a80290e0a3b7c6ec822d15d5018602f8cf1166e014c1068a4b1b2613dc776868280bf16340308b1d00c22c540308a4500be014c7af8084822f13d462c408580560f0c14f86e10de2079c6ec901c80c3018402f8053010a2a146ec822717910216030805f057e02144ba8a3c810b00ac02f8061057e014c6ec808515f62bc2042c20b0651018604280611491021602f806100a602146ec8117015e098208bcadf00523b7a042c1cf00bd0186139805f962e017c01780b5010a017c6758061179e014c3138b230bca33ac307811680c3017c05a8061005e021208bc0b50f91018602f80b500a633ac3138b230c1e283202fcb3b00a604ec525806109c2050402f8b2c80c3045c030413b9496014c59185e300c3018459641178bc22cda02fc21309ea017a048c38706fa0b2a030c4f5045d014e6ec80350003000458e806100a60a3c0d6406180a606b47dd80011632000454f81ad00a60244000811700c20f343d3840d027611540ae81d1018630c408d847b1c161bea0e8c1ad04ae) (ReplayFast.packedGroup 6 0x411c564412780062a9c01a8ee7168103de2918aaa819338ec001408780060f147e88035019219540438cfd01ee045e7a48e1a81ef00d47d68b10810f0f1401a86551f5a33f407b808707de2f6207bcfad006a0f1432a8cfd172a092c39d8ec902da05bc7888b4b0a2a380c6d8867d0dde108c79b8bdd0ada136c63583910b8e412a064c003019200d401383c501ee049c67e8f87022e39ec54b412f9e2629aa093c035004e2a4c7898a9081ef00d452880f71bfe092c01383c51e22143c60f852309ea22942d986e507ae316410381d918be1344267853b14de41448094117804e0f1408b40f79bfe00d401383c5152629a47888f09183e13d428783d70dca316462f86690982135429d8529152a17742de8c76819300d400180c914a204ec78440c98006032401a8a51004e0f1482384fb07461b843788f2f1d1e28fa064c0350006009c51c8e8f1525021e5ca80850b221bbc33e90a31c05000e04389d10006021c58a4003806a0324147800281cb14d414740c9810e000c064801187c2012c12a8c7507be31ec062801100c2330a001c0e51f76021c001814281cb021c05f81ef0792078432240c9810e000c58c4087810e27540438003019200cc6e389d88193021c0018fd113b204bc01a89d901ca268c06489c9137638bc33e86ef132e20c44e340c9806a03244ee40e5937200d44ec83e107e2268c1e68dc7082616ac41884e11cda013c7f980130042024445b83b9077610942898d03076a36dc07b8e171c8a1244122838103463fd414485591d4207043b38a29144e05844f740d996923daa064c83113b6273c2658126810f021c0728fd11f7600d41f281d7027d021e06c8159010e00d467e817d1fe22e1c5e483c91f7238845ae86ef0cfa0324663417d809600d46e9908882b3021c06c800319fa00d40ac8ff102422d020acc98b006a3fc45888b431f722c0a064c129210d021e06c8087006a3fc40e8408781b2000c7e8815907c2021c05e8035079a16ac6e385850026005c1dd85131a0614146db858b0b4e05f412083df1ed608142308d6f028a33841ab80c9069a1d943b087750eee1dcc191852482fb3a1c7ac4159806a37bc0ac4087810e138401a83cd0b56371c0278ff30b0a004c1dd83b90a26340c2128db70b52401407b8e45034a068c1228f711fea0a042ac820703823d645564087806a021c0accaed05ea0c62043c167006a0fc40be8bd907923d6401181e1042a021c59481590bae2daa0bec2191eb104de70b904281b3000c06c8137049633f4532818115060f2401a8a851c421bc433a86f50cd21bbc35486ed07de13dc0128c1703c205f400681cd0a1e3c04103821714ae250c53d4181806a000c06c8a85026e2a041e48f11195a143c11283a8826f000c2e980d981b22934097c3e104961cec6e3801704960f7c7b582050c9a35ba090c3e11d25032e26c874e816b16ec0654091828213842238947081d021617f8bd8800b0c3c548400380062744002800316290016001846f000a00d41e6898b05e602441468035018a1cc42ad808481230f34027894b0c260bcc4c58f2b03ea3f447648c6302b605442108425083a00d457c80b5012204840d0819702460004267880a824701842ac85c718f1048601a87310ab6157c00084cf024610c43de40b5962602d4377870903ce29dc5d9875d0046061470e40b58eda2c4c33e86fd198e29dc52a8a7909860c02042c0010c4e02d2002c0031bde2a7a001c085036604dc6f681b3010a04dc4c5812f026e092c67e80350242000c0e9804b014e054401a8a2513da080c70c80051ca61a7434d86f3045d000e237833901aa27f457b89fb07de080c75080031a1904862c18cfd01aa012c01a89b3134a26d44d383ef02422e7c10f86ed136e19942b68eae825f04dc2eb8035049633f402580a702da06fc2378181025e17220c0ccfd01aa00d40d6818113b906fe06a89b307de08245cf4181839e060459341ad93e6073c4fe41379fa206fc688813711c626ec0d69069045203cc08d83cd03fa1e9c12489c6835b093447185e9025a41e40fe89c6826f34440d68229026e03cc08d83f103f20ff437786fd079a1e9c7f9840d03fa160c23d41ad87e234440fc803503b606b20fcc1f901a9093601a89dc845f1c2455841bf84a600d412b80bd04e609340df81d3137506fe1f885d704823dac10e81bf1d3615b40b8822e849b175c126427384a626844d3891304e5095e7e88253006a09d413d89c91206095a13dc16704f6240c4ed427b82ce28945cf86ed1f06175c4f642759fa2094c4d0827502ce26ca13ac455173e1bbc376869b17ea08742eb8271134a0bc40ac902e84e7175c4d2426180524202129c03504a5095e0b389c684a7274c097c9a3025e277410d85e900f2093e3418c5f19e508ee01b8c68835b09340d6824e83f3134411d88eb079a346423281f8835b0ff437786fd18a206b2127d06913e6244c4f1424d849a27220d6c481035909364fe891313d908ee260817115720c6c1e68d190c3607e20d6c30115ed02b6099838b043a0bf405683430b4606b211cc4c313b508be01483fd0dde19f439c89cc835b06b4305422d988a079a115c27504f20bba087c10f1aed089e1e68d0681b337bc51540ad82660d22042c1b3010a33f406c8ff1015a0f34179850f07923f64112c6f50cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe4010402799e2000a012c2190015008602283cf1a35002e72c867d0dde13441fe83d507ae002a008cdd90005002e00180311cb204ac72b40038006009c00589d48007000c1eb80110bb60322001c02700060044064821300e6096c29a83cd1fe600941f08dc7082616ac4188013004216d41dc83bb0bea10942898d03098236dc2828451200a12342be85a7006e02440d281a304623fd408c8766806f031407d814505ca048c07e8000804b002c4ec800b004a00ec01e8239004e000c00880c90426002c0b38c6902be238447d809b11ce00dc24e8bf71a1900f626083cd1fe6002c03781710112187463484231a320c6c00984b70a260f747d2403b89820f347f9804f004e000c00880c900e6002c12d85350096262c30982f31296022414284250842189c000807d0ab6156464080a30e76066c63185c70246197422885a10131009601380031c820046012800b0022268c0198dc707ca00cc00580c9004e000c12d8535007a130404482850c4e0f3411380010d8e1e9c0278ff300fa169401d82a91a4607bc09f851302621474495842d085632040da82ef01d900f601e800b02b2009c001825b01920ff437786f518a21aa435d803b00b60024505405b8192009c00183fd0dea1aec3778c510dda0f94019800b04b614d406a8b2711e623c410681ef215e13dc66d826304d2150c59583cd044e04fc36387a71c1616944f982d70a3a13942158872807b002c0ac80270006096c4e389c5098603544df803b973a0682012c8310022002c01289a107e2237c0138003019226c401d83fd0dde1bb437e8c5117ea0f346168167003600dc4d3849d12263c3c11989a513560bf4102403b8016009446f84d102ce269a012c3e5195a032429a802507ca302c064853500de04fa012c3cd1a32059c36385130afa1412008c00b01ca009400889b0804b262c072800b13660fbc06480270006096c2618b9f0dde1bd43768c510d76199439e80c50096096c0f7820d09ee077c2a182630bba08cc617830d1a8621bc1d384748017030c0138003019201a41098023185619fc33a800b03ca0f244418d2b184e32ec02d82d5126e24cc04b400b8192009c0018069185619fc33a867b17e21a0c62f80230426030c012825b03ca0f244418fc904b2309c65d805b05aa0f541eb83ef0e4a08cc1a8800b007600f429e86390e76059408484f302a226244c68b5b00e2040c3648e53064e1d041a940698186009401385d3004a030c01383c90006032403480cb02fa2a0a065c025004e000c12d81651e22157c0654069804a030c01383c9000603245408069150606145cf40c3804a009c001825b03ca0f2406180bf079a07bc3c340c38792009c00181e5004a032429a83cd009e252c3098421084a0bcc764825b03de06043c3807d00c2156c06284e519021cec41e884d02c63a7c12e8123046220ca034c0270006096c68a802580d2009c0018025186901a603480c3004e2a8a061c0331b8e06b41e480270006079406485350186096c0f783cd0d8e1e9c0278ff3030236045fc8d2300fa0184421886509d604fc313859512560edc0988c81085a1f8c42680e90fa1030e013800304b607bc1e481e500d2030c32241ad973a009c001825b00d20686061902480d3068403480e50792009c00180c9035a3c6c0be83e9004e41c45c241ad804e000c0d0806907d20f240648cad030a009c064800303e20f2471083fb164e0f5c8368851055905f61f7818507f501a6072804b0342009c00181e50192096c29a81ef073a06b479881f116f613dc5c185e90f1620dc0be806900fe0c843f441ad8792009c00180c9030a009c064800303e20f2429a8fd907f62f145db83d70a7a214483641a181ca009c00181e50192096c29a81ef073a13dc1068223106d061637886750dde1aa40f2820d004a0c4207cc21101f1060e10682ac81cb0394064418184b632220bec20d04bd03e6474812d0f650356064802700060ff437786fd18a203e2064c24d019200d40138003004a30d455540c9806a035414780c881ab00d45288035004e000c06a8d2b155505be12d82c481ab032401a80270006096c12a816502120354008c0270006096c00840d58792082c63e8ec30cfe0fbc33a81e917b1032601a8b33004f25d401340879e061732013c035010e096c04080271371021e01380c902de37b44dc4027804e021c61a80d481ef13442658aea81ab00d4013808701aa096c04080f681ab021c06a83c5004e108c73884f503ca00dc78b40d5806a05f404340898112035450f417d84b642820b8cec102e23dda0b7c08700060f0c12685b1134505661f883ef138d050e30e80ca825f00b474b41278bc6085c22440c9810e274205cc3f107de407a043c0350006021c0408b1d004e3a3c54f4087817237b401a8003010e02e40648127078a04bc5288b431f723884377867d1c0604a45948fa7160504be0c18fad149d049e0938cfd1621049e7d680270e5202cc09740c981723c8400140b9806a000c05c8def024d02e60438f1b00060f1405c80350ca902e60648a2a810f021c6f6803501922aac0648003004e02e47898aa8824f009c07bcaa907de03da05cc003010e049c0648143017200d401383c5074203bc1d186e10de23cbc556856d1e71050e00183c5004e0e8401a80ef07461b843788f2f1fb2) (ReplayFast.packedGroup 6 0x50c5d2401180163d7c00a80111fa2002c0108003008a0f4405a83f11c5e19f43778f910d06317c014800509ee23442a18997098217745e59019009e15b421283911c49008600583f11c5e19f437783fd0006002c0088015000a0e747e883d11c5e1a0c62f8029098200845c2879f2046150c5c485dd0ada389444d82790f89008600180bb1a2613dc7b48794802b0864005c011002a008400583ef1de100b608f80da801713d401b8003057e00141e1802d001600ec557901e80770f0c043803a805b000c01b83c3007600bc0168e4f007900b60168e8e807b0014386901e8077000c0158aaf16f100de01b803d00760fbc1e1804109863bea020c3ef07862c342658efa807b13d41e18003057e00f2005c00b15d500f60058aa8806f000c01780b70d95008600a84fb00060afc008813b025d005600880210082000c017825b005600141ce8cbf07a200dc00a805d132e00f437786a900d2019c077820d011a088c0ba81cb1041019e4cb86ef0d52034a02ec003008a096c01580050f3e2e0c10681df173e1bbc37a8c510d7619a41dd8f250a86098c134850f01d500560018cbf000a0e741e88037005e00544cb86ef0d5201ac01ec9970dee1a9437a86bb0996000c1e88045000a0dbc78c81d900ce039c0ca8157154500561f48003197e00141ce83d1006e011405a803d005e096c015806f0f3e08347fb804f07be393c601846116f605d40e5805d10422e2403f8014806f000c017825b0056001427b8adf170a013c0388bc3006e0a6a038c1df170a096c7278ee3164e05d40e5836f1032363c4134041804200440028a83000600141e8825b005629944cb86ed0cca1bd435d86ef0d52314426583ef041a13dc0ef81830012098c77280070a8609a41ec82330b2a0d4480c841d1012127c51a830d0a490086008807100060014042808900422e945b980b902ba2e8c4cb84f7197e1bbc376831515961a6c0208b128043000c0448005073a025401084c309ee00bc05b8090812b000c05b802f000a2e1427b8bc309a2024621987ba811316340014085800600bc0028ceb00762e945b980b920b2265c26584f7112632fc37683d915961994771900d033a1282038c005149101ae7278069800a034c56a404197ea1cac0bd403d800a0fbc1f88ade80773704001403789a203e2010c005165d002e0168e98800b00840058035002200ec002864b04c1002e0018035001600140158b10804300d400880210006002c01d8005005633c45ec808504cd00860018021007e002c0088005006a2ecc1e783b919e2107401b8bb0807700440028003006a00ec010803f079e0ee4366841d152e00de82980368077001401a8003004233c43668a92806f08b45cf40258bba3fd2002c003008a0f3c1dc80350042109401e8025000a00c41378ad9037a08cc00f8d790c921cea012c00b002200140018cf1006e0094001802b12062de201bc00300562ebc7d48b76800b00dc001800b00560084366800500223e1c01d8b3f0a1e010437786f50dfa314435486bb0cd23c3c10681df09ee078c7728543000e14ac2f38178808300dc001800b00560084366800500223e1c01d8b3f0a1e38541ea83d7041a077c27b82210306328c39087270d561bac35e80070a56078c2c940378006002c01580210d9a00140088f87079e00dc53540058076000c01a800b0056008467886cd008a0f3c1dc841d14d236bc27b8dd9000a2a441f7899711261bb41ec86651f263bd201ec3cf05a20b344a6403b80060084366800b005629846788a7509a20f3c6ec8a77006f0fbc5cf86ed0cca095418640279b2619ec5fa86830d76084c13781df001a09a40c380948043000c59f8513079e002c01580350062300469283e50181002e01a800b004e2ca400180b1004201141e783b9128200f2013c003006a0084058800b007600dc5638027025607ec33e86ef1bb22e7c57840218042010201ec26b006200f402d4041806a00dc01d83f1004e11bc0058b7f04c2000c1f8846f006a37640148b9905fe3a82013c00b000602c401a8027006e002c01d8035000633c45ca802900821bbc33e90a300e901060058003006a01141e780b507720fc413580311f222f7402d856d0c3e3522013ccf115d9002e00580219ed6006c01e800304d600c41e783b9016a016a005c0410042009c01d80030162086401b800b157a17a410c84f71dfa2902010c041000600ec13580b1006a33c410c8ad70052176c01083d7158623047508dd901ed010601d8003008a33c410c80410052234464b8dd900d50106001803519e200ec10c83cf04d60084020405b884a016a020c003008a02d41dc804f005213dc71788d10d06130462f8dd9084a150c02183910bba15b4712402199e20f3c02280b5006202ec0208d371a020e04151802103e609dc08c405b8e3a072201dc0032032109401d804507a602d4135805b007a1c7202dc003007609ac01881c9007b087417c82708077000c6e18037004e000c058803507a600ec5498a6d147a0fc46ec8139152d00ee00183d3006e009c058803b007a28cc53183f11bb238545938e0b0dd900f600180b1006e009c01d8dd9027607542f48a6b007a1c8c380826d207d00f681c8cf28077000c51c8a7d14d2085c27b8dd920322a4420e8893132e0f643768665101100de6a580028043)) (q (ReplayFast.packedGroup 6 0x32040da80ed05de2e746c04037802a0f3400a83e5006a1e9c36384171fe600dc2c38d22806f0f7c6b0806101c5009e00a80131cda00d483a829700160f34027802709ca0e542b68e250bae1efc30f86190b3a04da013c013002a41d473680c3014600d407580ad0206000c10b84f70ae5008600a80131cda0252009c07900ae011400a803502aa008401b80d501ee03e40358af7004e082c01c802318561a0c33d867f0d02317c5fa8bf10cea1c041e68c691062004c03481e5024a309c441805300be015411a823705aa17840638506806f00d40698021011e011400a80b7007600dc63484230026006c032403b80f202dc0108155008a005402081570076054c7268023027a19ec1ea8bf517e20404049402182aa01e40398057011e0304022802100d6009c2118f6d011900860aa807900e6015c04780c1006a011400a8021019603a40648c690846008c05c80191eda386409580db00c21a0426983770ee21a8c3de87ad032606ac0a88f84804301140aa805700f2005405e8021006e108c7b6403780f211bc0aa807300ae023c0608037011b01840b240218256008470d83cd18d2108c341868100263db462f8701163e375c7d5808c817b055403c8045002a00ec05e8c2b04261a0c35d842310623db40f28ee50169032608c8044817b015c0228119019102de02b807080f300d4022801501120f3468c87a712ae1b1a02dd05d0111015e03f80d100e60054022803504b63f44047813b016e040c097807908de052c6ec80bd00b6042402e82ed079a31a43a280570036193202dc07308de052c09780bd020600d42f4805a80f3005401a815d002a086c03c867b17ea2fc46ec804102a600ec698809307aa0406119810105e23294634403b906200ea05bc0b70089057641880b8816f02dc00a4041906201020abc11b023a01041f089588277034400a8045006a119c09d85d7020605540ab80e91c3631a421186830d02006400d8f6d0d9e1a8c06d8e8702b9055e068813b008a175c08185e902aa04ac2378073011e053c05e803500b505566ec8044827b08ec6cf413b808a025408cd0a5002903460688088820b14340d840d1802a096c7e88045010a07f202dc05b0ee902de1078c68808b011403f4063806a03542eb82fd00d60aec1024045808a02dc0688063012e0fcc0338091023a34c2068c097008a02dc068818b012103460ab83f3008a023c05b80950122034469840b780fe011405b8097002a0f4c7ea9018816f0054050ccf10129011605080b7011201fc01a80d3012e011404a40b7812200d400a8ff701120f9440040a1802a0f34361808880cb0194703403d9ece00f2046ccd707b2046201bc0270076210401b40658c9a34cc0b9405ba08e183a00ac035013238ec00a404588aa0fcc2638e7902ae1a2434686fd0d361c2c44a84a5020602340338fa1020a33da017c21901a500b62e38450802b024404c80d3002a3764016802b012e01fc0aa8070805b005480c8425084210747fb8dd907a20114050825b03763f4404b807f1c5e0fcc0ab888f0cf60254332802f010e133401685da805f013c2b684df0722377c712402d87b2128200ac0910132034c1ce801500564064212841d07a2013c6ec8045011e016c0178071012e01fc1068157005a02543488e0b001a1a9a016c07f1c9e3b8c0818175005a019a031c35d0279016e27a802b011e028c43580ef1806055c00b87cf0ef500560699019084a0f446c6804f1bb20114050813b09ea022404b802f0b1a02dc02d843300ca018c03f8439002a021c26688c3118a156413e88c70c62229a0bec5e30bd202d20bdc5e9043601ec4aa868107b21c042ba4171843605c20bcc4f7190e2fec79241198bc214ea068c0d10231022e27b808a82e3175c081416f85a20eca0b2c05102dd0576096825082b33fcc28e41458ba2182a08ac46b022904f6806809a80f7086c03d4003800604f20a1c003215904fe0018eb68277000c14c413980062ee2097c0030d61048e0018f4e823f000c3b7411980062bfa084c0031331040e0018b2281fb000c54640f98006259a07bc00312d503be0018a6681d7000c54740e98006286a072c00317a5036e0018bd681ab000c5c740d380062cea065c003175903260018ba88187000c54440b980062f3a05ac00317a1028e0018a8a8137000c5c6409980062cb204bc003167102560018b368123000c4eb40898006292a043c00316790216001895280ff000c585407180062c5a037c003175501ae0018b7480d3000c5c5406780062bf202ec00316c901060018b60807b000c4f3403b8006285a01bc0031439009e00189f68043000c5014011800629fa005c003123500260018aa4800b000c0158b74800700d40048003000a0afc0058dd91a522bc2005c975000b0014599800980163d740048003000a3764008867d0dde265c59840118016364c0134009804e002c002800304b600ac6c986830cd21ab435d8c5f07a20044010803f0776143c109879f0a862b640ef800901d609a2013c011000a000c01080b1162900860028aa28023002c7af801107e2002c01485f500420fc40134021800a0044001825b00562c2200ac56d0722187c330401180160fc479f8003002200ac00583f1000a2dcc717867d0dde3e4458f8e2f0cfa1bbc001802b000a2dcc0e989971746) (ReplayFast.packedGroup 6 0x240078007006a0174058801f1c5e1a0c35682190496096c7e8803d007602640de873b0c9a0042007c03501a6002400f811d01620244011807500721fd400786830d5a00bc01dc0090162024400f8023183100e60108096806f1dac03d87508043002400f80b10122024c7b3898b01310046004804b18d20f3400881c6803f014c0444011856e36a2003c035001202c40488053003e008400883c7000e03ac2eb8103024e03f2010c009003e014c2eb8103000e02c40488023006a023404c8039025201d434086a3004205440b68f6701b630fc07240218506002200fc08d0242002401080090bae014c003801f008605b463d8019029e323200fc00900a6175c0818007016202440698037003e02d403c80ea803f00240588091000e175c0818053003e034c01b817d0c1e0dcc01d898b09cd00ee455827f1199007e2eb80070c1e040c029804f0076036c05c85e5003d013e004800700d6010a01dc009000e00ec03584e68077001c2eb810302fa1f0201bc03701de01bc034403792d21b04077401f8012000c0a7811309ce010c406400d9ff6003431c8635115d0036458863b11b1002e3a88755031a1d4a003c009000e137c029800b0166056c09a8d0e8017002400384df0162002c04c8413006e00240058099000e007c2fc85ef04b63f441e680cd0b5637a4179400b8012001c00f85f90bde096c7e8800d001615b406685890a2633d2006c00d0075007e044800d000e118400f80990077034c00480b100cd00e600480b1012203bc7b380d4803f104c1f0816a801b290c003c56d001a014c003803501f9001e0048007011602640588091027200ea006c00700a6022c00480b1012202647b380390185001e004805301260f342b6808b0976092c12d8fd1047a1ca4027873b083a05a40a885c7000e030c077801f014613dc22a85d70f7e040c30a83150e12128a003c00902e202c4048802300ee19fc33a86830d5a092c0f084f7000e2fac14e800d037a07fc02a80e70455024e01a80d28117002412d8fd10166056c1ca84e5013e3d940dc808b1c2d023e4c58008811b308c004408b801202c41238383186d01ee0c7876480f304b4037c02302f501b600480570ca23e7c089406b82da263a033cf67012100b61e68515038a385c016406599a60cd46bc40638b3e0eca02fc25518ea40ec6f5405b8012015c4c580991bb200e202bcf2d0011011e0308d0b102500560448015012900fe01f86390c66221a022c25518ea029400d80470c9a392c0bb402b808a00aa029cded00110126440887d0c5221fa022c0b1001100fe42c862b10ad009e2d08144800b02440048035057e0264002812301120f4c7648890800b024400480b100e202440048035057e0264039800519e2103404a80d3004e210410986830d02021c15886bb0e02025c25d80671c2600fc3f8800f04dd00fe00480b102fe05440c3826480773d24701402989ca056c63d8cb707be011c0248303021638d2002c005001200d415f8098803f03bc26380a2800b227c04483d300123bd40a88255006a028401880b10056007c00280d503be022c57b805f00c6040a00fc029006a00c41d882d109de002477a8151007e028412a803b016204ac70c86830cf61a0462f86650d46007c263819101ce400c0ec804501962094186401f801200fc058801f18d201ba00fc009007e00a470c86830d5a3bd412a80310416077c0e681bd003e19241024045801200fc0148e191dea054433d8bf10d061ab412a820b039a003c0de8e53003e08140868066808304e4044403b858e0adc00480b1007e03c40f69002807300e401a8080807337b40448091022e01fa009c01b1af100260098008806f0b2415c80fb1b39009e0148e1880433ad40878282802b04940334013806a034c0108013002a009c0b386b71fa100860138037020600840b08096806f00dc0138029004200e404b809101fe025201cc013002a03d401580bb07a63412010c02100cd00de00a8831002a33c401380210072040c10d803b006e19ea01dcc7d012100e6013801519e201cc009808f1ff205043038601193e00e405f806102860af201cc08501b100de033872d012d009e00a8013007202241bc802707ca379c0158021006a02540a181ef006e040c6a9811f0bd200ec08287fc807703cc0ee883a806f00dc0444039804e0224009802b004200547dd80370206354c04a813f023e17a40388091007211fc0bc403780262e7400a4027802a004c68880888043004c0af803501a6023c0138073002600dc01580bf002a39b401a80410042011431384e5000201f401d83d700da0f3402981028077023c039802b007619fc33a867b17ea1a0c3678023007202fc01a873f189e08cc0a88ea9020608640018c9d0bd20bc4195836b0372039c0a1805480a73fcc02784e502660e3c0db404580e600ac05f806102ca01c2020c013006e00ac048403b985601c201bc03501a6005401b83d30782009c048803902e231f47e6867e806f00d40698015002600dc27283950ada3d9412d8fd11cda00d40278e250bae1efc2bc80ce806f005401380131cda00a403985d70206000c10d817d049e01ea013c01500b600d40698015004e02241e68035006e189c000807d0026139400a83e5026200ac3d386c70822105c0f7804f1fe60564212842b085a))) (q (q (ReplayFast.packedGroup 5 0xe400681a70ec500fe004811b014e0052010c0390042011c01f862700aa01844294055801200d4033862706ee01a406a85e100c221fa01fc03f0092189c02a80390106014401a804501e60cbc0384049804200e201fc039007e0086010809c807f189c0308023007e020402380488103002431384ad09cd00fe023862706b2008c03d9015007e00d402283e507bd00fe0288038804700e4313808b0046067c0404023801200e4045802300ce189c01f8043032e00ec00a806101c100fe00480350072019c3138045011e0274273802107ca02e401f408b8c4e026404d808a813b00e40288090813700d4047c08f0089024601c804b01210266313807580c201d2041c0390c4e0144111805481030b9c056407b8386037a03cc09b05d21f9201cc039001e006c03d4039807201e401a8c31008901e603c80390ee2189c03040798012005400182fd002500e6004803900f205340a7803b007b017401e40798666004e009807a8073020c111809c80630254004c035010202641f080090c4e32b403080ba80130024043402d805a00e40524009817a0f841218009017a00c402880788013002405e809f00fd02f601a80448013002401880bd02fe02647dd8050801302f40bf809907c232b40044079806a01e404783cd0002156c04940bd806a020205dc0750173035c045c36100e100c601a808101320f84018841301160eb205bc0470eb502a60158091800a01fa01fc1e5007d002600483de80df0f34054405180a201ba029c05100a5013e028804e81170f4c048402b80560242018c0310121012e0258090804300840484029811600a2020c46f008102d644180668167309c03340b182fe04e2054c035015102be01d811480b30174100404783ca019a022c081013100fe01f8058801301140044007800e011a014c0290011004e009800880cb019400440ad800e1cca055c73d001102a614680088003001c00040a798e20022052cee10011028e5d3800881434024004405f80be002204fc97f00110276668800881370374004409385e60022046cd630011022e40b800881030024003808080f731d400440798e62002203bcd43001101d665e800880e332dc004406f800e0312035c0a700110186003806080cf001c038405d84aa002202ac0070731014e00381ea809f001c0f7404b815e0022021c0ab001100f605280088077056c004403982c60022011c09d001100860548008803f012c0044011800e0ad4160839a801f334c0044007801233f400780070042026a003c00f03ee002424b801f000e02c40488f67013208f4212823f050605dc10c81e109ee0d7c7ad8bea801f) (ReplayFast.packedGroup 4 0x225403f400780120f941ef805901e605240858ce705ba11b2002c007000a05fc0058051006a01bc022400b806a000c0438009000e05fc033836f02060114812800b028e00f408380128017000c003806706de040c0229025002a0004011801f0016194c323864f0041008e004800702fe02c402080c28043000c003806706da0dd40cc87770eea1cbc3a18518803f001c002817f004100560048007000a05fc1b584db003e00540a38037004301e405b401f801201b2005c00706d6002c0c48036800f01fc00380198112004602180aa800f00c4003807e801b00d40174007800600241b58057006a000403080bd00fa01cc033802b09ca034c04b8085042630ac059868104661c0400f83cd011a024c00a802d081a12540128e0e800700240018627000e00d430740078122001c001862700ca017400d806b009a01d2003c00900ae000c01c862700a200d402283e5006605140138062800700e4003804b009e000a003c627000e004400182e300a60122003c03500ce001c1bb8003007201fc027804a800f189c03088b10062178406940038c4e018400380090072008402580670086015c01186270236000c00a803b015e003439b81af03ca01ea006c3610c4a044400c80a2800f00e4010862700c2008c00681a9035e001a006c0210046)) (q (ReplayFast.packedGroup 2 0x22400280a9001a02d2000c045000e000c002805d002202a4000806100ce013c0f2800b00b2003c00e801b002e01dc0508013007e1f82009c009010a0f74014814919ce05bc236400b800a019c0f2820704d21ad46ad8018800f02a4018806700a207940038097000a019c10382690d6a1bf4111810301a6) (ReplayFast.packedGroup 0 0x24000805b0129000601a80450002000c1f2805e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26614 : (runProg 6 (evenMask 217) (s26614,get4 s26614 0) p26614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h74 h82 h85 h99 h104 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u99 Z1996 99) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s26614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5127,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6819,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u57 Z2067 57),Z3200⟩,⟨⟨Z289,(R Z5414 u56 56),Z289,Z289⟩,⟨Z1248,Z6995,Z1248,Z1248⟩,(R Z2355 u38 38),Z3376⟩,⟨⟨Z640,Z6020,Z640,Z640⟩,⟨Z1483,(R (R Z7183 u10 10) u74 74),Z1483,Z1483⟩,Z2584,Z3746⟩,⟨⟨Z780,(R Z6538 u104 104),Z780,Z780⟩,⟨Z1640,(R Z7445 u104 104),Z1640,Z1640⟩,(R u121 Z2939 121),(R Z4786 u8 8)⟩⟩,⟨⟨⟨Z35,Z5216,Z35,Z35⟩,⟨(R u85 Z1125 85),Z6871,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R u108 (R u99 Z2198 99) 108),(R u119 Z3251 119)⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z5639 u56 56),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R Z1330 u10 10),(R (R Z7042 u10 10) u74 74),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2404,Z3470⟩,⟨⟨Z675,Z6082,Z675,Z675⟩,⟨Z1512,(R (R Z7238 u10 10) u74 74),Z1512,Z1512⟩,(R u52 Z2661 52),Z3813⟩,⟨⟨Z812,Z6713,Z812,Z812⟩,⟨Z1712,(R Z7644 u104 104),Z1712,Z1712⟩,(R u121 Z2978 121),(R Z4827 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5341,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R (R Z6901 u10 10) u74 74),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R u108 Z2264 108),Z3293⟩,⟨⟨(R Z403 u104 104),(R Z5783 u56 56),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z1387 91),(R Z7074 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2435,Z3569⟩,⟨⟨Z713,Z6160,Z713,Z713⟩,⟨Z1546,(R (R Z7280 u10 10) u74 74),Z1546,Z1546⟩,(R Z2778 u38 38),Z3879⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6738,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1818,(R Z7747 u104 104),Z1818,Z1818⟩,(R u108 Z3090 108),(R Z4887 u8 8)⟩⟩,⟨⟨⟨Z186,(R Z5378 u56 56),Z186,Z186⟩,⟨(R Z1222 u8 8),Z6934,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u101 Z2311 101),Z3315⟩,⟨⟨(R u91 Z555 91),Z5958,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),Z7134,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u108 Z2474 108),Z3635⟩,⟨⟨Z755,(R Z6262 u104 104),Z755,Z755⟩,⟨(R u91 Z1592 91),(R Z7371 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u119 (R (R Z2853 u103 103) u117 117) 119),(R Z4755 u8 8)⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),Z6764,(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,(R u101 Z1936 101),Z3172,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5153 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u18 Z1106 18),Z6829,(R u18 Z1106 18),(R u18 Z1106 18)⟩,(R u121 Z2109 121),Z3204⟩,⟨⟨(R Z296 u69 69),Z5431,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1252,(R Z7010 u104 104),Z1252,Z1252⟩,Z2365,Z3384⟩,⟨⟨Z648,(R (R Z6035 u10 10) u74 74),Z648,Z648⟩,⟨Z1496,(R (R Z7192 u10 10) u74 74),Z1496,Z1496⟩,(R (R Z2591 u82 82) u116 116),Z3752⟩,⟨⟨Z789,Z6549,Z789,Z789⟩,⟨Z1645,Z7452,Z1645,Z1645⟩,(R u121 Z2945 121),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z5273 u56 56),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1135,Z6882,Z1135,Z1135⟩,(R u108 Z2251 108),Z3265⟩,⟨⟨Z380,(R Z5734 u56 56),Z380,Z380⟩,⟨(R (R Z1358 u74 74) u82 82),(R (R Z7048 u10 10) u74 74),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,Z2411,Z3489⟩,⟨⟨Z685,(R (R Z6102 u10 10) u74 74),Z685,Z685⟩,⟨Z1517,(R (R Z7245 u10 10) u74 74),Z1517,Z1517⟩,(R (R u52 Z2668 52) u56 56),Z3823⟩,⟨⟨Z818,Z6719,Z818,Z818⟩,⟨Z1756,(R Z7661 u104 104),Z1756,Z1756⟩,(R u121 Z2982 121),(R Z4852 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 Z1183 119),(R (R Z6907 u10 10) u74 74),(R u119 Z1183 119),(R u119 Z1183 119)⟩,(R u108 Z2271 108),Z3299⟩,⟨⟨(R u1 Z424 1),(R Z5843 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1392 91),Z7081,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2443,Z3579⟩,⟨⟨(R Z720 u74 74),(R (R Z6186 u10 10) u74 74),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1550,(R Z7299 u104 104),Z1550,Z1550⟩,Z2794,Z3886⟩,⟨⟨(R u18 Z904 18),Z6745,(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u52 Z1837 52),Z7760,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z3106 57),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨Z192,(R Z5386 u56 56),Z192,Z192⟩,⟨(R (R Z1227 u8 8) u56 56),Z6940,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u101 Z2320 101),Z3326⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5970,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1428 91),(R Z7151 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2488,Z3658⟩,⟨⟨Z761,(R Z6318 u104 104),Z761,Z761⟩,⟨Z1603,Z7383,Z1603,Z1603⟩,(R u119 Z2887 119),(R Z4759 u8 8)⟩,⟨⟨Z1032,Z6773,Z1032,Z1032⟩,(R u101 Z1940 101),Z3178,Z5082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5187 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,Z6842,Z1110,Z1110⟩,(R u108 Z2145 108),Z3209⟩,⟨⟨Z317,Z5443,Z317,Z317⟩,⟨(R u57 (R u27 Z1269 27) 57),Z7022,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2378,Z3390⟩,⟨⟨(R Z665 u69 69),Z6054,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1503,(R (R Z7199 u10 10) u74 74),Z1503,Z1503⟩,(R (R Z2620 u35 35) u55 55),Z3757⟩,⟨⟨(R Z799 u8 8),(R Z6606 u104 104),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1650,(R Z7467 u104 104),Z1650,Z1650⟩,(R u57 Z2949 57),(R Z4800 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5316,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1147 u82 82),Z6889,(R Z1147 u82 82),(R Z1147 u82 82)⟩,(R u108 Z2255 108),Z3271⟩,⟨⟨Z385,(R Z5748 u56 56),Z385,Z385⟩,⟨(R u91 Z1378 91),Z7057,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2421,Z3539⟩,⟨⟨Z699,Z6126,Z699,Z699⟩,⟨Z1533,(R (R Z7252 u10 10) u74 74),Z1533,Z1533⟩,(R (R u52 Z2672 52) u56 56),Z3859⟩,⟨⟨Z824,Z6725,Z824,Z824⟩,⟨(R Z1762 u97 97),Z7675,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨Z141,Z5367,Z141,Z141⟩,⟨(R u85 Z1188 85),(R (R Z6914 u10 10) u74 74),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2275 108),Z3305⟩,⟨⟨(R u27 Z515 27),(R Z5857 u56 56),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u27 Z1397 27),Z7113,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2450,Z3613⟩,⟨⟨Z724,(R (R (R Z6202 u10 10) u74 74) u104 104),Z724,Z724⟩,⟨(R u27 Z1558 27),Z7337,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2801 u117 117),(R Z4733 u8 8)⟩,⟨⟨(R u18 Z908 18),(R (R Z6752 u10 10) u74 74),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R Z7807 u104 104),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R u121 Z3137 121),Z4942⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5399 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1234,Z6972,Z1234,Z1234⟩,Z2341,Z3351⟩,⟨⟨(R u108 Z600 108),Z5986,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1447,Z7164,Z1447,Z1447⟩,(R u52 (R u18 Z2545 18) 52),Z3691⟩,⟨⟨Z770,Z6454,Z770,Z770⟩,⟨Z1621,Z7391,Z1621,Z1621⟩,(R (R Z2911 u104 104) u116 116),(R (R Z4764 u8 8) u56 56)⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z6781,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,(R u37 Z1962 37),Z3188,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5202,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u18 Z1114 18),(R Z6858 u104 104),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2160,(R u119 Z3239 119)⟩,⟨⟨(R Z324 u8 8),(R Z5490 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7030,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2388,Z3441⟩,⟨⟨(R Z670 u69 69),(R Z6070 u104 104),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1507,(R (R Z7232 u10 10) u74 74),Z1507,Z1507⟩,(R u52 Z2651 52),Z3794⟩,⟨⟨Z806,(R Z6620 u104 104),Z806,Z806⟩,⟨Z1656,Z7480,Z1656,Z1656⟩,(R u121 Z2973 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5323 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1173 u55 55),Z6895,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u108 Z2259 108),Z3280⟩,⟨⟨Z393,(R Z5775 u56 56),Z393,Z393⟩,⟨(R u91 Z1382 91),Z7067,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2430 u103 103),Z3548⟩,⟨⟨Z706,(R Z6138 u104 104),Z706,Z706⟩,⟨Z1539,(R (R (R Z7267 u10 10) u74 74) u104 104),Z1539,Z1539⟩,Z2762,Z3866⟩,⟨⟨Z828,(R (R Z6731 u10 10) u74 74),Z828,Z828⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z7720,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4872 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5372,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u119 Z1194 119),(R Z6924 u104 104),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u37 Z2291 37),Z3311⟩,⟨⟨(R u91 Z541 91),(R Z5869 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),Z7123,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2462 108),Z3619⟩,⟨⟨Z739,(R (R Z6224 u10 10) u74 74),Z739,Z739⟩,⟨(R u91 Z1585 91),Z7356,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u119 Z2837 119),(R Z4751 u8 8)⟩,⟨⟨Z989,(R (R Z6758 u10 10) u74 74),Z989,Z989⟩,⟨(R u37 Z1885 37),Z7834,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z3150 121),Z5066⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5404 u56 56),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1241,Z6979,Z1241,Z1241⟩,(R Z2350 u38 38),Z3359⟩,⟨⟨(R u108 Z611 108),(R Z6000 u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u85 Z1475 85),(R (R Z7176 u10 10) u74 74),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u52 (R u18 Z2556 18) 52),Z3718⟩,⟨⟨Z774,Z6476,Z774,Z774⟩,⟨Z1628,Z7429,Z1628,Z1628⟩,(R u121 Z2932 121),(R Z4773 u8 8)⟩,⟨⟨(R u85 Z1070 85),Z6787,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R (R Z2033 u8 8) u38 38),Z3196,(R Z5098 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5141,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z6821 u104 104),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u121 Z2093 121),Z3201⟩,⟨⟨Z293,Z5415,Z293,Z293⟩,⟨Z1249,Z6996,Z1249,Z1249⟩,Z2359,Z3378⟩,⟨⟨Z642,Z6030,Z642,Z642⟩,⟨(R u85 Z1487 85),(R (R Z7185 u10 10) u74 74),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R Z2588 u116 116),Z3747⟩,⟨⟨Z781,(R Z6539 u104 104),Z781,Z781⟩,⟨Z1641,Z7447,Z1641,Z1641⟩,(R u121 Z2941 121),(R Z4787 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5218 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1129 85),Z6873,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u108 (R u99 Z2201 99) 108),(R u119 Z3257 119)⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z5668 u56 56),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z7043 u10 10) u74 74),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,Z2405,Z3472⟩,⟨⟨Z679,Z6084,Z679,Z679⟩,⟨Z1513,(R (R (R Z7240 u10 10) u74 74) u104 104),Z1513,Z1513⟩,(R u52 Z2662 52),Z3814⟩,⟨⟨Z814,(R (R Z6714 u10 10) u74 74),Z814,Z814⟩,⟨(R Z1735 u38 38),Z7646,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2979 121),(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5342,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1180,(R (R Z6902 u10 10) u74 74),Z1180,Z1180⟩,(R u108 Z2265 108),Z3294⟩,⟨⟨(R Z404 u104 104),(R Z5839 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z1388 91),Z7076,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2437,Z3572⟩,⟨⟨Z717,(R (R Z6170 u10 10) u74 74),Z717,Z717⟩,⟨Z1547,(R (R Z7284 u10 10) u74 74),Z1547,Z1547⟩,(R (R Z2779 u38 38) u56 56),Z3880⟩,⟨⟨(R u18 Z896 18),(R Z6740 u104 104),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u52 Z1830 52),Z7754,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z3091,(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z189,Z5379,Z189,Z189⟩,⟨(R (R Z1224 u8 8) u56 56),Z6935,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u101 Z2313 101),Z3316⟩,⟨⟨(R u91 Z557 91),Z5960,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),Z7136,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2477,Z3637⟩,⟨⟨Z758,(R Z6264 u104 104),Z758,Z758⟩,⟨(R u91 Z1596 91),(R Z7372 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u119 (R (R Z2855 u103 103) u117 117) 119),(R Z4756 u8 8)⟩,⟨⟨(R u52 Z1007 52),Z6768,(R u52 Z1007 52),(R u52 Z1007 52)⟩,(R u101 Z1937 101),Z3173,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5174 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1107 18),Z6833,(R u18 Z1107 18),(R u18 Z1107 18)⟩,(R Z2112 u97 97),Z3205⟩,⟨⟨(R Z297 u69 69),Z5432,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1253,(R Z7011 u104 104),Z1253,Z1253⟩,Z2374,Z3385⟩,⟨⟨Z654,Z6038,Z654,Z654⟩,⟨Z1500,(R (R (R Z7194 u10 10) u74 74) u104 104),Z1500,Z1500⟩,(R Z2592 u82 82),Z3754⟩,⟨⟨Z790,Z6550,Z790,Z790⟩,⟨Z1646,(R Z7462 u104 104),Z1646,Z1646⟩,Z2946,(R Z4793 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5294 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1136,(R (R Z6884 u10 10) u74 74),Z1136,Z1136⟩,(R u108 Z2252 108),Z3267⟩,⟨⟨Z381,Z5736,Z381,Z381⟩,⟨(R u27 Z1365 27),(R (R Z7050 u10 10) u74 74),(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2412,Z3491⟩,⟨⟨Z686,Z6106,Z686,Z686⟩,⟨Z1524,(R (R Z7247 u10 10) u74 74),Z1524,Z1524⟩,(R (R u52 Z2669 52) u56 56),Z3835⟩,⟨⟨Z819,Z6720,Z819,Z819⟩,⟨(R Z1759 u97 97),(R Z7662 u104 104),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2998,(R Z4853 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5359 u56 56),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u119 Z1184 119),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u108 Z2272 108),Z3301⟩,⟨⟨(R u65 Z443 65),(R Z5847 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z7108,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2444,Z3591⟩,⟨⟨Z721,(R (R Z6188 u10 10) u74 74),Z721,Z721⟩,⟨Z1552,Z7304,Z1552,Z1552⟩,Z2795,(R (R Z4033 u8 8) u56 56)⟩,⟨⟨(R u18 Z905 18),Z6747,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R (R Z1840 u35 35) u44 44),Z7762,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u57 Z3112 57),(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨Z193,Z5388,Z193,Z193⟩,⟨Z1228,Z6941,Z1228,Z1228⟩,(R u101 Z2322 101),Z3337⟩,⟨⟨(R Z590 u44 44),Z5972,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1429 91),Z7158,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2516 121),Z3663⟩,⟨⟨Z764,(R Z6319 u104 104),Z764,Z764⟩,⟨Z1606,Z7385,Z1606,Z1606⟩,(R u119 Z2889 119),(R Z4761 u8 8)⟩,⟨⟨(R Z1036 u82 82),Z6774,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z1941 101),Z3181,(R Z5084 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5188 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1111,Z6843,Z1111,Z1111⟩,(R u108 Z2154 108),Z3210⟩,⟨⟨(R Z321 u8 8),Z5452,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z7024,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2379,Z3433⟩,⟨⟨(R Z666 u69 69),Z6058,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1504,(R (R Z7227 u10 10) u74 74),Z1504,Z1504⟩,(R u119 (R u99 Z2632 99) 119),Z3763⟩,⟨⟨(R Z801 u8 8),(R Z6608 u104 104),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1651,Z7474,Z1651,Z1651⟩,(R u57 Z2950 57),(R Z4802 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5317,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,Z6890,Z1148,Z1148⟩,(R u108 Z2256 108),Z3274⟩,⟨⟨Z387,(R Z5749 u56 56),Z387,Z387⟩,⟨(R u91 Z1379 91),Z7058,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2424,Z3545⟩,⟨⟨Z700,Z6129,Z700,Z700⟩,⟨Z1534,(R (R Z7254 u10 10) u74 74),Z1534,Z1534⟩,(R (R u52 Z2673 52) u56 56),Z3860⟩,⟨⟨Z825,Z6726,Z825,Z825⟩,⟨(R Z1763 u97 97),Z7679,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4858 u8 8)⟩⟩,⟨⟨⟨Z161,(R Z5369 u56 56),Z161,Z161⟩,⟨(R u119 (R u85 Z1189 85) 119),(R (R Z6916 u10 10) u74 74),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2276,Z3307⟩,⟨⟨(R u27 Z518 27),(R Z5858 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z7115,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2451,Z3614⟩,⟨⟨Z726,(R (R (R Z6204 u10 10) u74 74) u104 104),Z726,Z726⟩,⟨(R u27 Z1559 27),Z7338,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R Z2802 u117 117),(R Z4740 u8 8)⟩,⟨⟨(R u18 Z909 18),(R (R Z6753 u10 10) u74 74),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u108 Z1859 108),(R Z7809 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z3138 121),(R Z4962 u56 56)⟩⟩,⟨⟨⟨Z247,Z5400,Z247,Z247⟩,⟨Z1238,(R Z6974 u104 104),Z1238,Z1238⟩,Z2342,Z3352⟩,⟨⟨Z608,Z5988,Z608,Z608⟩,⟨Z1450,Z7166,Z1450,Z1450⟩,(R u52 Z2552 52),Z3692⟩,⟨⟨Z771,Z6456,Z771,Z771⟩,⟨Z1622,Z7424,Z1622,Z1622⟩,(R u57 Z2915 57),(R Z4765 u8 8)⟩,⟨⟨(R Z1040 u116 116),Z6782,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u37 Z1973 37),Z3193,Z5090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5204 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1115,(R Z6860 u104 104),Z1115,Z1115⟩,(R Z2168 u74 74),Z3240⟩,⟨⟨Z331,(R Z5495 u56 56),Z331,Z331⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7037 u10 10) u74 74),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2389,Z3443⟩,⟨⟨Z671,(R Z6072 u104 104),Z671,Z671⟩,⟨Z1508,(R (R Z7233 u10 10) u74 74),Z1508,Z1508⟩,(R u52 Z2655 52),Z3795⟩,⟨⟨Z808,Z6653,Z808,Z808⟩,⟨Z1657,Z7482,Z1657,Z1657⟩,(R u121 Z2974 121),(R Z4810 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5325,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z6896,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,(R u108 Z2260 108),Z3283⟩,⟨⟨Z396,Z5776,Z396,Z396⟩,⟨(R u91 Z1383 91),Z7070,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2432 u103 103),Z3550⟩,⟨⟨Z707,Z6150,Z707,Z707⟩,⟨Z1540,(R (R (R Z7269 u10 10) u74 74) u104 104),Z1540,Z1540⟩,(R (R Z2774 u38 38) u56 56),Z3868⟩,⟨⟨Z829,Z6733,Z829,Z829⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),(R Z7742 u104 104),(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4883 u8 8)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5375,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,Z6926,Z1201,Z1201⟩,(R u101 Z2304 101),Z3312⟩,⟨⟨(R u91 Z544 91),(R Z5870 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z7129 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2467 108),Z3620⟩,⟨⟨Z752,Z6245,Z752,Z752⟩,⟨(R u91 Z1586 91),Z7357,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u119 Z2839 119),(R Z4752 u8 8)⟩,⟨⟨(R u18 Z990 18),(R (R Z6759 u10 10) u74 74),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z7836,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z3155 u117 117),Z5067⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5408 u56 56),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1244,Z6982,Z1244,Z1244⟩,(R Z2351 u38 38),Z3372⟩,⟨⟨(R Z612 u74 74),Z6006,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1477,(R (R Z7178 u10 10) u74 74),Z1477,Z1477⟩,(R u52 (R u18 Z2557 18) 52),Z3742⟩,⟨⟨Z775,Z6484,Z775,Z775⟩,⟨Z1629,Z7434,Z1629,Z1629⟩,(R u121 Z2933 121),(R Z4778 u8 8)⟩,⟨⟨(R u85 Z1073 85),Z6788,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),Z3197,(R Z5111 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5142,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6823,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u121 Z2096 121),Z3202⟩,⟨⟨(R Z294 u69 69),Z5416,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1250,Z6998,Z1250,Z1250⟩,Z2361,Z3380⟩,⟨⟨Z644,Z6032,Z644,Z644⟩,⟨(R u85 Z1488 85),(R (R Z7190 u10 10) u74 74),(R u85 Z1488 85),(R u85 Z1488 85)⟩,(R (R Z2589 u82 82) u116 116),Z3749⟩,⟨⟨Z783,(R Z6540 u104 104),Z783,Z783⟩,⟨Z1642,Z7448,Z1642,Z1642⟩,(R u121 Z2942 121),(R Z4788 u8 8)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z5219,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u85 Z1130 85),Z6875,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u108 (R u99 Z2205 99) 108),Z3260⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z5694 u56 56),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R Z1355 u82 82),(R (R (R Z7045 u10 10) u74 74) u104 104),(R Z1355 u82 82),(R Z1355 u82 82)⟩,Z2406,Z3475⟩,⟨⟨Z680,Z6098,Z680,Z680⟩,⟨Z1514,(R (R Z7242 u10 10) u74 74),Z1514,Z1514⟩,(R u52 Z2663 52),Z3816⟩,⟨⟨Z815,Z6715,Z815,Z815⟩,⟨(R Z1737 u38 38),Z7647,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2980 121),(R Z4838 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z5345,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u119 Z1181 119),(R (R Z6905 u10 10) u74 74),(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u108 Z2269 108),Z3297⟩,⟨⟨(R Z405 u104 104),Z5840,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1389 91),Z7077,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2438,Z3574⟩,⟨⟨(R Z718 u74 74),(R (R Z6172 u10 10) u74 74),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1548,(R (R Z7291 u10 10) u74 74),Z1548,Z1548⟩,Z2792,Z3881⟩,⟨⟨(R u18 Z898 18),Z6742,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1831,Z7756,Z1831,Z1831⟩,(R u108 Z3094 108),(R (R Z4890 u8 8) u56 56)⟩⟩,⟨⟨⟨Z190,Z5380,Z190,Z190⟩,⟨(R (R Z1225 u8 8) u56 56),Z6936,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R u101 Z2316 101),Z3317⟩,⟨⟨Z560,(R (R Z5962 u10 10) u74 74),Z560,Z560⟩,⟨(R u91 Z1426 91),(R Z7146 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u108 Z2480 108),Z3639⟩,⟨⟨Z759,Z6312,Z759,Z759⟩,⟨(R u91 Z1597 91),(R Z7374 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u119 (R (R Z2856 u103 103) u117 117) 119),(R Z4757 u8 8)⟩,⟨⟨(R u52 Z1008 52),Z6769,(R u52 Z1008 52),(R u52 Z1008 52)⟩,(R u101 Z1938 101),Z3174,Z5079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5176,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 Z1108 18),Z6834,(R u18 Z1108 18),(R u18 Z1108 18)⟩,Z2117,Z3207⟩,⟨⟨(R Z298 u69 69),(R Z5439 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7013 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2376,Z3386⟩,⟨⟨Z656,Z6042,Z656,Z656⟩,⟨Z1501,(R (R Z7196 u10 10) u74 74),Z1501,Z1501⟩,(R (R Z2593 u82 82) u116 116),Z3755⟩,⟨⟨Z793,Z6551,Z793,Z793⟩,⟨Z1647,(R Z7463 u104 104),Z1647,Z1647⟩,(R u57 Z2947 57),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R Z5299 u56 56),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1137,Z6885,Z1137,Z1137⟩,(R u108 Z2253 108),Z3268⟩,⟨⟨Z382,(R Z5739 u56 56),Z382,Z382⟩,⟨(R u27 Z1372 27),(R (R Z7052 u10 10) u74 74),(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2418,Z3495⟩,⟨⟨Z687,Z6122,Z687,Z687⟩,⟨Z1528,(R (R (R Z7249 u10 10) u74 74) u104 104),Z1528,Z1528⟩,(R (R u52 Z2670 52) u56 56),Z3854⟩,⟨⟨Z820,Z6721,Z820,Z820⟩,⟨(R Z1760 u97 97),(R Z7664 u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4855 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z5363,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u85 Z1186 85),(R (R Z6911 u10 10) u74 74),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2273 108),Z3303⟩,⟨⟨(R u65 Z450 65),(R Z5848 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z7110 u104 104),Z1394,Z1394⟩,Z2445,Z3596⟩,⟨⟨(R Z722 u74 74),(R (R Z6192 u10 10) u74 74),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1553,Z7333,Z1553,Z1553⟩,Z2797,(R (R Z4035 u8 8) u56 56)⟩,⟨⟨(R u18 Z906 18),(R (R Z6748 u10 10) u74 74),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u108 (R u99 Z1846 99) 108),(R Z7803 u104 104),(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u57 Z3118 57),(R Z4902 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5393 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1232,Z6943,Z1232,Z1232⟩,Z2325,Z3339⟩,⟨⟨Z596,Z5982,Z596,Z596⟩,⟨(R u91 Z1430 91),Z7160,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R Z2537 u97 97) u117 117),Z3689⟩,⟨⟨Z765,Z6450,Z765,Z765⟩,⟨Z1614,Z7387,Z1614,Z1614⟩,(R u119 Z2894 119),(R Z4762 u8 8)⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z6776,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,(R Z1957 u104 104),Z3186,Z5086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5193,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z1112 18),Z6847,(R u18 Z1112 18),(R u18 Z1112 18)⟩,(R u108 Z2155 108),Z3211⟩,⟨⟨(R Z322 u8 8),Z5462,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7026,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2381,Z3434⟩,⟨⟨(R Z668 u69 69),Z6060,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1505,(R (R Z7228 u10 10) u74 74),Z1505,Z1505⟩,(R u119 (R u99 Z2639 99) 119),Z3764⟩,⟨⟨(R Z802 u8 8),(R Z6610 u104 104),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1652,Z7476,Z1652,Z1652⟩,(R u57 Z2953 57),(R Z4807 u8 8)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z5320,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1154,Z6891,Z1154,Z1154⟩,(R u108 Z2257 108),Z3276⟩,⟨⟨Z390,(R Z5770 u56 56),Z390,Z390⟩,⟨(R u91 Z1380 91),(R Z7060 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2427,Z3546⟩,⟨⟨Z701,Z6130,Z701,Z701⟩,⟨Z1535,(R (R Z7256 u10 10) u74 74),Z1535,Z1535⟩,Z2753,Z3861⟩,⟨⟨Z826,Z6728,Z826,Z826⟩,⟨(R u99 Z1799 99),Z7681,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5370,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z6920,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u37 Z2278 37),Z3308⟩,⟨⟨(R u27 Z520 27),(R Z5859 u56 56),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1400 27),Z7118,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2455,Z3615⟩,⟨⟨Z728,(R (R Z6214 u10 10) u74 74),Z728,Z728⟩,⟨(R u27 Z1566 27),Z7343,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2803 u117 117),(R Z4744 u8 8)⟩,⟨⟨(R u91 Z967 91),(R (R Z6754 u10 10) u74 74),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z7811 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z3143 121),(R Z5038 u56 56)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5401,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1239,Z6976,Z1239,Z1239⟩,Z2345,Z3353⟩,⟨⟨(R u108 Z609 108),Z5990,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1457,Z7171,Z1457,Z1457⟩,(R u52 Z2553 52),Z3694⟩,⟨⟨Z772,(R Z6462 u104 104),Z772,Z772⟩,⟨Z1623,(R Z7426 u104 104),Z1623,Z1623⟩,(R u57 Z2929 57),(R Z4766 u8 8)⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z6783,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2016,Z3194,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1123 85),(R Z6862 u104 104),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2170,(R u119 Z3245 119)⟩,⟨⟨Z334,(R Z5503 u56 56),Z334,Z334⟩,⟨Z1307,(R (R Z7038 u10 10) u74 74),Z1307,Z1307⟩,Z2392,Z3446⟩,⟨⟨Z673,Z6078,Z673,Z673⟩,⟨Z1510,(R (R Z7235 u10 10) u74 74),Z1510,Z1510⟩,(R u52 Z2656 52),Z3799⟩,⟨⟨Z809,Z6655,Z809,Z809⟩,⟨Z1658,Z7633,Z1658,Z1658⟩,(R u121 Z2976 121),(R Z4811 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5330,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1176 85),Z6898,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2262 108),Z3291⟩,⟨⟨(R Z401 u104 104),(R Z5779 u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z1384 91),Z7071,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2433 u103 103),Z3551⟩,⟨⟨Z711,Z6152,Z711,Z711⟩,⟨Z1544,(R (R (R Z7271 u10 10) u74 74) u104 104),Z1544,Z1544⟩,(R (R Z2776 u38 38) u56 56),Z3874⟩,⟨⟨Z830,Z6736,Z830,Z830⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z7743 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z3052,(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5376,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1203,Z6927,Z1203,Z1203⟩,(R u101 Z2307 101),Z3313⟩,⟨⟨(R u91 Z546 91),(R Z5871 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),Z7131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u108 Z2468 108),Z3632⟩,⟨⟨Z753,Z6247,Z753,Z753⟩,⟨(R u91 Z1590 91),Z7359,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u119 Z2841 119),(R Z4753 u8 8)⟩,⟨⟨(R u18 Z1001 18),(R (R Z6761 u10 10) u74 74),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1891 101),Z7841,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z3158,Z5073⟩⟩,⟨⟨⟨Z285,(R Z5412 u56 56),Z285,Z285⟩,⟨Z1245,Z6986,Z1245,Z1245⟩,(R Z2353 u38 38),Z3373⟩,⟨⟨Z621,Z6010,Z621,Z621⟩,⟨(R u85 Z1481 85),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u18 Z2560 18),Z3743⟩,⟨⟨Z776,Z6494,Z776,Z776⟩,⟨Z1635,Z7438,Z1635,Z1635⟩,(R u121 Z2934 121),(R (R Z4780 u8 8) u56 56)⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z6790,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3198,Z5115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5144 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1095,Z6824,Z1095,Z1095⟩,(R u121 Z2102 121),Z3203⟩,⟨⟨(R Z295 u69 69),Z5417,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1251,Z7000,Z1251,Z1251⟩,Z2362,Z3382⟩,⟨⟨Z647,(R (R Z6034 u10 10) u74 74),Z647,Z647⟩,⟨(R u85 Z1493 85),(R (R Z7191 u10 10) u74 74),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R (R Z2590 u82 82) u116 116),Z3750⟩,⟨⟨Z787,Z6548,Z787,Z787⟩,⟨Z1644,Z7450,Z1644,Z1644⟩,(R u121 Z2943 121),(R Z4789 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5262,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1131 85),Z6877,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2250 108),Z3264⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5732,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R (R Z1357 u74 74) u82 82),(R (R Z7047 u10 10) u74 74),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,Z2407,Z3488⟩,⟨⟨Z681,Z6100,Z681,Z681⟩,⟨Z1516,(R (R Z7243 u10 10) u74 74),Z1516,Z1516⟩,(R u52 Z2667 52),Z3817⟩,⟨⟨Z817,Z6716,Z817,Z817⟩,⟨Z1752,Z7649,Z1752,Z1752⟩,(R u121 Z2981 121),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5348 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1182,(R (R Z6906 u10 10) u74 74),Z1182,Z1182⟩,(R u108 Z2270 108),Z3298⟩,⟨⟨(R u1 Z417 1),Z5842,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1390 91),Z7079,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2439,Z3575⟩,⟨⟨(R Z719 u74 74),(R (R Z6174 u10 10) u74 74),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1549,Z7297,Z1549,Z1549⟩,Z2793,Z3882⟩,⟨⟨(R u18 Z901 18),Z6743,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u52 Z1834 52),Z7758,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u108 Z3097 108),(R (R Z4898 u8 8) u56 56)⟩⟩,⟨⟨⟨Z191,Z5383,Z191,Z191⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z6938 u104 104),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,(R u101 Z2317 101),Z3322⟩,⟨⟨Z565,Z5966,Z565,Z565⟩,⟨(R u91 Z1427 91),(R Z7147 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2485 u104 104),Z3641⟩,⟨⟨Z760,(R Z6317 u104 104),Z760,Z760⟩,⟨(R u91 Z1598 91),(R Z7376 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u119 (R (R Z2858 u103 103) u117 117) 119),(R Z4758 u8 8)⟩,⟨⟨Z1021,(R Z6771 u104 104),Z1021,Z1021⟩,(R u101 Z1939 101),Z3175,Z5081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5179 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,(R Z6840 u104 104),Z1109,Z1109⟩,(R u108 Z2144 108),Z3208⟩,⟨⟨Z300,Z5441,Z300,Z300⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7015 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2377,Z3388⟩,⟨⟨Z660,Z6044,Z660,Z660⟩,⟨Z1502,(R (R Z7197 u10 10) u74 74),Z1502,Z1502⟩,Z2594,Z3756⟩,⟨⟨Z796,Z6552,Z796,Z796⟩,⟨Z1648,(R Z7465 u104 104),Z1648,Z1648⟩,(R u57 Z2948 57),(R Z4797 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5300,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,Z6886,Z1141,Z1141⟩,(R u108 Z2254 108),Z3270⟩,⟨⟨Z384,(R Z5747 u56 56),Z384,Z384⟩,⟨(R u27 Z1377 27),Z7056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2420,Z3496⟩,⟨⟨Z691,Z6124,Z691,Z691⟩,⟨Z1529,(R (R Z7251 u10 10) u74 74),Z1529,Z1529⟩,(R u52 Z2671 52),Z3858⟩,⟨⟨Z823,(R Z6723 u104 104),Z823,Z823⟩,⟨(R Z1761 u97 97),Z7673,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z5366,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R (R Z6912 u10 10) u74 74),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R u108 Z2274 108),Z3304⟩,⟨⟨(R Z455 u74 74),Z5851,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1396 27),Z7112,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2449,Z3603⟩,⟨⟨(R Z723 u74 74),(R (R Z6194 u10 10) u74 74),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u27 Z1554 27),(R Z7335 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2800 u117 117),Z4195⟩,⟨⟨(R u18 Z907 18),(R (R Z6749 u10 10) u74 74),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u99 Z1848 99),(R Z7805 u104 104),(R u99 Z1848 99),(R u99 Z1848 99)⟩,(R u121 Z3132 121),Z4922⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5397,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1233,Z6945,Z1233,Z1233⟩,Z2329,Z3341⟩,⟨⟨(R u108 Z598 108),Z5984,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1446,Z7162,Z1446,Z1446⟩,Z2541,Z3690⟩,⟨⟨Z768,Z6452,Z768,Z768⟩,⟨Z1620,Z7389,Z1620,Z1620⟩,Z2900,(R Z4763 u8 8)⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z6778,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,(R u37 Z1960 37),Z3187,Z5087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5197,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1113 18),(R Z6857 u104 104),(R u18 Z1113 18),(R u18 Z1113 18)⟩,(R u108 Z2157 108),(R Z3233 u55 55)⟩,⟨⟨(R Z323 u8 8),(R Z5469 u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7028,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2382,Z3437⟩,⟨⟨(R Z669 u69 69),Z6062,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1506,(R (R (R Z7230 u10 10) u74 74) u104 104),Z1506,Z1506⟩,(R u52 Z2649 52),Z3792⟩,⟨⟨Z805,(R Z6618 u104 104),Z805,Z805⟩,⟨Z1653,Z7478,Z1653,Z1653⟩,(R u57 Z2955 57),(R Z4808 u8 8)⟩⟩,⟨⟨⟨Z88,Z5321,Z88,Z88⟩,⟨Z1156,(R Z6893 u104 104),Z1156,Z1156⟩,(R u108 Z2258 108),Z3277⟩,⟨⟨Z391,Z5774,Z391,Z391⟩,⟨(R u91 Z1381 91),Z7063,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2429 u103 103),Z3547⟩,⟨⟨Z705,Z6131,Z705,Z705⟩,⟨Z1536,(R (R (R Z7266 u10 10) u74 74) u104 104),Z1536,Z1536⟩,Z2758,Z3863⟩,⟨⟨Z827,Z6730,Z827,Z827⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z7691,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5371,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u119 Z1193 119),Z6922,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R u37 Z2285 37),Z3310⟩,⟨⟨(R u27 Z522 27),(R Z5863 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1401 27),Z7122,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2461 u44 44),Z3616⟩,⟨⟨Z733,(R (R Z6222 u10 10) u74 74),Z733,Z733⟩,⟨(R u91 Z1580 91),(R Z7354 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R Z2804 u117 117),(R (R Z4747 u8 8) u56 56)⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R Z7816 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z3144 121),(R Z5043 u56 56)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5402,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1240,Z6977,Z1240,Z1240⟩,Z2348,Z3357⟩,⟨⟨(R u108 Z610 108),(R Z5998 u104 104),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1469 u21 21),(R (R Z7173 u10 10) u74 74),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u52 (R u18 Z2554 18) 52),Z3696⟩,⟨⟨Z773,(R Z6464 u104 104),Z773,Z773⟩,⟨Z1626,Z7428,Z1626,Z1626⟩,(R u121 Z2931 121),(R Z4767 u8 8)⟩,⟨⟨(R u85 Z1069 85),(R Z6785 u104 104),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R (R Z2032 u38 38) u56 56),Z3195,Z5092⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5213,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u85 Z1124 85),Z6869,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R Z2194 u35 35) u44 44),(R u119 Z3246 119)⟩,⟨⟨(R Z347 u69 69),Z5587,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u18 Z1325 18),(R (R Z7041 u10 10) u74 74),(R u18 Z1325 18),(R u18 Z1325 18)⟩,Z2403,Z3469⟩,⟨⟨Z674,Z6080,Z674,Z674⟩,⟨Z1511,(R (R Z7237 u10 10) u74 74),Z1511,Z1511⟩,(R u52 Z2657 52),Z3811⟩,⟨⟨Z811,Z6680,Z811,Z811⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7640,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2977 121),(R Z4814 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5333,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1177 85),Z6900,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2263 108),Z3292⟩,⟨⟨(R Z402 u104 104),Z5780,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1385 91),Z7072,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2434 u103 103),Z3564⟩,⟨⟨Z712,Z6158,Z712,Z712⟩,⟨Z1545,(R (R Z7278 u10 10) u74 74),Z1545,Z1545⟩,(R (R Z2777 u38 38) u56 56),Z3875⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6737,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z7745 u104 104),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,(R Z3075 u44 44),(R Z4886 u8 8)⟩⟩,⟨⟨⟨Z179,Z5377,Z179,Z179⟩,⟨Z1206,Z6929,Z1206,Z1206⟩,(R u101 Z2310 101),Z3314⟩,⟨⟨(R u91 Z550 91),Z5954,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1423 91),Z7132,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2473 108),Z3633⟩,⟨⟨Z754,Z6250,Z754,Z754⟩,⟨(R u91 Z1591 91),Z7361,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u119 Z2850 119),(R Z4754 u8 8)⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),(R (R Z6763 u10 10) u74 74),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z7847,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,Z3168,Z5076⟩⟩,⟨⟨⟨Z287,(R Z5413 u56 56),Z287,Z287⟩,⟨Z1247,(R Z6993 u104 104),Z1247,Z1247⟩,(R Z2354 u38 38),Z3375⟩,⟨⟨Z639,Z6018,Z639,Z639⟩,⟨(R u85 Z1482 85),(R (R Z7182 u10 10) u74 74),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2573,Z3745⟩,⟨⟨Z777,Z6522,Z777,Z777⟩,⟨Z1636,Z7441,Z1636,Z1636⟩,(R u121 Z2936 121),(R Z4784 u8 8)⟩,⟨⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6792,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3199,Z5116⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26614 ok26614)
