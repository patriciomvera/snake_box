import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37686 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 8191237171017337569328) (lf 57349)) (node (lf 1026919682362589316) (lf 954865384912748602) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 106115557171377) (lf 9298167914032467279916) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500754985) (lf 1062924286098538504) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 92369178402950) (lf 3539301) (lf 130855037943876) (lf 92369178402950)) (node (lf 1433647) (lf 1135043458626453624) (lf 1433647) (lf 1433647)) (node (lf 15906611405) (lf 1112516660436992008) (lf 15906611405) (lf 15906611405)) (node (lf 140203907735787) (lf 8117459183229922230286) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642887) (lf 14228217940) (lf 129757271130206) (lf 14429642887)) (node (lf 16443154581) (lf 16107601972) (lf 16443154581) (lf 16443154581)) (node (lf 14967070931) (lf 13154803780) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 8117459186528457113620) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550765582) (lf 1116979578335592478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723839311901) (lf 7084360458003596869660) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313249) (lf 7231763262812585050120) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 14898937882) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1138823) (lf 3522875) (lf 122057602613296) (lf 1138823)) (node (lf 1384489) (lf 131954281373760) (lf 1384489) (lf 1384489)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 1080992019110461608) (lf 8781713103371979554824) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95667109314694) (lf 3342703) (lf 13288210502) (lf 95667109314694)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 882803943187972116) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990184) (lf 9530507278) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 828750302635278472) (lf 17046790270) (lf 8781713150650979549278) (lf 828750302635278472)) (node (lf 2023575) (lf 16107864148) (lf 2023575) (lf 2023575)) (node (lf 139103322218715) (lf 990900781685899334) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 8781650059574266019860) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793629) (lf 1008913530189774888) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021021) (lf 9298113862040845713436) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930162520133) (lf 846751500763086856) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889394241) (lf 792721500716531744) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 565253) (lf 3539273) (lf 108864268189756) (lf 565253)) (node (lf 15637881001) (lf 1008923977362178134) (lf 15637881001) (lf 15637881001)) (node (lf 126457193447558) (lf 1135039060378615872) (lf 126457193447558) (lf 126457193447558)) (node (lf 68726792429613) (lf 1044913185855062030) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 8781641079862801956934) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 16107421726) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 974874) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056439) (lf 1044916484389945364) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 1144021517937393688) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526441) (lf 16913399932) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 127555362160720) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 96762392346650) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454623) (lf 131954482970668) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808193998979228) (lf 9372062967922403770396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15906709733) (lf 8707583853505326350344) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 8707745996286051516448) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 8191246189211708604484) (lf 13355786375)) (node (lf 1417261) (lf 131956697751652) (lf 1417261) (lf 1417261)) (node (lf 745539) (lf 1135043461646352504) (lf 745539) (lf 745539)) (node (lf 132507057627309) (lf 8560081961807954444302) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230220957885309074) (lf 10604339230) (lf 1062970465587003472) (lf 7822230220957885309074)) (node (lf 417827) (lf 116559775957036) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 1112496871911751728) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566549) (lf 7231970434992514236436) (lf 8389566549) (lf 8389566549))) (node (node (lf 103914654638229) (lf 131954482839580) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 8412471988117571960860) (lf 1548349) (lf 1548349)) (node (lf 140202699612319) (lf 1048627) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180221) (lf 1044942872669356058) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12148088995) (lf 1144009972192886830) (lf 12148088995) (lf 12148088995)) (node (lf 12819226783) (lf 1080959579623637036) (lf 12819226783) (lf 12819226783)) (node (lf 128108608643271) (lf 107761266884616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490077) (lf 8707854082677108604960) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3326257) (lf 891809488611885104) (lf 155655)) (node (lf 2751782947) (lf 131954483085370) (lf 2751782947) (lf 2751782947)) (node (lf 7121298999747529801888) (lf 1135039059036438572) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047258153) (lf 127552476479496) (lf 7047258153) (lf 7047258153))) (node (node (lf 17985404932) (lf 3539303) (lf 8707854102468317904964) (lf 17985404932)) (node (lf 26941189316623) (lf 1144052856904466556) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747535) (lf 882803942785318926) (lf 7449747535) (lf 7449747535)) (node (lf 131407411994799) (lf 891790800135438350) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330428900450345598996) (lf 15033524320) (lf 130857453863016) (lf 10330428900450345598996)) (node (lf 1564857) (lf 123157785346106) (lf 1564857) (lf 1564857)) (node (lf 68725987057755) (lf 1044942877702815812) (lf 68725987057755) (lf 68725987057755)) (node (lf 2040055) (lf 1044916484390387732) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326799) (lf 1144021518340046878) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570745373) (lf 7822257242551085383708) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212065) (lf 8707502788712033533960) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555360443678910) (lf 1048602) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1204363) (lf 3350935) (lf 11812208688) (lf 1204363)) (node (lf 10920940896786378440712) (lf 1135012668542779456) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953940565910645915652) (lf 1144046258828066868) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 7305577264003856629774) (lf 1925227) (lf 1925227))) (node (node (lf 1812111379) (lf 3424627) (lf 1062958370958999622) (lf 1812111379)) (node (lf 1071953480082833550) (lf 16107405340) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698569875) (lf 135799618797588) (lf 14698569875) (lf 14698569875)) (node (lf 132507124957360) (lf 8781641049076476379150) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 50031738724379) (lf 711652313336627224) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825639449) (lf 139652339056726) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928845) (lf 1112518863621029958) (lf 123709890928845) (lf 123709890928845)) (node (lf 2056315) (lf 846764694902669338) (lf 2056315) (lf 2056315))) (node (node (lf 35736342732825) (lf 1116999921246863400) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557073053) (lf 1080987066340999196) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418583777378) (lf 990866690986426376) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3162371) (lf 8781442900588476366880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 122058407919676) (lf 13221568645)) (node (lf 128104984289417) (lf 1144031966183538774) (lf 128104984289417) (lf 128104984289417)) (node (lf 4765294601) (lf 9372081002112122585152) (lf 4765294601) (lf 4765294601)) (node (lf 13429788191944845590572) (lf 87970459942926) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108257235091) (lf 3539325) (lf 8781695123058330501190) (lf 117108257235091)) (node (lf 106114751766697) (lf 94569274638376) (lf 106114751766697) (lf 106114751766697)) (node (lf 1098995421161226388) (lf 130853897093146) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056403) (lf 7305631310497920057364) (lf 2056403) (lf 2056403))) (node (node (lf 6241361947) (lf 774704902311346204) (lf 6241361947) (lf 6241361947)) (node (lf 16711622825) (lf 139654889193596) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701855) (lf 130853897093200) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 1044931877552914458) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123708011454617) (lf 1135014320024813612) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592287) (lf 9150449844055423057960) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079493) (lf 96766150443016) (lf 134706081079493) (lf 134706081079493)) (node (lf 3293455) (lf 108862389141536) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355901063) (lf 3342685) (lf 891820486949388356) (lf 13355901063)) (node (lf 499757) (lf 131956831969382) (lf 499757) (lf 499757)) (node (lf 1679555) (lf 806225706286743560) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 8117414147233648443406) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1237015) (lf 11543863340) (lf 1071978764487606352) (lf 1237015)) (node (lf 1466515) (lf 136350985551916) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 12013928496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852433461) (lf 8707709960891962720276) (lf 7852433461) (lf 7852433461))) (node (node (lf 103364831715476) (lf 1135014318951071772) (lf 103364831715476) (lf 103364831715476)) (node (lf 68723839311931) (lf 6862963500321660567580) (lf 68723839311931) (lf 68723839311931)) (node (lf 1144037465621479582) (lf 1112516666074136668) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664395965) (lf 108857020432410) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15369412771) (lf 878307492533633076) (lf 15369412771) (lf 15369412771)) (node (lf 70922862583857) (lf 9297969755648862617644) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407143526599) (lf 8781532959386884407304) (lf 131407143526599) (lf 131407143526599)) (node (lf 3178785) (lf 8781650066171335786528) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 8781541988576371720240) (lf 548883)) (node (lf 11745435815) (lf 1144016569262653498) (lf 11745435815) (lf 11745435815)) (node (lf 869299194036617376) (lf 9372080991117006307372) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608659625) (lf 8191345235418162102280) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1171471) (lf 3260781) (lf 8781650085962545086532) (lf 1171471)) (node (lf 3154436111) (lf 102264782405656) (lf 3154436111) (lf 3154436111)) (node (lf 5302181903) (lf 9529876494) (lf 5302181903) (lf 5302181903)) (node (lf 1080995317913796782) (lf 1062927584633421838) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88520954912905) (lf 15302418532) (lf 15972958318) (lf 88520954912905)) (node (lf 1564851) (lf 138550948364346) (lf 1564851) (lf 1564851)) (node (lf 68725987057693) (lf 1112519962998456388) (lf 68725987057693) (lf 68725987057693)) (node (lf 2039929) (lf 122055723565076) (lf 2039929) (lf 2039929))) (node (node (lf 855771900802154638) (lf 878297596123529256) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 106115557187765) (lf 9297996768450533867548) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101313184) (lf 6936642379230459625480) (lf 15101313184) (lf 15101313184)) (node (lf 70927023841401) (lf 1071977664975962138) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1597587) (lf 3522881) (lf 8781650074967428808752) (lf 1597587)) (node (lf 15637749927) (lf 963886881576763476) (lf 15637749927) (lf 15637749927)) (node (lf 1026932878448541828) (lf 9298167921729048674362) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040960235) (lf 8559955861018387841038) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 3252619) (lf 122059079008326) (lf 14161207443)) (node (lf 1450033) (lf 92369580261406) (lf 1450033) (lf 1450033)) (node (lf 12544308438262509879364) (lf 98418102239258) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007715) (lf 8781713106670514438158) (lf 1007715) (lf 1007715))) (node (node (lf 10404368998033204142098) (lf 878307490654584856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120705081) (lf 138553498501216) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218653) (lf 655411) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523833403) (lf 10737680410) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756950164884652056) (lf 878297596391964716) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 8486529180390187106332) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132963) (lf 1071931485487054856) (lf 130307766132963) (lf 130307766132963)) (node (lf 3547567) (lf 8191201133424225517600) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3260753) (lf 12617515068) (lf 1105927)) (node (lf 7181033517) (lf 131956429316192) (lf 7181033517) (lf 7181033517)) (node (lf 7047094341) (lf 1144046261780856928) (lf 7047094341) (lf 7047094341)) (node (lf 132507057873069) (lf 8707583856803861233678) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 3441023) (lf 14764703824) (lf 99516339658901)) (node (lf 864788446912544936) (lf 16107503656) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 52232641470535) (lf 891811143248035872) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 8560009907512451268628) (lf 1728691) (lf 1728691))) (node (node (lf 4093911069) (lf 864776899690758172) (lf 4093911069) (lf 4093911069)) (node (lf 4094124059) (lf 9150395792063801491480) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424395685918) (lf 16577708126) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889361469) (lf 1044938474622779418) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1008911880453079192) (lf 864786795295408174) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341871) (lf 8486529186987256873000) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 7231970428395444469768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375385) (lf 87969520812064) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2751668233) (lf 3318163) (lf 1044942872669454404) (lf 2751668233)) (node (lf 59927477755949) (lf 136355549110392) (lf 59927477755949) (lf 59927477755949)) (node (lf 1794243) (lf 891787497708085256) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 8117450176030667472910) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893331) (lf 11677491246) (lf 127551939608656) (lf 10268893331)) (node (lf 11363716797751741530132) (lf 105564793733166) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6376087635) (lf 12617932860) (lf 6376087635) (lf 6376087635)) (node (lf 16712114357) (lf 107762072190996) (lf 16712114357) (lf 16712114357))) (node (node (lf 990895282853224596) (lf 837756401438113822) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33539064438813) (lf 1080958479038251036) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051153) (lf 135804585246814) (lf 53332690051153) (lf 53332690051153)) (node (lf 1139548161054572732) (lf 655386) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15369412777) (lf 1026927929504596020) (lf 15369412777) (lf 15369412777)) (node (lf 70922862469153) (lf 9150449846254446313516) (lf 70922862469153) (lf 70922862469153)) (node (lf 9076843046387410583718) (lf 8117459179931387346952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3375401) (lf 103365904662576) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1044931877553176624) (lf 1138821)) (node (lf 11745419399) (lf 1008911878976176192) (lf 11745419399) (lf 11745419399)) (node (lf 680003) (lf 7084387492795500675124) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 8781650052977196253192) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1216014782356905990) (lf 3211631) (lf 1044942874280263748) (lf 1216014782356905990)) (node (lf 131403519221927) (lf 94568469331996) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223439) (lf 1044933529370951694) (lf 6510223439) (lf 6510223439)) (node (lf 132507192107241) (lf 122055320911886) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6789122479188201341064) (lf 16644137080) (lf 8707908158857985982556) (lf 6789122479188201341064)) (node (lf 1564823) (lf 136352327729216) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441861148) (lf 13288128563) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 13872496543863466164280) (lf 9933160468) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 999903581552427150) (lf 878307491728326696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665325) (lf 9150449837458353291292) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 8117233999950018412552) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 1071984262045827098) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 73733) (lf 3227973) (lf 8560172059089269456956) (lf 73733)) (node (lf 12416589993) (lf 131955624009812) (lf 12416589993) (lf 12416589993)) (node (lf 6912925767) (lf 9298167925027583557696) (lf 6912925767) (lf 6912925767)) (node (lf 16846282987) (lf 882783596853805070) (lf 16846282987) (lf 16846282987))) (node (node (lf 46731190542357) (lf 3449251) (lf 13288603718) (lf 46731190542357)) (node (lf 35737416605737) (lf 116558836432926) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 12013142042) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056437) (lf 891794094777647124) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 1026927927625547800) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 138553766936676) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344028) (lf 120958292295760) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 1062937480237678618) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910173) (lf 1008900883859898412) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401697964) (lf 1117024659453181980) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15906676963) (lf 87970057289736) (lf 15906676963) (lf 15906676963)) (node (lf 3195149) (lf 107762877497376) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3490133) (lf 8707908141265799938108) (lf 4764852231)) (node (lf 1342130966160048162) (lf 1135030264486920288) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1477237857751449668) (lf 1080990369707769956) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 132507057823949) (lf 792711605111881742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136316053) (lf 10201686040) (lf 15972810832) (lf 117110136316053)) (node (lf 1080969475564880040) (lf 95669054717996) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 12618104422856248573974) (lf 1062947929088426016) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121131109) (lf 792714903646765076) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241361941) (lf 1008892087766876188) (lf 6241361941) (lf 6241361941)) (node (lf 1126004373065261234) (lf 8412426952121298173980) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025162911) (lf 16577790056) (lf 123710025162911) (lf 123710025162911)) (node (lf 114852675792889672658288700) (lf 107757508788250) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 811043) (lf 1026927929101942830) (lf 811043) (lf 811043)) (node (lf 17114341567) (lf 9150620980841263448104) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 8560136001704948105224) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195163) (lf 129753110380576) (lf 3195163) (lf 3195163)))) (node (node (node (lf 756688309476966532) (lf 3375461) (lf 120959433146436) (lf 756688309476966532)) (node (lf 15906250925) (lf 139654083993726) (lf 15906250925) (lf 15906250925)) (node (lf 1925259) (lf 12013600776) (lf 1925259) (lf 1925259)) (node (lf 13503584176538450182222) (lf 8781532962685419290638) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671546515) (lf 12483387450) (lf 129757136912476) (lf 10671546515)) (node (lf 16443187381) (lf 139649654702126) (lf 16443187381) (lf 16443187381)) (node (lf 8255135771) (lf 891820490371940420) (lf 8255135771) (lf 8255135771)) (node (lf 16443547861) (lf 8707745989688981749780) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165839) (lf 1008893187278503966) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 6862972507520915324956) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332689952801) (lf 129754385612908) (lf 53332689952801) (lf 53332689952801)) (node (lf 2089087) (lf 129749620490266) (lf 2089087) (lf 2089087))) (node (node (lf 15369412741) (lf 1135014320561684532) (lf 15369412741) (lf 15369412741)) (node (lf 96718788228421268019740704) (lf 1080980470344876076) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66527500755045) (lf 891787501600555016) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522857) (lf 7305793455477668479024) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 8560172052492199690288) (lf 155653)) (node (lf 1026919682631024772) (lf 954870335869190202) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 106115557171361) (lf 9371954890327439704108) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274537) (lf 1071931485487497224) (lf 7047274537) (lf 7047274537))) (node (node (lf 92369178402948) (lf 3359079) (lf 13154385988) (lf 92369178402948)) (node (lf 4228259887) (lf 1144050654123114616) (lf 4228259887) (lf 4228259887)) (node (lf 129757137707204) (lf 1062947927477813256) (lf 129757137707204) (lf 129757137707204)) (node (lf 140203907735783) (lf 8191246159524894654478) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7895918115861830975622) (lf 14228676692) (lf 130856782774366) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 138550545711156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846151899) (lf 16577495108) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8707754996888236507156) (lf 1040503) (lf 1040503))) (node (node (lf 88521357582479) (lf 1116999920575774750) (lf 88521357582479) (lf 88521357582479)) (node (lf 33538661785629) (lf 9150395794262824747036) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010214945) (lf 639585919246123016) (lf 70925010214945) (lf 70925010214945)) (node (lf 140204578824383) (lf 15570108442) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1204359) (lf 3178813) (lf 127555160834096) (lf 1204359)) (node (lf 26940786663433) (lf 131954483134528) (lf 26940786663433) (lf 26940786663433)) (node (lf 1859779) (lf 1080969475765305396) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425576) (lf 1071931486695702536) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95668115988618) (lf 3482023) (lf 990900775847329862) (lf 95668115988618)) (node (lf 131404458745999) (lf 116558702215196) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1112496870032703508) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919587504) (lf 8191345238716696985614) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 828750302635262088) (lf 17047249022) (lf 8781713156148537688168) (lf 828750302635262088)) (node (lf 9076653869361316282518) (lf 138552693194836) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103053766869) (lf 1044943977214443590) (lf 139103053766869) (lf 139103053766869)) (node (lf 136905708437688) (lf 8707908119275567382548) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 35736342749209) (lf 1026927928699289640) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115557138605) (lf 8265105201110486532124) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930430971973) (lf 882780298318921736) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926620958785) (lf 96767761055776) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 8781541995173441486908) (lf 4630683653)) (node (lf 15637749897) (lf 1026938375871692886) (lf 15637749897) (lf 15637749897)) (node (lf 1035945575395639430) (lf 1144046259633373248) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441399517284) (lf 6493974567954688507918) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 83418980840616371656237074) (lf 3375485) (lf 8560289158177139441734) (lf 83418980840616371656237074)) (node (lf 106114751783081) (lf 136350046027806) (lf 106114751783081) (lf 106114751783081)) (node (lf 1098999269653364932) (lf 2023450) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023635) (lf 81372450603028) (lf 2023635) (lf 2023635))) (node (node (lf 1946378261) (lf 878288799225069596) (lf 1946378261) (lf 1946378261)) (node (lf 12953526425) (lf 17047617662) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 135805256138832) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 11811553306) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677893785) (lf 1116987274916986924) (lf 106113677893785) (lf 106113677893785)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 134705812644037) (lf 8781370829800298774536) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162383) (lf 8781532972581023940640) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3195229) (lf 8560181070686570725444) (lf 10134610055)) (node (lf 4094042157) (lf 1117018065000661092) (lf 4094042157) (lf 4094042157)) (node (lf 876611) (lf 1144050660901109880) (lf 876611) (lf 876611)) (node (lf 139104127590605) (lf 7231970431693979353102) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 1071977664975962192) (lf 7822230218758660702340)) (node (lf 1482931) (lf 123156845821996) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 891811144321777712) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566517) (lf 103364025614356) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682645) (lf 1116978478823964700) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026805) (lf 1080956280014962716) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 1466496) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067049149) (lf 1062957271447273498) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 15369314467) (lf 1144021519413788718) (lf 15369314467) (lf 15369314467)) (node (lf 17114325167) (lf 6862999537914772619308) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 8117450172732132589576) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359007) (lf 8781641058972081029152) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 108863462883376) (lf 286727)) (node (lf 3154452519) (lf 1116994971498381370) (lf 3154452519) (lf 3154452519)) (node (lf 869299194305118384) (lf 1144046258291195948) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032745) (lf 129751499767816) (lf 8121032745) (lf 8121032745))) (node (node (lf 17985536004) (lf 3178861) (lf 8781641078763290329156) (lf 17985536004)) (node (lf 61026184060967) (lf 85772107743256) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465167) (lf 891811142040076302) (lf 5436465167) (lf 5436465167)) (node (lf 140203773485231) (lf 9530114062) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 88520954929301) (lf 15033172035) (lf 15570305128) (lf 88520954929301)) (node (lf 1515687) (lf 125356808634426) (lf 1515687) (lf 1515687)) (node (lf 68725718605853) (lf 1112516664463523908) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089207) (lf 1071938082557263892) (lf 2089207) (lf 2089207))) (node (node (lf 122608365609119) (lf 774711504212951080) (lf 122608365609119) (lf 122608365609119)) (node (lf 95509714830349899919622172) (lf 8264979100320919928860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101313244) (lf 8781289765007005958152) (lf 15101313244) (lf 15101313244)) (node (lf 1148555360443547838) (lf 999920069864292378) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1335435) (lf 3375425) (lf 8191345257408394657840) (lf 1335435)) (node (lf 89464347826477860678582280) (lf 1135014321366990912) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 125908377247941) (lf 8265006138411358617658) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 666610815545278478) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3473779) (lf 1071965570347958342) (lf 5570207763)) (node (lf 1071961176731410574) (lf 136349911810076) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8043744303020015894674) (lf 9932529684) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506990739632) (lf 8707863079980758712334) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 32437673615379) (lf 878294296514854936) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120639541) (lf 125359358771296) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 1071965574978715718) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 882793492458504218) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293661) (lf 1135014319756378152) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472877) (lf 9150593952646429409308) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134568226422340206660) (lf 999873890375385096) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3227907) (lf 7231970441589584003104) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1220741) (lf 3342667) (lf 127555966140476) (lf 1220741)) (node (lf 128105521160329) (lf 1026943873429831776) (lf 128105521160329) (lf 128105521160329)) (node (lf 7047094343) (lf 1080981572540874836) (lf 7047094343) (lf 7047094343)) (node (lf 1639378441399468076) (lf 8117288046444081840142) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 99516339626131) (lf 3359103) (lf 1044943973791891526) (lf 99516339626131)) (node (lf 132503030833321) (lf 95668786282536) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002017000365523092) (lf 12013535258) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056371) (lf 720657309608706068) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 878296495806578716) (lf 51131384569883) (lf 51131384569883)) (node (lf 16711622809) (lf 7822122132363240767512) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 135805658841168) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727732019293) (lf 882808885621522458) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 864779649745649816) (lf 1144008872681259052) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523358271) (lf 9371810772940340330536) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 8117360100739585015816) (lf 16443613413) (lf 16443613413)) (node (lf 3326223) (lf 10738073632) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13356032135) (lf 3162463) (lf 13153992772) (lf 13356032135)) (node (lf 7315365933) (lf 1117019164512288870) (lf 7315365933) (lf 7315365933)) (node (lf 1794253) (lf 806232303356608520) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 7305793436785970806798) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080579607) (lf 11543273516) (lf 122054381387856) (lf 2080579607)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 16577331248) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 8781496937186935144468) (lf 16980582645) (lf 16980582645))) (node (node (lf 120957017759892) (lf 878294296917508126) (lf 120957017759892) (lf 120957017759892)) (node (lf 33539064504365) (lf 7084324429206577840156) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621446814) (lf 1071977669606621276) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104127525053) (lf 13288128538) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12148121769) (lf 954870335466537012) (lf 12148121769) (lf 12148121769)) (node (lf 35738221944865) (lf 7084387488397454164012) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143297191) (lf 882780302345797640) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211553) (lf 999887086797176864) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 11811815472) (lf 548899)) (node (lf 15503532199) (lf 1144021520219095098) (lf 15503532199) (lf 15503532199)) (node (lf 869298094524989600) (lf 1080969475362652206) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 136905372803303) (lf 8707854069482969071624) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 25840603750407) (lf 3309933) (lf 999906878006476868) (lf 25840603750407)) (node (lf 7449468967) (lf 123155503644696) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 12013649934) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788374702) (lf 1071934784022380558) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 101715631349909) (lf 15436636262) (lf 8707863122861712195676) (lf 101715631349909)) (node (lf 1466535) (lf 139650460008506) (lf 1466535) (lf 1466535)) (node (lf 68725718556701) (lf 107764153057348) (lf 68725718556701) (lf 68725718556701)) (node (lf 13872528070710259515496) (lf 127553281785876) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 999887088878010510) (lf 878300894658461736) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 106115557187757) (lf 9371783744745506291740) (lf 106115557187757) (lf 106115557187757)) (node (lf 15101296800) (lf 7231790284410349322248) (lf 15101296800) (lf 15101296800)) (node (lf 70927023841377) (lf 120954869743642) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1597603) (lf 3547567) (lf 7305793462074738245692) (lf 1597603)) (node (lf 97318121824393) (lf 1008922877850550356) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276495052932) (lf 1144046259230720058) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726115) (lf 8707529813608332689422) (lf 15906726115) (lf 15906726115))) (node (node (lf 945853788350218387) (lf 3375481) (lf 127556637229126) (lf 945853788350218387)) (node (lf 26941189365801) (lf 94568603549726) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879316) (lf 107764152565786) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 811091) (lf 720657306387431444) (lf 811091) (lf 811091))) (node (node (lf 10404369013426501156891) (lf 954870333587488792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3825541145) (lf 139653010145376) (lf 3825541145) (lf 3825541145)) (node (lf 139103053717661) (lf 1466448) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 990879885126008858) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 837764098019508268) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 1080989265364287516) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425541) (lf 74775380836360) (lf 128108474425541) (lf 128108474425541)) (node (lf 3383707) (lf 8560136014899087638560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3293521) (lf 8560280145480326545468) (lf 1006706695)) (node (lf 7181131821) (lf 1117015862219309152) (lf 7181131821) (lf 7181131821)) (node (lf 5436383241) (lf 9298276029010826690656) (lf 5436383241) (lf 5436383241)) (node (lf 130307900350637) (lf 6936768483318561112078) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 117108525703317) (lf 3309953) (lf 14898937936) (lf 117108525703317)) (node (lf 8855301943827497320616) (lf 136350717116456) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 47834326425623) (lf 98417028759584) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056518695862450) (lf 6936768486617095995412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241394717) (lf 878307490923020316) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665754) (lf 6862900449926877265948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862875) (lf 15570108467) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727329366109) (lf 1062952873400696858) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1008911880453062808) (lf 878307492130979886) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575611) (lf 1080989266169593896) (lf 12953575611) (lf 12953575611)) (node (lf 1892455) (lf 7305757404690416893960) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 120957017227296) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740061028098481635332) (lf 3342687) (lf 1062957271447371844) (lf 9740061028098481635332)) (node (lf 7315267629) (lf 136355549569144) (lf 7315267629) (lf 7315267629)) (node (lf 1925315) (lf 891811141637423112) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 8191237152325639897102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671562903) (lf 13087653934) (lf 130850474541136) (lf 10671562903)) (node (lf 12685090997) (lf 123156980039726) (lf 12685090997) (lf 12685090997)) (node (lf 8255168603) (lf 12617441340) (lf 8255168603) (lf 8255168603)) (node (lf 16980549861) (lf 8117450179329202356244) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 864777999202385950) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 9150359765465805717532) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329693) (lf 1112518865902731368) (lf 70925010329693) (lf 70925010329693)) (node (lf 1139548160517701820) (lf 120952453726234) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15369314437) (lf 131953476067380) (lf 15369314437) (lf 15369314437)) (node (lf 96716463925156082222497824) (lf 9298023798844391161900) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9076870068535266164902) (lf 8191246156226359771144) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408169) (lf 8117414165925346115632) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1062946276331094064) (lf 1204357)) (node (lf 15503581351) (lf 1008913531800387648) (lf 15503581351) (lf 15503581351)) (node (lf 811075) (lf 8264979113515059462196) (lf 811075) (lf 811075)) (node (lf 136904835899561) (lf 999873892657643528) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1216014783430647814) (lf 3260783) (lf 8781713136357328388164) (lf 1216014783430647814)) (node (lf 105015240155279) (lf 95667980976156) (lf 105015240155279) (lf 105015240155279)) (node (lf 184724396580942) (lf 1112516660839645198) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192107185) (lf 127552879132686) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 720660063086346376) (lf 16644595832) (lf 1044956068419797084) (lf 720660063086346376)) (node (lf 2023615) (lf 138551351017536) (lf 2023615) (lf 2023615)) (node (lf 12839492372788973043740) (lf 13289021510) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 13872528070710259417144) (lf 8560280123490093989908) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1318945) (lf 954870334661230632) (lf 1318945) (lf 1318945)) (node (lf 103916399665309) (lf 9298023790048298139676) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 8707529810309797806088) (lf 15504007331) (lf 15504007331)) (node (lf 70927023611969) (lf 127551939608602) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 8707746011679214305340) (lf 1409359877)) (node (lf 11879653513) (lf 1117009268907638868) (lf 11879653513) (lf 11879653513)) (node (lf 127008023044231) (lf 9371954901322555981888) (lf 127008023044231) (lf 127008023044231)) (node (lf 1126030764565946594) (lf 891790796242763790) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 46732801155093) (lf 3473785) (lf 8191345269503022563398) (lf 46732801155093)) (node (lf 1369121227842879528) (lf 117658348077086) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134705007206597) (lf 16576544794) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007267) (lf 81369229377556) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 131954482806808) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 139653278580836) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811278492) (lf 135804450734160) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816747) (lf 846773490995822618) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954589) (lf 1035935128222482476) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298023808194401697948) (lf 1135039057962696732) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15369789637) (lf 8117288043145546956808) (lf 15369789637) (lf 15369789637)) (node (lf 3244301) (lf 8117450185926272122912) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 891820483728162884) (lf 9597689991)) (node (lf 1342130966965370924) (lf 1144037459983581280) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1477237857080344584) (lf 9150621013826612281444) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 132507057823917) (lf 96766553096206) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136348821) (lf 13087473688) (lf 1048656) (lf 117110136348821)) (node (lf 1080969475564863656) (lf 98967589650476) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122609976631495) (lf 98417029152800) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131093) (lf 96766955749396) (lf 8121131093) (lf 8121131093))) (node (node (lf 51131384569877) (lf 1008913529384468508) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004373065261234) (lf 9297870667660967264284) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862815) (lf 15839158380) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672121417788) (lf 13153894426) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 131954482987054) (lf 1368227) (lf 1368227)) (node (lf 12819325103) (lf 1117024660258488360) (lf 12819325103) (lf 12819325103)) (node (lf 108203214755541699262988326) (lf 8781496930589865377800) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277083) (lf 130852622024736) (lf 3277083) (lf 3277083)))) (node (node (node (lf 83572078723204) (lf 3391845) (lf 122058944790596) (lf 83572078723204)) (node (lf 130304812916909) (lf 139654083887171) (lf 130304812916909) (lf 130304812916909)) (node (lf 1053962173263921290) (lf 990890333439754248) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 13503584176538450182190) (lf 882783600880680974) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14429642899) (lf 13087752250) (lf 130856648556636) (lf 14429642899)) (node (lf 12685058197) (lf 102266661453876) (lf 12685058197) (lf 12685058197)) (node (lf 14967087323) (lf 1112497972765573188) (lf 14967087323) (lf 14967087323)) (node (lf 16443547829) (lf 8781532965983954173972) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044242358287) (lf 1008913529518686238) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311925) (lf 8412499009715336232988) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329633) (lf 130853897240686) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023726687) (lf 130849266335770) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 810742502202294404) (lf 1144021519816441908) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 106115691421873) (lf 9298113870836938735660) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274597) (lf 9127460872) (lf 7047274597) (lf 7047274597)) (node (lf 3162411) (lf 882802289357127728) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 8707746005082144538672) (lf 286725)) (node (lf 1026919682631073924) (lf 1008913531397734458) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 106115557105825) (lf 1080990365949673516) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121032805) (lf 120955406614536) (lf 8121032805) (lf 8121032805))) (node (node (lf 1171595) (lf 3408231) (lf 8191345268403510935620) (lf 1171595)) (node (lf 3288719375) (lf 1144050657881211000) (lf 3288719375) (lf 3288719375)) (node (lf 5436465223) (lf 806232303759261710) (lf 5436465223) (lf 5436465223)) (node (lf 132507192058031) (lf 8707754993589701623822) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253401) (lf 14362435670) (lf 14899216478) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 105565599039546) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1126021967399051474) (lf 999906881429028932) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 974951) (lf 9932767252) (lf 974951) (lf 974951))) (node (node (lf 122606352326807) (lf 1134993976845107230) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810925) (lf 9297969746852769595420) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450695248) (lf 78074452492296) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 140203773386943) (lf 15838576666) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335431) (lf 3277117) (lf 129754184122416) (lf 1335431)) (node (lf 57727649128457) (lf 1116998270033264704) (lf 57727649128457) (lf 57727649128457)) (node (lf 1613893) (lf 9298023803242437673012) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465768) (lf 6936642382528994508814) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 783713206178758790) (lf 3359091) (lf 999907975236288582) (lf 783713206178758790)) (node (lf 855780697969049742) (lf 123155772080156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698602707) (lf 1112497969544347668) (lf 14698602707) (lf 14698602707)) (node (lf 1085498367919587504) (lf 8560280120191559106574) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 32437673631771) (lf 702645109250031640) (lf 1062977063999078504) (lf 32437673631771)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 1112516664597741638) (lf 121510733455517) (lf 121510733455517)) (node (lf 1121531563521933496) (lf 8781695095570539806740) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793625) (lf 1035935127954047016) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557138589) (lf 9371909845535072895004) (lf 106115557138589) (lf 106115557138589)) (node (lf 64328745918533) (lf 891787497707880456) (lf 64328745918533) (lf 64328745918533)) (node (lf 14167680482238421270592) (lf 8117360113933724549152) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 12617121852) (lf 10000343173)) (node (lf 101716705222793) (lf 131955758227542) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436399685) (lf 9298276011418640646208) (lf 5436399685) (lf 5436399685)) (node (lf 1639370194860933164) (lf 6936696425724523053070) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 83418980840616371656237060) (lf 3391869) (lf 8781650087062056714310) (lf 83418980840616371656237060)) (node (lf 132503030849705) (lf 138549069316126) (lf 132503030849705) (lf 132503030849705)) (node (lf 990909030104334484) (lf 135804584968218) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023603) (lf 6936696429023057936404) (lf 2023603) (lf 2023603))) (node (node (lf 51129237069845) (lf 756690508633669660) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711688377) (lf 138555109113976) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 129754385449040) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 990888681219162138) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863938201) (lf 1116999921515298860) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592315) (lf 1080987066475216926) (lf 4362592315) (lf 4362592315)) (node (lf 16443580645) (lf 7231916385199915925512) (lf 16443580645) (lf 16443580645)) (node (lf 3211535) (lf 882793496485330976) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11208351879) (lf 3277149) (lf 8707755023276515573828) (lf 11208351879)) (node (lf 401453) (lf 1135032463510175844) (lf 401453) (lf 401453)) (node (lf 876635) (lf 1144052859924365436) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 7305757407988951777294) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957683957892) (lf 11275427880) (lf 120954869743696) (lf 7822230220957683957892)) (node (lf 1532083) (lf 125355869110316) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 98418102501424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852564565) (lf 8117414150532183326740) (lf 7852564565) (lf 7852564565))) (node (node (lf 121508719763613) (lf 1116999920441557020) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 6420241642551826022428) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621479638) (lf 2023552) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 139104664527069) (lf 1071964470836232218) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12148121763) (lf 837768496066019380) (lf 12148121763) (lf 12148121763)) (node (lf 17114325151) (lf 7084360466799689891884) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777063) (lf 8191237149027105013768) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440927) (lf 990879887542419488) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 8117459201921619902512) (lf 548871)) (node (lf 6912548903) (lf 1116999922454822970) (lf 6912548903) (lf 6912548903)) (node (lf 869299194305118368) (lf 9298276000423524368428) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789404901) (lf 130851011411976) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 17985536028) (lf 3195245) (lf 990899678751719492) (lf 17985536028)) (node (lf 61027123601455) (lf 94568200896536) (lf 61027123601455) (lf 61027123601455)) (node (lf 6375989319) (lf 98415820800014) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 990869989521752078) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84122774184073) (lf 15033983072) (lf 130857722298476) (lf 84122774184073)) (node (lf 1515671) (lf 16107651130) (lf 1515671) (lf 1515671)) (node (lf 68725987057749) (lf 1062957276212330564) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 81372451045396) (lf 2023655) (lf 2023655))) (node (node (lf 122606218043535) (lf 878296496611885096) (lf 122606218043535) (lf 122606218043535)) (node (lf 95509714816837451367415836) (lf 8412553052910864777244) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709958095008) (lf 5903624711100845686792) (lf 123709958095008) (lf 123709958095008)) (node (lf 1148553160883421374) (lf 1044956066809085978) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597579) (lf 3408193) (lf 8560280138883256778800) (lf 1597579)) (node (lf 11879653543) (lf 1144019867797536832) (lf 11879653543) (lf 11879653543)) (node (lf 1026937276964839618) (lf 1080969476167958586) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 893035) (lf 81373390077966) (lf 893035) (lf 893035))) (node (node (lf 10134659219) (lf 3506547) (lf 108860241739846) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 138548935098396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 9933086740) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 8781650056275731136526) (lf 1007733) (lf 1007733))) (node (node (lf 50029859659795) (lf 878300893584719896) (lf 50029859659795) (lf 50029859659795)) (node (lf 4362543145) (lf 16107962464) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 1112519963132674118) (lf 123709890928797) (lf 123709890928797)) (node (lf 8389615707) (lf 891800691847462938) (lf 8389615707) (lf 8389615707))) (node (node (lf 53330676293657) (lf 1144021519011135528) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472861) (lf 9298167905236374257692) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604255219359170628) (lf 1044909887320178696) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3318163) (lf 103364830920736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 129754989428796) (lf 13221666949)) (node (lf 8560118009301034123400) (lf 1035951072684589152) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436399625) (lf 1117024664016584800) (lf 5436399625) (lf 5436399625)) (node (lf 132507057873125) (lf 8191075022739054264334) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 117108525670547) (lf 3383707) (lf 8781713137456840015942) (lf 117108525670547)) (node (lf 132504104607917) (lf 102265856147496) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653250196) (lf 1112485875721568288) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1859795) (lf 87970862596116) (lf 1859795) (lf 1859795))) (node (node (lf 2214830101) (lf 878300893853155356) (lf 2214830101) (lf 2214830101)) (node (lf 9150449853405299277976) (lf 8264843990133075312664) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 12013535312) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70926889492573) (lf 12616957978) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1008894837821505688) (lf 1144021519279570988) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228341791) (lf 1080987067146305576) (lf 4228341791) (lf 4228341791)) (node (lf 15906676933) (lf 8191147077034557440008) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 990879885126402080) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 990899676335702084) (lf 7305658333200028598407)) (node (lf 892973) (lf 1135033563021803622) (lf 892973) (lf 892973)) (node (lf 1925325) (lf 806241099449761800) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 882783597659455502) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5838675991) (lf 13087637548) (lf 1062977062656868432) (lf 5838675991)) (node (lf 11363716799950966136882) (lf 139649520484396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6376104027) (lf 1044933531652653104) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 7305793440084505690132) (lf 16712114405) (lf 16712114405))) (node (node (lf 120958896832669) (lf 783713205909569566) (lf 120958896832669) (lf 120958896832669)) (node (lf 33539064504349) (lf 7822194192156302082076) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144036915530088606) (lf 120958292590684) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1139548161054703836) (lf 1044943972181000218) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 11611218053) (lf 1008905281906409524) (lf 11611218053) (lf 11611218053)) (node (lf 70922862567473) (lf 9297996777246626889772) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076870068535266394310) (lf 891787498379329544) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277089) (lf 1044923083070963744) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 990888681219424304) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 954870336271843392) (lf 11745419427) (lf 11745419427)) (node (lf 565315) (lf 1117024660661141550) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 8560289124092278980616) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43433863536647) (lf 3342701) (lf 8707908145663846449220) (lf 43433863536647)) (node (lf 7449468943) (lf 86871887822876) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 9530433550) (lf 6375989263) (lf 6375989263)) (node (lf 1144046262788341934) (lf 78073916162062) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 101715094446217) (lf 1966219) (lf 8781650099156684619868) (lf 101715094446217)) (node (lf 1466519) (lf 123158187999296) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441861204) (lf 108863664291910) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 113643749955258445950943288) (lf 129752305074196) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999903581619609750) (lf 878304193193394216) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 106115557187741) (lf 8265006121918684200988) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 666607517010395144) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841345) (lf 1071978764487606298) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 107764756545596) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 1026937276360065108) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 1080987068756918336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 720654007852548110) (lf 16846266603) (lf 16846266603))) (node (node (lf 1220629) (lf 3408249) (lf 129755660517446) (lf 1220629)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785989) (lf 135802839924762) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 846758097832853524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404369013426366930962) (lf 1008889888743620632) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120639529) (lf 16107995236) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344076) (lf 974928) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 999887084514967578) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516209176) (lf 864785695783780396) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905906333) (lf 9150611967044938924060) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241507) (lf 6936696422425988169736) (lf 15638241507) (lf 15638241507)) (node (lf 3227913) (lf 8707709967489032486944) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1543626759) (lf 3342673) (lf 8707854098070271393852) (lf 1543626759)) (node (lf 3959808035) (lf 1117015865977405536) (lf 3959808035) (lf 3959808035)) (node (lf 7046995977) (lf 9372063005305799114848) (lf 7046995977) (lf 7046995977)) (node (lf 139104127639725) (lf 7231916388498450808846) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 99516071190661) (lf 1138755) (lf 15570108496) (lf 99516071190661)) (node (lf 1080961229026328744) (lf 138549740404776) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12618104422856248672278) (lf 135800424103968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 7231916391796985692180) (lf 2007157) (lf 2007157))) (node (node (lf 51131384602653) (lf 954870333855924252) (lf 51131384602653) (lf 51131384602653)) (node (lf 138001528627387) (lf 7895918118056491204636) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025195679) (lf 15570722920) (lf 123710025195679) (lf 123710025195679)) (node (lf 68726792364093) (lf 1071960072789655578) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1335331) (lf 954870335063883822) (lf 1335331) (lf 1335331)) (node (lf 12953575599) (lf 9150611973642008690728) (lf 12953575599) (lf 12953575599)) (node (lf 61029942616135) (lf 103363220307976) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490073) (lf 122056528871456) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001325703) (lf 3440993) (lf 1071964470836330564) (lf 92919001325703)) (node (lf 7315365933) (lf 138554572365948) (lf 7315365933) (lf 7315365933)) (node (lf 1925339) (lf 891787500996575240) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 8560172033800502018062) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 12080734260) (lf 122060555403356) (lf 10268893319)) (node (lf 103916265447573) (lf 16107552814) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 16577429564) (lf 6376087579) (lf 6376087579)) (node (lf 16980549845) (lf 8191237155624174780436) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 878307491057238046) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 9297933718055750565916) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690051105) (lf 127555362357352) (lf 53332690051105) (lf 53332690051105)) (node (lf 9335178535360133824700) (lf 122052099571738) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12148121733) (lf 131954483036212) (lf 12148121733) (lf 12148121733)) (node (lf 96718788228421268288241712) (lf 9371810775139363586092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870067985174806694) (lf 8707754990291166740488) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424553) (lf 8191201142220318539824) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1071953475720052784) (lf 1335429)) (node (lf 15503515783) (lf 1026927930309902400) (lf 15503515783) (lf 15503515783)) (node (lf 1614019) (lf 1080966177230372916) (lf 1614019) (lf 1614019)) (node (lf 136905372803241) (lf 8781695088973470040072) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1216014783430770703) (lf 3285391) (lf 1062957272789778500) (lf 1216014783430770703)) (node (lf 131404458762415) (lf 98966515908636) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1071955127135223822) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074417) (lf 129751902421006) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 828750302635278484) (lf 16912572540) (lf 8781713149551467921500) (lf 828750302635278484)) (node (lf 1368215) (lf 139650862661696) (lf 1368215) (lf 1368215)) (node (lf 12839492374438441811996) (lf 13288529990) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 136905641238713) (lf 8707854076080038838292) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18144022470681) (lf 963877533915988008) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021045) (lf 8412670146501176623132) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 8781316786604770230280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590881) (lf 1071986461069115418) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8781532987974186729532) (lf 4630585349)) (node (lf 15637815465) (lf 1135023667417153620) (lf 15637815465) (lf 15637815465)) (node (lf 126458200121538) (lf 9150611986836148224064) (lf 126458200121538) (lf 126458200121538)) (node (lf 1941613) (lf 9529671694) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3506553) (lf 8560280150977884684358) (lf 46732801187861)) (node (lf 1369129474381430828) (lf 123155906297886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 121510330671253) (lf 417818) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007251) (lf 9932324884) (lf 2007251) (lf 2007251))) (node (node (lf 2214830107) (lf 1116999920173121560) (lf 2214830107) (lf 2214830107)) (node (lf 12416622745) (lf 16108011622) (lf 12416622745) (lf 12416622745)) (node (lf 9298154428528259072156) (lf 122057803939920) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816731) (lf 882802288551657498) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910169) (lf 131952939196460) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401632412) (lf 1144046257217454108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081112293) (lf 8191075019440519381000) (lf 134706081112293) (lf 134706081112293)) (node (lf 3260685) (lf 8191237162221244547104) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 108864805060676) (lf 10134560903)) (node (lf 1342130966965354530) (lf 1144037463741677664) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 745551) (lf 1117024664285020260) (lf 745551) (lf 745551)) (node (lf 139104396091597) (lf 8117360104038119899150) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 6641530511650192507012) (lf 10470121500) (lf 999920069864292432) (lf 6641530511650192507012)) (node (lf 434227) (lf 102266124582956) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 1112492473865175088) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131061) (lf 8117360107336654782484) (lf 8121131061) (lf 8121131061))) (node (node (lf 6241624093) (lf 1026927927893983260) (lf 6241624093) (lf 6241624093)) (node (lf 137451571470514) (lf 9371657643955939688476) (lf 137451571470514) (lf 137451571470514)) (node (lf 140202699612375) (lf 15973376110) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852675792886373586534460) (lf 990899676335603738) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1859747) (lf 1116999921649516590) (lf 1859747) (lf 1859747)) (node (lf 12819325087) (lf 9298275998224501112872) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118569510) (lf 7305793433487435923464) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293467) (lf 8191345248612301635616) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92368171745412) (lf 3424613) (lf 127556503011396) (lf 92368171745412)) (node (lf 15906349229) (lf 139654084452478) (lf 15906349229) (lf 15906349229)) (node (lf 14832738501) (lf 1112511162878771208) (lf 14832738501) (lf 14832738501)) (node (lf 13503516619794991923246) (lf 891790796914212878) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 12886040640) (lf 14764998748) (lf 10671546503)) (node (lf 16443220149) (lf 105565196386356) (lf 16443220149) (lf 16443220149)) (node (lf 14832853203) (lf 107764152664132) (lf 14832853203) (lf 14832853203)) (node (lf 16443416757) (lf 882786899415564308) (lf 16443416757) (lf 16443416757))) (node (node (lf 52228882915343) (lf 1026927928028200990) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 9297942725255005323292) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 5903597689503081414664) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747966) (lf 8590589978) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1026919682631073954) (lf 864793392365174842) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 106115691421857) (lf 1080981569856520236) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273498665) (lf 999873890375827464) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195179) (lf 107763951239216) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 8781532981377116962864) (lf 548869)) (node (lf 1368103) (lf 1026927929907249210) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 1117024660526923820) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500738601) (lf 122054918258696) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3020136453) (lf 3457383) (lf 8560280149878373056580) (lf 3020136453)) (node (lf 7449485359) (lf 1144052853146370172) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 806241099852414990) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 8781541969884674048014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619751945) (lf 14362894422) (lf 129757942218856) (lf 18143619751945)) (node (lf 1515699) (lf 116560715481146) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 1112511166905303108) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 990873288056635412) (lf 974935) (lf 974935))) (node (node (lf 105014166282383) (lf 1144001176099864606) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 7084387479601361141788) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450695200) (lf 8559928836122088685576) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1148555360443678942) (lf 15972810778) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597575) (lf 3309885) (lf 130853695766576) (lf 1597575)) (node (lf 10920940896786848227366) (lf 1116999922857476160) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 6778691653) (lf 9298167918430513791028) (lf 6778691653) (lf 6778691653)) (node (lf 1117024664621449384) (lf 7231790287708884205582) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1204243) (lf 3391859) (lf 1044943972181082182) (lf 1204243)) (node (lf 1071961176731410598) (lf 125354795368476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430134419) (lf 98416223453204) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990128) (lf 8707854072781503954958) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 50029859676187) (lf 878287699444989976) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362543157) (lf 136353804124246) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766813) (lf 1062958375723958342) (lf 139103053766813) (lf 139103053766813)) (node (lf 136905708339384) (lf 1044916486001197076) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 53330676293663) (lf 131954482937896) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472885) (lf 8412724189696705167388) (lf 139101174472885) (lf 139101174472885)) (node (lf 107598678076773038304280644) (lf 9127018504) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14167680482238152835136) (lf 8560081971703559094304) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1122437) (lf 3260747) (lf 120958896275516) (lf 1122437)) (node (lf 128105521225897) (lf 1117010368419266646) (lf 128105521225897) (lf 128105521225897)) (node (lf 7047012421) (lf 9372062987713613070400) (lf 7047012421) (lf 7047012421)) (node (lf 1639378441399517228) (lf 7231844330904412749838) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516071190675) (lf 3416479) (lf 8707908146763358076998) (lf 99516071190675)) (node (lf 132504104607919) (lf 139648580960286) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364884) (lf 135805256138778) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056419) (lf 7231844334202947633172) (lf 2056419) (lf 2056419))) (node (node (lf 4093878299) (lf 774704907143184412) (lf 4093878299) (lf 4093878299)) (node (lf 12416524441) (lf 139654620758136) (lf 12416524441) (lf 12416524441)) (node (lf 53332690001951) (lf 135805524607056) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 999895880608120858) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454621) (lf 1135001673426501676) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362592303) (lf 8265006128515753967656) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 792708306576998408) (lf 15638241477) (lf 15638241477)) (node (lf 3260687) (lf 891800692518862880) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355835527) (lf 3293533) (lf 8781541999571487998020) (lf 13355835527)) (node (lf 7315267629) (lf 1144039662764933220) (lf 7315267629) (lf 7315267629)) (node (lf 1486246157188972610) (lf 806222407751811080) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127393965) (lf 103363622961166) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230220957885309060) (lf 13087604776) (lf 1044957166320730192) (lf 7822230220957885309060)) (node (lf 1466531) (lf 16107536428) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 135801497845808) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564533) (lf 8560136008302017871892) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730837) (lf 1134992877333479452) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 6641602571436743295004) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008928926708973726) (lf 1044956071842349148) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139104664527037) (lf 107760730013722) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15369347235) (lf 878304193998700596) (lf 15369347235) (lf 15369347235)) (node (lf 1581121) (lf 1080962878158569516) (lf 1581121) (lf 1581121)) (node (lf 128108608413863) (lf 8707745983091911983112) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490079) (lf 8707863089876363362336) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 8191246178216592326704) (lf 286739)) (node (lf 6912598055) (lf 1135009370007896122) (lf 6912598055) (lf 6912598055)) (node (lf 869299194305052832) (lf 9372062976718496792620) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136904835916005) (lf 9127854088) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 147337511141380) (lf 3244397) (lf 8560289157077627813956) (lf 147337511141380)) (node (lf 61026184060943) (lf 95667712540696) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 135799216144398) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788374758) (lf 999877188910710798) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 88520954929289) (lf 15301959780) (lf 15838740588) (lf 88520954929289)) (node (lf 2023609) (lf 136351925076026) (lf 2023609) (lf 2023609)) (node (lf 53332555767837) (lf 1071964475467087940) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023639) (lf 120956211920916) (lf 2023639) (lf 2023639))) (node (node (lf 122608365592719) (lf 783718703467708456) (lf 122608365592719) (lf 122608365592719)) (node (lf 95509714830349899516968988) (lf 9150422815860589019164) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709958095008) (lf 6493920521460625080328) (lf 123709958095008) (lf 123709958095008)) (node (lf 9408965512754617893054) (lf 1062970465587003418) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335443) (lf 3440961) (lf 8560289146082511536176) (lf 1335443)) (node (lf 11342766217) (lf 1144021520621748288) (lf 11342766217) (lf 11342766217)) (node (lf 954875284410613892) (lf 9298023806540972556346) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 909419) (lf 8117234003248553295886) (lf 909419) (lf 909419))) (node (node (lf 14161191059) (lf 3539315) (lf 120959567364166) (lf 14161191059)) (node (lf 1071961176664227982) (lf 139648446742556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 1112518860265586708) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 1044913187466313742) (lf 958563) (lf 958563))) (node (node (lf 10404224882845128286226) (lf 864774700667502616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 136354475212896) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218701) (lf 108863664685126) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615675) (lf 87966299193370) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625612834976808796184) (lf 783720902490964012) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103915996946589) (lf 9371954881531346681884) (lf 103915996946589) (lf 103915996946589)) (node (lf 13134604257418583777348) (lf 1062924286098096136) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3514795) (lf 8117414157129253093408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 3211601) (lf 130854501072956) (lf 1613957)) (node (lf 3959808045) (lf 131956428857440) (lf 3959808045) (lf 3959808045)) (node (lf 7047012361) (lf 1135039062526099552) (lf 7047012361) (lf 7047012361)) (node (lf 139104396091627) (lf 8560009904213916385294) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136283283) (lf 3408255) (lf 1071965571556163654) (lf 117110136283283)) (node (lf 132504104607913) (lf 126455112319016) (lf 132504104607913) (lf 132504104607913)) (node (lf 1761367) (lf 882803943993278496) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 8117288049742616723476) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521685) (lf 837755301926486044) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 1080958478769815576) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 16576938064) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889492541) (lf 990895278289027098) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1008911880453079196) (lf 837765197531136046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341883) (lf 9298167911833444024360) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 8560081958509419560968) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 999887084515360800) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3277151) (lf 999906875724660804) (lf 1122313)) (node (lf 4094042157) (lf 1144040762276560998) (lf 4094042157) (lf 4094042157)) (node (lf 1679499) (lf 882803942382665736) (lf 1679499) (lf 1679499)) (node (lf 9298240007368015970476) (lf 107761669537806) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5838725143) (lf 11678081070) (lf 1071984262045827152) (lf 5838725143)) (node (lf 93091568025198314593337364) (lf 102266258800686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241869851) (lf 12616958003) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 882786896194338836) (lf 16712114389) (lf 16712114389))) (node (node (lf 120958896808084) (lf 878300893987373086) (lf 120958896808084) (lf 120958896808084)) (node (lf 68723570860085) (lf 8264916049926136627228) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 122057804218462) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703804) (lf 1062958370958917658) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15369347241) (lf 1008913530995081268) (lf 15369347241) (lf 15369347241)) (node (lf 70922862567457) (lf 1080969475228434476) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076870068535266394278) (lf 108860778528776) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326241) (lf 8781713116566119088160) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 999895880608383024) (lf 1106053)) (node (lf 15503515811) (lf 963877535526600768) (lf 15503515811) (lf 15503515811)) (node (lf 581699) (lf 1144046258425413678) (lf 581699) (lf 581699)) (node (lf 136905372803301) (lf 8707863076682223829000) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1215997190170861574) (lf 3162479) (lf 8781695121958818873412) (lf 1215997190170861574)) (node (lf 97318524477583) (lf 92369446043676) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449731087) (lf 16577052686) (lf 7449731087) (lf 7449731087)) (node (lf 1144045712696983726) (lf 120955809267726) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 101715631349897) (lf 1966275) (lf 999920072146010204) (lf 101715631349897)) (node (lf 1564839) (lf 16107700288) (lf 1564839) (lf 1564839)) (node (lf 12839366271999406669852) (lf 135802974240838) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 13872528070710259515448) (lf 130851816718356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 999903581619609742) (lf 864783496760524840) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 139101174472891) (lf 1080969474154692636) (lf 139101174472891) (lf 139101174472891)) (node (lf 15504023779) (lf 81372987424776) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808609) (lf 1062977062656868378) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8117450201319434911804) (lf 1089541)) (node (lf 128104447402121) (lf 1035944475614822484) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 9150593972437638709312) (lf 1630279) (lf 1630279)) (node (lf 16040943843) (lf 792711602964217870) (lf 16040943843) (lf 16040943843))) (node (node (lf 29139004497941) (lf 3424633) (lf 130855172161606) (lf 29139004497941)) (node (lf 35737416622121) (lf 102265185058846) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510330785941) (lf 108863664209946) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 882786895388688404) (lf 2023669) (lf 2023669))) (node (node (lf 10404369013426501148690) (lf 1008913529116033048) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120639513) (lf 136354743648356) (lf 8120639513) (lf 8120639513)) (node (lf 8265136760400524181660) (lf 2023504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599003) (lf 1044923081459761178) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 878307491996762156) (lf 88521357631641) (lf 88521357631641)) (node (lf 7084401006900703232156) (lf 9371972895929856196636) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681093) (lf 7231844327605877866504) (lf 130307497681093) (lf 130307497681093)) (node (lf 3178765) (lf 882793493264105504) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8781641074365243818044) (lf 2617368583)) (node (lf 1342104577880981538) (lf 1135030260728823904) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7047094281) (lf 9372081019704308629600) (lf 7047094281) (lf 7047094281)) (node (lf 139104396091621) (lf 7305703364793423233038) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117108257235077) (lf 85771235647516) (lf 15838576720) (lf 117108257235077)) (node (lf 1080969475564880044) (lf 139649252048936) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104419007622332438) (lf 12013797408) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389599349) (lf 7305703368091958116372) (lf 8389599349) (lf 8389599349))) (node (node (lf 4093878293) (lf 963877533110681628) (lf 4093878293) (lf 4093878293)) (node (lf 104466222637234) (lf 8264852999531353325596) (lf 104466222637234) (lf 104466222637234)) (node (lf 140202833862871) (lf 15570231400) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 891820483057057818) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 319523) (lf 1008913530592428078) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 1080990365681238056) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 8117414143935113560072) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162395) (lf 127554087092256) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92919001325701) (lf 3514795) (lf 107760730112068) (lf 92919001325701)) (node (lf 12685025453) (lf 138554572824700) (lf 12685025453) (lf 12685025453)) (node (lf 1794187) (lf 98415418146824) (lf 1794187) (lf 1794187)) (node (lf 69826438291503) (lf 8707745986390446866446) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429659287) (lf 13087703092) (lf 127558113624156) (lf 14429659287)) (node (lf 12416622741) (lf 136351119769646) (lf 12416622741) (lf 12416622741)) (node (lf 6107586587) (lf 1112516663926652988) (lf 6107586587) (lf 6107586587)) (node (lf 16980549813) (lf 8560172037099036901396) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 954870333990141982) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 9371720694350722990108) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329681) (lf 135805256335464) (lf 70925010329681) (lf 70925010329681)) (node (lf 1139544861982818492) (lf 127550328799258) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15369412781) (lf 1116999922052169780) (lf 15369412781) (lf 15369412781)) (node (lf 96718788228421268288241696) (lf 8265096202707324796972) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 8781541966586139164680) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 8707709976285125509168) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 120958090969136) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1035935129564659776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 9297996781644673400884) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063144) (lf 1044909888931430408) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 86871016292486) (lf 3309935) (lf 1071964472044535876) (lf 86871016292486)) (node (lf 131403519221903) (lf 102265050841116) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 98415821193230) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 130851414065166) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828746454143238280) (lf 16913031292) (lf 1044957167931424862) (lf 828746454143238280)) (node (lf 2023591) (lf 123159530176596) (lf 2023591) (lf 2023591)) (node (lf 123709890978005) (lf 16577511494) (lf 123709890978005) (lf 123709890978005)) (node (lf 136905708437736) (lf 990873290472652820) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 35736342749213) (lf 1008898684836642856) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100906021037) (lf 9150539909450900865052) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 720650709317664776) (lf 1876069) (lf 1876069)) (node (lf 70926889590849) (lf 6936768493214165762080) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 172037) (lf 3424585) (lf 882808889648119868) (lf 172037)) (node (lf 12416524425) (lf 1144030866671910996) (lf 12416524425) (lf 12416524425)) (node (lf 117661100425350) (lf 1117024661869101120) (lf 117661100425350) (lf 117661100425350)) (node (lf 68726792478765) (lf 999877188910268430) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 8707854103567829532742) (lf 83417800140907063963435012)) (node (lf 1369129474381414440) (lf 125354929586206) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134705007206549) (lf 1466394) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007219) (lf 990873288056193044) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 1135014318682636312) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 16644964472) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976408625308) (lf 135804584968272) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 891809487940616218) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954585) (lf 131952938606636) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298010295745849426076) (lf 9298275991627431346204) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132933) (lf 8560009900915381501960) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293453) (lf 8560172043696106668064) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 8117459212916736180292) (lf 11208302727)) (node (lf 1342130966965370914) (lf 1035953271707844708) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 876623) (lf 1117024664419237990) (lf 876623) (lf 876623)) (node (lf 139104396091565) (lf 8191147080333092323342) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822122132367603810436) (lf 13087506460) (lf 1044956066809086032) (lf 7822122132367603810436)) (node (lf 483379) (lf 105564659515436) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 882803945067020336) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 8707655917696434176020) (lf 8389566565) (lf 8389566565))) (node (node (lf 85837127663781805736280084) (lf 131951865454620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 137451705688242) (lf 8264898035527627112476) (lf 137451705688242) (lf 137451705688242)) (node (lf 122610245099679) (lf 16577839214) (lf 122610245099679) (lf 122610245099679)) (node (lf 139105067180253) (lf 999906875724562458) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 11611218083) (lf 1135014320159031342) (lf 11611218083) (lf 11611218083)) (node (lf 17114325179) (lf 9372080988917983051816) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777123) (lf 882780299124572168) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326235) (lf 8560280130087163756576) (lf 3326235) (lf 3326235)))) (node (node (node (lf 756688309476966532) (lf 3457381) (lf 129755526299716) (lf 756688309476966532)) (node (lf 129754989985965) (lf 1135043454868357240) (lf 129754989985965) (lf 129754989985965)) (node (lf 15906480325) (lf 1044933528968298504) (lf 15906480325) (lf 15906480325)) (node (lf 13503584176538449985582) (lf 108861181181966) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429708439) (lf 13087801408) (lf 127558247841886) (lf 14429708439)) (node (lf 134702859460757) (lf 123157382692916) (lf 134702859460757) (lf 134702859460757)) (node (lf 16846135515) (lf 135802840023108) (lf 16846135515) (lf 16846135515)) (node (lf 9298276040562678857908) (lf 108861583835156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664369572614550798358) (lf 131954482855966) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 6862999529118679597084) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332555735073) (lf 6936615357632695353352) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138711704186634616894) (lf 14764703770) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1026915284316078212) (lf 878307492936286266) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115691323553) (lf 1080987067414741036) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121032807) (lf 1044909887320621064) (lf 8121032807) (lf 8121032807)) (node (lf 3309867) (lf 8117450194722365145136) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p37686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242447e87a1247248dc0d681ab248a236446e80f307860472928d25124bb021472d81751e8529e63c88a78a4b717343385251a4a2238292cc13d02a63d121a9c2df024a0d4a92bc2df06a549460cd925112e223f2922c085224f0c34184819092e30214922482b878a0f2c4b8913b130d0f0e04280f303220f0c0c985411242449c381872b0efe20ac92ac8cd1195494e463882ca4a300ac00c9251205248d43ca879f122a248448c870b0696465c391861d0c2e1bc41004e5f91c238de0428e371e8e05d472f4e37810a05dc0bc8e36a4a3066c90190290f2a2482512d1e514494676384919ca49f13d40be8130a49b0c64208524b838e103a924c0a90261449e04280f301a2064447a83dd07ae23e489388fc906f230441b52478ed614ea922c3d708220c340c85243826249068a487b6a47f127c272523d8f8220a441e523b803200a40e983a701b947d604291f4906320c441988c8a473066c016802b0032008404292370326158c1f28191233624240d688d8a46f23840d38908a46b23840d188d89037233440d4929834e24a24bcc1a3035a25e2919c3e10549484629888dd24222382918c1491d6d48be30a9226a45b0e748da4d9f8292367a915c2b511dd48a647e89190f322482913c2130be1489641683f2a43f0f5490f52238b621b4a910c0bb1ded284638483491421229645282eea43f084416182a4a43b1c24508521b8de6195c3b651e78e020cac8f352198e120d24375861d0e41485e30e91d4a42b0f8c34851fb949e29c43d18a20a3d71bcc8f551a386820f64167840a9dcf3b9c8d151f7949e1e5c53c51418e021b6c8a0871910b7481c42d4ee7a3ee47ea409c15d1dcd1ec63d8881285df0b7417752138e161ccc3c35211833e23f2907c8c710ad48360e383a502d1482e17183a706721bdc18152098e1a18348b15207919a22ca53aca750f3e2882902c91d0f3e23f23fbc8a30fed480e042855b03254806172873f06bd47fe166827f005600648f751fd817a143c0928ebea3f728b43d18a5a905f20bc45bc8b9116d47e63798770917b06944b947af8f5e22f28fbc7970f3228628fac6870551476617291d8a3e71ccc3b751f18fee228c45d51ed85c60ce41814197a3da065a8f7c65b04013ad609e8eb4a3db1e5c3d18a2d136a2884399865f0edd47ae32b876ea3d30e9c1d889b50f4626e28f3c71905da203445a51e5832e295c3cf8a18832f1e743d18a288327064c18c81968fd706c43dc88c10fd5478e75a81491dc93cd61a88f34a3c31bdc3b851df8dee47763998770a3b71ec441851d987a60d5a443c8a3110d475e38486ed22c60c2c39051d58e121bc419f8720914b474c08447d3918e1f4a3d9c7b3114a1ad28e9c80d0fa5458e2cb85f0901b231c4064eb38e7e1e2a40ac7b3102a0c123fac82f11721fd2441c8cd11051f46084830522c61f42508c6eb0e4127860a98eb2939727844e5824f142147463658322a39f1ccc36951cd90560fca8e5c70b07c61e2c3c686cb23930a6419151c782060c8a3eac149027a3b3a3d7c7af0fa944ee172913aa38b0b94385873f0da52a0e802874d1ffd29fe53f8a830f2a289289dc73f2275470e3d08a7ea3830e8c10051bf910623343f851bd84da18b432351bb919a216a155c7330f110aa61548317055546e60b181d2a36f076c10f47cf913a1f3a3bbc49f09911dce3bb86b90ee546d6172873906b946ce38780f7093e138a8cac7090dda46725e5c2e506ad1c96384872487f30f1c1fc830522c620aa5e4c7092329104e38682170b3617ba091c6b90d92131a08dc123061a046a207c4130612103a5e3cbcb178e1e5c5e4472586921bbc3924c61987e31843ca8c62a3630f643c551af868e09328d6c12103160c8a41cc8b1107146ae1a0824d23530c5c20544d98e0e13628d3c3450e4d110620f8440a34b1c241a48726a3472a0c529879b14491a061a0834703a11336387868108f612942ae873d09c60c643c544c5898a1af426651a18d721b24261519f81ee04822f9c2130be546761a48724a33703cc078856708ee00d28ccc0d90991465e1a58726a32b0d2c3925193810a02828c8c21b0b2e17ba8c7c6ed0e3d463607f856307ca138c364878aa317022c8c4c2bb230f1ee44608804a30b021404f80a100fa01ec07f83e1068e44f23fdc8bf0ff5460e2d18644a3030ce4206517f82ba1d54046917d8a3245ee3de8865913a21928bcc17500b2124404c47ff89421b4a3d6c7ad0ffd45de318847aa2eb140436947fd91821ff28b9c28f013545168a287fca2e318bc1438258a2df1bac391516d804a00748b5c24900f945a6012801d00f9459e3168644a2cb0c144059163919a20528b0c3d5055d457e11d807ca2bb00cc01285e30881456e08381b0a2b31fec45f87b6a2af016404d5155848601f28a9c041011545461f28733227d453e22f8258a29b1edc3e1c8bf0f85452e0878322a29322fc3eb51478fb2451646087c4a287224c43887bea283127426a513f8e16156c3c5513d8e1a084c191513b87be0d7a89cc3df0e7e0d6a89bc1e303e600d289ac34303860472899c70b0d1a44c610d85f4a25f317c2fe8bdaa25b084c2f7512b864e0b741bb82eca25303dc2714235848e08d41915127864e0d8c1fa45d98b2a17620f6c1df03da00d2389c7010e252d46193832f16a1) (ReplayFast.packedGroup 6 0xffc14e82d8a617017c1915305a60a037a984c62b0cfd4c1e27d85890acd4c160118078a607213c3dc808881070924040c081002e020a980c7550a310816120832283fb081400e81fc8143021403282a101414bfe27e86d2a5674acc246848f21d14bf60b68a98a5f7092c1914f2f82a23cba97cc7ad0fb91f6646087d8a5ef00bc07152f5808e090c10252f3a5e604f40a98f4ea5e73ebc0a48f288f7323043dc52f1884211ea977c41d009e10c281fc3f120a140de81b874d207d44e61729138a5db286c5178797144d3e2e0a3815d1f152f7e39e878a97bb1d543234bcf97ba2f3c3cb8bdea30f461c15e52eb80b64ba60228078a58b4b1408c435b85ca0f741ad52e782a205740a38f329123117c22e875511214b9658e8b150f2e2c62971c5810a314b860028258a5bf0c2c15352dd803600bc0ff52db828e05747b948099052202296cc1cf039a0d0c20552d7826a003c12e52d5889e43b2969c49f0da5479611f91e49123224432348a7914e1ad27bec3511ef94b4601281fea59f00940fd47e790ee1f9a966c17301453cbe0a38f2ea597167c32252c981e63e92963c51710c7218c427488d911a2304427487588fa21d2962c319081121d620e88750a694b0e25d84b525754b063de87ed036921d625d84b5257920fe43a88b9107d1f3645887cc916f02a409a4835916e21d23ebc7d7117e20d295fc211054d0d6617283588fd31f5c45f87e89fe713ec7f947ef90521fba95ed2bb08f548fe387923ea57718e431b86d28147021405152b987d606ca95bc017004a09fc0ff52b584020bdc19152b390ae42ac24990a490af122424390c48fa71f4c42b52b189f647cc2b452af82c614da956c7850ad14aae0238117047e020a954c73906b14a9e21186d2a54b15cc28c52a3822a0c8a950c45d24914a7e088807aa53b016c8c9529b895a038a412c89d10491f0641487c0a533044406f47ed913a1fb294bc8050579218e460886289cb1c3c27248919122219428c529589f615a2948c08525214a4e01c928ca523016c04f528f8072022a946c45f24ed4a2e387870b0ad94a2623592878e1e1c2c2b2528586261b3c2f752838cc219741e0471d8e3a1b4a940c13d1fea02a492147db913a1f6a93fc04900fd49f60308440a4f70a9434b5279808e01e293bd26b011549d613b82d0a4e71d5413a815d0c8e49c68a1808ca4df11a4237926d85d20b9c01a526ba286191a934d0f50afe3f52933c11700f5499624390b0a31700e4112918aa4c7178c22052538b5a0fdc929887a900f21c440352618312159a92ec4452171494689e8440a46f092c8f2c11500fd470e026847d097a10ba7fac03f029a02227d2c07d00f60d1c08e4f9f8306061c1914eb3841a176266ec03f011e2a1e8a18644912721c44494a7f809e10ca516c0fb09c5282e38583df1d651e2e385878a92e70d24126472385c6034419e830286af0b941ab43c392e20064014813919ba3fd41e182f50776037489d834b145240a21e1c3c31e8625c4814872312e60494514913b13fa283c3cf8a0a945329fc5438a290f2228b2391cff519ba04e400c80290e121c8c17f86ef01c92a1e3cc879f150d29d653a8a7085230a441fc43c39e860f0c0a4901e944b28948f291c314a533360a48fa487873fd409c8971078611dc237853b0a7a12fc91b85890ab633347cf9028a46f11bc23b81390a7a3fd425f8971010a40a491b819906360f947cf5237a05225c41908723130147d60428985861a0c240cc4981a40a24624b9c973130a1e7c4c04ff59e86050c76d4ff38b1214ea7cfc7232451212e42584669da70bec1dd4cdd99ba3d0a729c7c11052215266ec3c319ba051c7cf4cdd88de11dc09c8ff30a7a14ec0a18971003200a404285892052051c7298cdd1fea3b4c0be84bf240a238448c81bf0e460cfc06e435787ba0d5a7f9c149028e3fca8b7c3d908153cee384872292e325c4814891d22de071c0e08f3b11ba238420183fd23ea23e4172913b06be248436086b90f221c8c48c51f5824a3d0a8b7c91d205225c423b846f003200a448492110f260d14490891522760f648fa88f9081623bc91b853b11ba14447a28143049e45bc76e88e9037a0e8c06e52378752093c47447b591621ed2908c9190f3a2422393c7090e4d26ce4d9894f06e6251a4d9c375071226ca79dd1d911f2071c0e088dd11c20dd40928f3aa40f0a9410d868ea2df238447788f9024a093c46e83a911d125c67d183c3a4ba0f0c0cd897111c124a623b856912521592465d207119538de32389798f8a24d6460888c87870f0c48e89790336491449a90292452261e384916e92f324d447e9029078611dc4bc8e370ada24843cc870f246a2464497891c92f3261c4c2879913021c244979234926b0f0c0cd9237240624740cd92110b2524be1a5916e925302141eb80ff032122f645e8a1912f224d245ec8bd125224ba45ec1ad117948e630e919ca46f48e447e4e5f87b210421e1d25112120f0c9308e5f24ca236272fce5f24c20f0c928819b24c648da72fc19b010a064c72f5265810a066c0d288e1248a0f5c204819107520e5418e88e911f20a9412788eea4c70d0c92f80d302394986928874708ee11bc46e853b24b1497e016802b0032008407b919aa46f4944484874708ee11bc29a89010a1a407a1e1d2510336)) (q (ReplayFast.packedGroup 6 0x4c29fcc06300ca0c8a9ecc47f27b1212627b84f90966216442453f784f207f242ed3c108f5135624e84d50966483c42e47c789de05d43e38130a7eb009410053f3902a1fc411551598c5a09b412e915901194fc62c98566a7df107c8bb53ed808e01ea9f5c10d06454fa60358322a7c312549f053e782ea4f969508098a7c702a406053e182f202629efc059092205d409e93dd8132453404453db89021d9425f853ca7b317349c453d78b9a4cba9eac33d02414f4e91e9342a7a302249e7c7cf0f794ebe37893aea79b11fc2df922ea79712540be809ca793037437e80dea78f062494853c581424f0e7cf9290a78318d49dfc6330da5493e0548143249d4ef60fd81ff0b960c0a9ddc2650c5e4a3c3e0884aa773099494753b7a5fe1b4c31a847aa757021434c86310b824eaa9dac84310d94ece20e847f08f54c3e23f930ea76307742f0859ca75f0cfc79d530f8b9a4bba073d30f06050386073801b01c14eae2ef93aaa75b4aa414f80a1030e060c7cf8235080e0b629d5c4810cd24bc63b2875f25fe4bc436953a987b6215a924c14324914e26318827927114e9e3db87c327254d3e0b9934ea6e301249b853a5846601e2463c7bf0f6e1eb43e188c6a74711fc2e6922ea74345648b8532584f24c929cfd393273b1f143dc808ca7370cec37e8302a7331edc0475397809e173421a478f87be1cfc3c752238b7a488a9cac5970bdd4e4e1429156a723125c14a9242a71f3e7c04f80a300c60a6c191538d813e018c191538b893e138a9c4c69b0cd94d4e24b9352a70f18c434c866ca70b0d3434f918ea64b011c34d823b05aa4c3416d829922964c929c1c4ed0a2d452e08b914aa703137c081483d907a4dfe3e08088a6fb024c097537b8d3e4de62e0866ca6ef11fc2e486710dea10d29bac6f50ee14dce338853308694dc6030807aa6df02a40a2813086b71d0c1ad536d81f203f401a536b8f8602623e3c7db0f8e02629b4c7470c914d9e11082baa6cb1d3432553638bc610f29b0c06100694d7e3a68646a6bb46cc21f535b850a4d6c3e2809aa6b71ff431682851086004c12c5359a61601e29abc80110954d563bf884711a14d4e02991728bbf07742ef53518f6e02329a7c28101494d360ed8034a69713bc099534989721b4a9a3c159007e023a9a2c04d0869173e2dd85cf0da54d0e2578428a683043c119531f80964c7a99fc5c30cf94cf6024933b80c201f299bd14909de4cdc0985339a29213bc09a93378022205a45bc4ef116d4cce0239332a66b1de433c5333847601e2988c3ff26214cc601c8088a5d30444974532f88fa013425e8434a65b0a7c8c9532b8bc61a42994c4f5115d4c9e0298098a64b4c4403c532384e64a3a959c10b02260c8a2efc5b50bbe1672954c29f0145490e029809aa477019c052421f8bca087a91bc08b23cf000404d51ad8c5a0a1412d519b851e455a8ccc17d249e002404c5185805e0372759c62b051e19fa53cc5892529234e0339262846708cc1228322919b019c04f48c78136002c12c48c588fa48ba460c0f3235922fe02d9184917303d48cd48b182c248ea457c03f248522b636e91e69157011491b48a394f229c243ec7051d651f560a187d490ef1bf48cc45d98e0a17622edc7050bb5177638285dc8853105421444d58e0e135238bc7010e2d1c6e380871a8e2b1c0438a47198e021c6226bc70709ad1dfe381877e8efb1c0c3be42ed85ba0bb2178c2dd05e1215e17292a890674acc2428856904320cc41047f990661fe2423c8b9108d1eae45c87aa905322e443e4801905220023efc8290fbd1f2e41487ca90872304421485f90ee217a42cc87710b11f8643b87e090ff228c43f48a7918e229a454c8c7118921ee463887a8fc723343f1487190e2234a413c871104d00564588014902f22fc40b47a9917e1ea244bc8bf112d21ae45f886a8d6b22bc35a4849915a1ad2423c8a90d69211645586b488cf211c2334843908a119a40cc84908cd205e4218466860b206418247ab902e0c1200ac7ab00291ea63d48014a63b02140c951578922455a917c049086124be384892ea44f1c3491351d78e1a48ba516c4a714590aae38582aa94ff107453f460f8c1e475a8b1c70d22c546c638591b0a31b1c2c8c651978e12465a8c7c709231d469e38491a6a3231c348c845f38e1a17ca21ec41f0879029604280a48f0f1c2c3c34b5186622d421afc2e506bd0d76172835c8f1f1c2c3c747898e161e22255c42109551c8638487208e3f1c2438f442f883a10ba3c6c70b0f1902ce17480b286070b8c18145f18e1a17c2898c70d226117d638685f48bdb1c342f6512b8dce44aa896c70d225917be38685ee8887107c221443f883e10fa2cec4230b3910b620e842c886b107421a4433883a10ca04fc085013d44a6387912889c31c3c27044e98e1e13a2271c70f09c5139e38784e6a50b107498e46c58d8a4a128e1c41d238520ae1e4882aa32b186c8ca489d8cfe153c44d886f913a21ba921c1430152490c04753218bd6087a98fc32302260bdc06e531d809e11f425d85cf08694bfe27f92fea6370a5c8db489f852e0c8a2e1c871113d16ce2d985c30da54c6623e8431883a10c298bc62d04da337298ac77b0cfd498627d858924c14c4e11d82d0a60b04449825311880e4c2a987c04b03fd4c2e02e930aa61b) (q (ReplayFast.packedGroup 6 0xb6aac8c5cb0b721b4a44ec09f232605cc140889cab1f531ca5e558d83762332ac5c5712b13121c24d55878912121c848547988d651e2ac2c0490865560e3aa862b24d5560619e80d9023d55fe106957aaafb076c98f557b8b2a176aabcc489093555de132808a903307fc0fe81dd05fa1b4a233c62d04d60d4423388190fb61eb409a800f297d55d60a5862d06a24ce2ab9c1550aea4c062769300aae30544047556f84ce18b424d956d911a1912a1ac4ed10d61f0c2ba93e102f20144a1a556b84ca0a148c5556984e6022a946c2732519559e07f84e2aacb1704335556380f64dfe21f80f71f4921a628c937f10d1558637a84c6aabf0624466555d8802556e11c82daa9b7536c046548b8652522aaacc32b0e2d4fa603493e8aaaf46643db555581e6159aaa9c3511f095546017801d01c54bde02592f70405553e113954da3e21c62259c49d0965552e86b954320fd552620f847aaa8f04f4a5c554580ce10faaa1c4531c1555061a1840caa7f03dc272553d86320c24090553b8e3221ec45a53f5802e4fd2a9cc47d086954de02580e32a6b00bc1005533a7ea01e2a98c36515f94f0e35f86b7278554be0be9326aa5b2a8c2138aa6aa572c7c2138b2aaa531dac3b485d0aa4f059c07055258a561bd43b655238ab60f943c647ab8e020cdc07587aa81af035c0648034aa43173c216551f96022c5c1b18b0c97c70df41c1837118312dae5f18be516ce0d8c5b54be597c60d9c1b68be4aa3b09e4a44505984da09a482c4beb8bc61a44152806709c6110a5f1cb6917c60de45f5551ba16a41fc22290d697db05941de4be9aa362fcc5f4836317d9546ea8d8beb06de2f92a8dc36906f62f8aa8cd5172142114c82e5517889211348354d259a861114692551581ea03c401a551382c612f402680e4aa23122c04d5501aa02114422b8c6eaa0331fc2298d08a9ff53fca808ddeaa1f07ac37f5199a2921f0c24a9198aa1b03ec01a550b88ea5426386870b0d2d541e0298096aa0b1caca4d87591152233a1fcc2b704160fe2a81c48b0139540622a844f20b553fe228844b08ae3772464c7b11191230e40d88c2a9fb346c2258d32a9f71c34385868ea9f3112c223906aa9ef01a422054f580960372a79c44d1c1153c6a7894f3089e37eaa79d0a129e3112c22b8deea887012c07080df05c6510aa77c45108964172a76d4ed17b6182462e54ed8c1618145e954eb8c56122440b536b80a64dac3db54e98c8a539e2cf8432a9cb231c04654e384e6191aa70c1730acd537e0a484ef026153760ac94bd29b745ec28b484380c210fa29fc4ed090e210a29cc53908d614faa6cc3e1054d535e09e8273011953562b781b0a9831ee43e194c10111534e07e80f300f553460209470a99f18bc136867f011e1f04450526ba4d6023aa66c40505ad532e02488bea6df13bc9b754c98226101c0e954c79ca6126aa62c2f501b9530e3df87c9011653060008098a97f18b412e54bd807e056404454bb829252e60208088a96f1fdc42254b5841a17f411454b383f607fc30b91d4a9631e343c383090d723cea339c6d90e2519ae335846d0ce552be22284491bf552b6342877d843617ba10ac03524da085419147358e6a1cdc23d43d187a21df2a55c017004a080aa54c2a3030e028aa53c28704b552960309262a947107423e847a8e4b46543928432a9431b7438c549f833252760339192a9371cac3be54999f761d347e0549787c61a1c15547af8db604243d78716a92b0f2c1fb54938d721af42ab84e306321e2aa48c6830f19523e35b86c30991523637b8722a91702ec084482f8f3e0cc438b882f07ed5226318866ea90f1ccc3c55485802e1102952c4ed2549520e27d847aa8b7013ca2d548180020222a3fc69b0d2151f68a6942aa8f71fdc40747f3844e1fcc2d453ad8d3a4eb2a3cc4750cd951de14091568fe721ec3f9547588ea14da9a4c4c1269151ce01c947182a60222094c7fd0f7218b41368843011a022c094800504b9145623388650a2951be384861ea77f19cc3368735277d51b690581fca8d708f413c82daa70f16fc9c354698312027aa33c189039d5196366863aa8c718d431984bb28c312d4369545fa29a4e42a2ec7cb10a94fde2e693f6a8b7173498c54598c8a515e8a1808aa8ab13bc421545383124aa2a28c1890ad1513e954829f1f3e101c11c82d0a89b00fc045544b8f86200aa24c5970881511e0059432a88b18c43495443815a0c8a99fd33f1031510608280e2a87f46bc071543d806a032c101541784ce505a0c6c89f031a027aa1dc5030a0216daa1cc62d102d50de3168842a86b1534267843ea86718b41338258a8630a14a17c62d04b150b61218200917f018422088bf087d45ce24b9172a8570a548ab5429863a0a9aa13c53b0a6e1bd439a86d2a7f702a49fd54258e7e0f7c3c4542391521d5aa10c49f098d16de2db85c90da5507e4328466a7074e0c9f087cb10d14b26964807aa83b05d4993541b8b8e0802a0cc62b0c894bee11b92faa82f18b48c1541589ea504e2498816913f027c44f9192a8230cf4181540f85420a8c191540d896e4f02a05c18d2813063c191489f87c2227aa03c04700b6457aa02c4a709c94e0e2ba9382a8070a048c9540182e602929ffc0af27fb136c255482183d200d235ad25710421ad29fdc17709ea) (ReplayFast.packedGroup 6 0x23e489d835717960f6c490923511c223bc3ca80eb050a0a4226ac3c30732237447483af1e9a0bac1f38849120202343df87bd104e1fb426a838e90931bf406d91ec89ab1d1c19c83e70a0e23741d7801111b2021471e847708de12b437085350ade48340e380b51e6206cc07581791f021354482924b1f12155c16688a3105f1bc479d43c391d20e6446e83af02de036c008846f003200840f581f700f210d46d38f5b08a63dc21ccc011003200a409c83c3105e21247bf815902ba3af47a693c923d20bd447483b107463cec1cc4849878605245008147195920be09e81531efd0f0e1e1882f116226141d18849027a47a44744849905e212492383c2930b20bc42483c30022236447e81a9248d22c64248f4d027a3eb2424c14702a23cc2417c849078612f437e81390022021445881d3039614ac2c489c3130a3cec0a38f10873323f448e88e912321b5c1cc882f078a23e2788c98105f64142458c849078612dc09c801105c611e423b846f1e22497c29d88b12626098447c837119ea09b4132824f209a3fc4477875f2b220b1c336531380220ce423b846f0a7622c40e683d711d2102c1668914a4bf3c4442483c3097a070498989c29e230e448ec49c3802200640108f711eb6114c03d8da68787212437e80111d9a3c4490591ed074610144e183c29e233b3409c808503a6072c2958589130a3cec788814313023e22788c9811e31212609c801108ee11bc00c802901be14f437b920b10923b36788813d02863b32788cebd029a3cc2424c13908de11dc29e85370052006406f8085039616248a889851e7621240a192291f1121269148f1880230044068884924be2372424cf110022036423780191ee23cc40888da708a621228f4c26923d1497e0a481471e22004406880d908ee11bc92f85370a7a48b417d8fad037e4c4e47c812511c1497e8688fd302223814237801908a610bc83c4f1180223c4409e815123d1496e92a87f0a48f0bec7d651e985f63d32788c01101a22372656c2fb208d32ae1ed8bca9403050c0a48f0e9387099447448b98d921e22128c2511c9205dc74c425182fa05d47ea408782d20714a46816e80230bac08295e3067a004475e8f71007e122c04380890f6e1eec3dc87c30f9a213c05f80c50012094408e8f3127c23e0445c925e91af1dac3374251895a330c75e833d05c611dc237825106061af435c86f72a423d6c2578f7f0a7a071429a4251895a3af4237801904a23dfc2578849885e3d6a128c16511b9021e245803f067a04e40a6815902ae3cc47bf8f4d010e15bc0e482510dab531c04542519f1209b47c282fd0ed604b679d8980810f11dc237853b0dee1dac1d88f851f123cec13691e91385004617581052bc60cf423b846f27a23c142458011027204f40a381491d9a3b8c78780870f7e1edc3d687c3025a3b6c20282510132014c6cb88e1037e14ec04e83b105024c4a128c17302fa3c442c481ce825b09941429595013a002c0928256810f052478781471dc604f4766848b08f211bc0438edb04ca0a14abb9237000e01043e28ef102523c543b5827d24b5021e09c847908de1014043808b04c209b478a82fd26f61dac39083bd227628a478c4087810e09dc474401185d604149e8802b00320044a5c9331011a3bc46cb826104da099478a8edb047617340ff401185d60414af193d11e0a122c19e87b70f86212446b8edb0daa003c00480110132026c095812d22b2205c78a82512bcd235e17581052bc64f443db87b9109e1f0c3df87ad1e0a122c9c98265050a565477f88e92486002c6cb917104ae3c5c1a894a51dc63c648ea83a30762289445cc56f093521263db91991e221ef43f68105005a00ac00c811d1d9a03dc45c817529a91b5617581052bc64f443db91991e221f04782848b067a11bc9238f150c5a09b447486d507620ebc46b8ff3109613bc78746d5a29232b465583031dc61b5435c86fd06a255d41ae8a0122b204d40ec8848a48f0bac08295e327a23c1424592472bcf09e44745247a3323c448a487c304d23b8c9238f0f09de04d4129824f102e5796006809aa48f11dc237858902ca491aaf1c0851c5a38f49e8c03f0152050c9e880beabc309b4047539f84ca4e7aa46c0d108ee11bc19e81650606523437e8534abbf107c210953eabbb24344848034a2df0d148b752c58686070c96254d387c201ec03e94d3259204541088322abb701f4a6992faabb31bbc5e455a5ab4a1532aebc347064557561d4840eaba7054c04655d1808e0bcc11f81faab9f15bc2b455cd85760cb415e55cb84de057404655c98462179c8db55c78ed21b4aae2c57d2b1d570e2808564ab83019c01a55bf8bd60c8aa97c4952a5d512eaca944b057556f614282baab7715fc24d515b88e61a5a0a7c14f22b556e61f383c087170fb41c554a78c5e529a8f2c04723c956de1a8862f2671218e4318518ab6b11cc01a55b3a0ca426cad8c29f293940ee134903aab5f4f2426180deab5b05cc1f381b2a89f0284a2752d1802e4b42ad5c02508261102ad4c79b0cfd2b3e3058aceab4f165c2f655a590e61f2c04c55a3909e126a231d18901190e2e3a8838a88c3118400884632b3e0d443ee95a18f5a0972acfc351029604d2acec2fb03f5566e11781db03f55666056810d01c5565e0a48130ab2b0a1404d55938476)))) (q (q (ReplayFast.packedGroup 6 0x1a7ca35547f853e51fa9c0c06927014dee13c937aa35b099c8d6534380864d0a456c2dd115947de1eb91f6ab330114acc4cad865632b2abfc0472b350a461e5829091630f3c45854a18bfa55fa45bc32b294105160a288b690fb17f443e4849874a2122b02c0f7247d177e31b85de945b1c3c51642e185be0b84b01c62f04b958063bd8b1d968e2c743cf8b4891af120446b55ff880a0b6a8aac04722a9039e07381fcab431efc31795a0abfb092434f80470b8207fc33580252bf701fc4978626abf30fc415e55f787aa0ab2afac6bd1e7557ce12180808a9b13b42a655f180c24a7aaf7c7b92bdb213cadd5575809655d2ad7c0f709ba56baaf5d2b301b9485690a868e91ab011c46a55e9807e0222af3c5970c2244b2af1c4fb2b4b162429b559d809656729e9c04127a652f2acbc57d093555d617d8fb1256653d2aacc5c714fd554e08380bea68313fc2db4233846601ec9a0807c8467017c02e914b04660202a8ec4ed29b94a7e022929ea66704449995513808e457aa6ad29129b24a72a46c5c103fd511e1a58f3aa88356ec72995d2a2d701248b553fb808a4c12950c13b25414f8e42687c3109e1ff414294472b294f46249933ea753031c01a45218a4211ea9d2c0fb08854e5e2768518a6fb11ec953c421254d4dae0b9809ea6a304ec9fd534d82764f8a989c6ef0e3d4af620e84b50a3e4af2980c41709da123440b52c9809a10c292fc47f272d491e024842ea46b1ff4a19522d82f212542ba84ed2b49453e142914f2b29483624f84e0a40f13b4a09520380b64cb28fbc1bd2a810e7e1cf93a890b703b4aac885b09b147a62b894eb10c24c027d8c41f00d64d32794c0f702393c463c68a0b07b20ef2345c68b08f538d6794817d1f611d6639787589ac34b9c9794d5f8dfa0364a08408781a2021a679c37f0c821d5a494c477125206f42b447158db2181c19a871499df11e404292070551330607f8198845701c411548318dc60bba1fbc3310dae0da439783f710621d5a65ec61d234932b636e82ec992b0d144c34a7181a205a2500c0851c8a0d4471a49fd8dba556246ac23b03fd1ea639792568eff0f8c3c642918f2a1cac3bf412b87b60d7a04ac3db0d25024e0158019275e469410040099f0e002409e8fdb02863c5c01481390032004406e81111c1a052487d95132102114c86c40099f0e021474f8a0102560004004808f0f6e452404988e9192a09ec827835126fa096a049d10d1f0e28040958001011e1edc31680851d3e1efc3d6800b285e024c04a933721f60a445388e0d0032008446e88e102ca059c964412b94e23834500812b000a4d440428e9f002200ac00c87fb192a08ec0fd827704f20a42095ca711c1a28044fe856f1f0e357c0428e9f1aba023c3db87c32332440c64a8cbd02563f6c0ba8cad013104ae00c802111ba04ac47081b7030a062c9d2412b91aa11dc0b98569227623e409582550f5132f60428e9f013632b624590d8992b021474f902705520a144774a7188de006486c845308ae420488485c708612806008847908de00ac00c826104ca09b45389027221a3834101937b0b9a442422a908093fb3e1c0428e9f14023f6c0ba890911ba2384901892121b232447068a71011a27f43de90fb0fda14c40d9891d0f2a4442648c48b26d64cc24fecf8709de28047ed95d329b61ef425687ed13f929c6008802b003209841328a71204d2806500890911ba06ec4704a71847607ea500c02b0032008401495dd010a3a7c7c3817d2206004400c80290b1243ec27788f511ba071446c8a01095a02ec0718f169403536ca6e82691e2e058482749fd9f0e021474f8011003200a40ba92810362510478b49e593ca27f24b6c17d12d927964f2837b141d096e3fd914904b6095c232800f0269270e45488b4930b13bcacb92410119241629e88bd8b3e12b421448b18e621dfa451c1791f0120d68fb8a70904b1a6ca8e458784ca09a47f844d59ffa0fe6228902287eb394c04643c3878604c21ccc3d708190e360cd931d11790a461c68291285e0a5482783511f0d0e36a5f825d0c5e4432199c33f06050a46aa9904c832f051c1a8808f071a20943de412d88f211bc13c866e8023065c00880850522324464a812d1cce09a41a888e911f207ac19988e4825b0e6446e801111b20d841d788e904da099409643c388ba0262148c39911ba065c008801900420f0c47483af03d601e4472829119de33cc6ea803900a6023c3db87c3066623e41fc87c311aa09543d4812b07ea02621fcd24307eb122c822433391b20ccc89d91d9245a0d5c5e583db124223f448e923511c223bc3ca80eb07f10a46008835111f244ec8ec922d124223f448e870305221e546b043c384d20994136839911ba004446c812d1fe209a4136801111b20e6446e8265025a41340109333122a375434d904f035b517c998412d85e60bec1d983a507360bf448e88fd11f21cbc19783c5025a0fd441688a90eb61d5c28386d70dbe1b8448c890f12021c842e384c4832f0e640cb82691e9a0bf41798f891e76237448c83b3074a48120cbccc1197a021471e8399002200ac00c80210052236446e88e9075e3d341e1850709aa23f4148891d0dee14c4aee81ad1e62058c0e8830323ea0cec19f81f70a82239448c890f0c0e065c2c388350ce50a4646c832f06d2) (q (ReplayFast.packedGroup 6 0x1ee42e194eb109e19e42a1849a89e30104ab487b9109e1efc2e188930f6e09cc63a8c71082a590c6fb849b0c5653aca0c856f0c8e1cb42d285a12c2a37cc2a184f1261219e4453828b110a55eab0ac4eb0c5631d46388189236e15a414587790cf255ec4428da509ee229a8c4d1892ad11f4e24496dc896715fc0a99614821304243e984b2adeb0ce419156f38c2a1a92b78c1db03ba17d2b77cded00ce498cb1853d189ea4f42b76c06708825baea4e821b29b15ba6005942eadcf02bc26156e58b1213ec95656e38da6171438e56e186a2529ab6fc18901495b76315867cadb738244698deeadb346841af47af81d61ebab6bc4cf02e61532b6ac2f701c15b4e272856ca63f4c7c17b9534ada31c3c385856aad9f07ac07052fba5f6452c040471d8646081438e861ead9b1d540a58518ad97357c18186f70a710856042841f293a23340c38f9f042a086cb64ca2d08855b1e02d93ecad8b011c933562787aa102a153c3d5054d4ae61f68fd08fd304fcb1387e925715b0e0838f04ad8300bca7a56bf8c56123c40b56bd962e2d0cb5dc3d90f191d063a0835cad7305dc27a854ead6f17ac22156b5827e589e1a89626a33f28b407280df067a467ab59d3fd0da55ac60ee859cad5f18b4a7156adace2174c22056ab8ae236f2b54c62b0c8d5a9e3c08744a59b4b340d956a5910e22eab44c1152d115026023824300b601fc8f2810d281e02942f29408ad470ebc10056a189de53aaa14c31928515a7e44580050ff650cab4ec28715e947a627691e8ad370754a1756998ffa50bab4bc2e305ce0802b4ac5d52ce15a4e022810d015a037a9aac23f045e0c8a94dc0a725350a361469354ad23099c8b391710b3e07540ff82012d1f0bec13f568d8b3e459ab45c0f306455a2617b94f489e7201c24482910af213ca95cc17725715a1e2e19670ad0b13bc0a58466ad07224c8b356718c5e59c2b40c43f01ee11042f3841f010a459c2cf9681023a0c8c0c7923b050250cc0ea8035018e0802b40c34b0d4e189aa5bc047047e52dab3fc02f03f559f617d9526a57304fc95c55bf887e11048f284df2b7d59ee0c79679854648ea6f6c4251bd959de5168034a96b115480c516784ce459a92dcd15088e3502148c62b0b86201c4498267050e5064323867f0cfa0aec15e95cd0522496ca5a451789de145ab3ac281293937b6a8c94af1bd9573e17d83b88a2f050428b557387e215ec0d95301a6022184ab9556f85d603128dfc4ef2b7653ac4264205846208128dbc62b109e2264abc867f0ef2573a279c267050e13ccab782bb2b9a52848df94b48bcb17948db54b785ee07ea99fc9351009202617d811c89e70a1c133862b082a124c99f867d09e213cc44c88a1126a1ff4404864522e2573415d85a50b42075ca5b8228ace7019c22085e711a65362a13d42708f5536646694d9293959c6143867cacdf1144b36c445216559ae0b9923aacd359a422384551bd959a685384491bfd599e1a783beaadb55b4ac45665ac62114cb31c4511c11225e44b888aacc305440d9565f8b020fbc0d9565d82a2055c765565b810a016c023926c9e670a6c05183d705ad1f563ea89e1029a056479949e18faa278475f482183f22082b2cc1fd24160b6ab2bc2e305ce080ab2ac23905ee07f275ac151029a3ad2b29c041029259448bdd17b011d594627781490a31593e385870f031215b2b1fc2fb2c7d59361348ddaac7f05849c7c40507814bce23584750cdd227e025889f03fa52ac101822d04725924173938c913f0b8c17b938f063a019444f505780ce23340c1889e9f231c34387806708853d567aa814702ba3e427aacf550292415a7d7c2790d3e170411e946f03fa0b8cb1f4ecf82a24bca762cecf02ba05647624ecf9f5e055c767564b893e130aad0c041028e0d44ad0808eac930a6c0c380a4848b0914040564789de13b46d55645a93a0a6c14b955f00ce0914220843f01021c3489486d12295590e24484851bed58feb1f829705364e34b20c407048e0b6ab1fd19301460b54031818704694bae08892eaac7b12142438df281fb0a7cb0894a90c621a6c34980fd0d961e2ab1dc27b2c731dac3354feb8ae215f47f54ed19fbe056476856378e1a110a122d49d05362334901805b04920914220843f0d8a03fc89e563584f6235a9dbc481276d58ce27a8816ac63435422a8dfaac5f07f4a5582c52325504e276862f282558b634f9564ac5708e4b06562989de13b47ba562789ea05dc099562585c60b941df562381f203cca7a51178af2160c88b5621895a536a45fc047117d587e02d929eab1315e4ac4561d891256eab0dc46b2c3311d43384e539ca655dab0bc84f2b15585622e8518ac27531c04456118312028ab07c01f006607eab06c2f303f951fe1af83b8a71b3e7c9c640fd853e18c4a3f932d0d260b5416b80a301fa0f941a0913cac171c3c07f8322a8df1c34a37560989021dac0b28ff2a62b124c98a56078ef62d0aafec0f3023956de2cf87470cd556be17d81fcab0703ecad7419784d2065a9f3c14b2b6d48de13a9582827704ec9f347c782821f1a42dc6dd10b53c469098f1099e71b7c6794be5891648da4c2c14913090fde3cf83f697c72f8c5f247af866e1ebaacfc2792bf9566e277959e8127463c049446180261182ab8c0392ae153ce22594f2a8d7) (ReplayFast.packedGroup 6 0x1d3cb54486f84ee58aa2a8c3352a9d14562a8821f10de145410f889b2d02480cb7f489bac8a234cb6d486f90de5a049e396de90df557cb2292e28aa3087c2a8920311a65a022a8c21f082a46dc45c92e32d025b6c3bd88cd293a019caa284410c56124c0b98281099e174c98a93d111363dc443785770aa15bfe86c8445216d5b7e869844521615b6e86c84531c195a06a578425263f54646f752e3a1a6114c70348b9884a557ca8c88b91c0949d62029274a5571a7416a48b98b1251a4930818909f6584403184e50ad20a6c45c523da68e48f49a15225901a48928b6c1491b4d37b66f6916d088e37ba8b6ce091bdb115422490b2911f178c9b194f70d1e485427186c90f15145624985148c871d34b54421f8c86087c86d483b86120c2c1868d411a8604e4b8c804b263d20e63e0928e843f190c41d826d2d0220e4a8992ab22da017410f4839847a1a740208ded0bc64574931862d0c42189401180170b3e4ebc0fd8277208a1d3c324888f112a20e43e08429011e12b409c815701ca3c12321c83b08a2111422986432393442c70794a52171190e22984510c865bfc704464384da0104229864301161efc449844510761a7411e92e3237a0a043a79725080a360e13b82d2843f1a74124930d1a6e34cc191930b2392087a41dc83b1b064362b40d7012c61360e41d96810c5609b402094d32dbe360ab40c83b04da5b6c745483b88a21114229883b1c1a42dcb9091089077114c13680412d02190a3e7c83b0f9e0312b93c6fb28215c966ea972120815c8e432851aae4308f4b8fc0472675190eb6f8d848a2b1d3431584150ae613b490385151116109c3214c81990231fc191571da7d2137c22146438c56190ab8dc15720a5204e4098f1aae3341140ab8f08ae2f1c2c34a571580c201e2b88c2fb2e210076017801d01c95c4e0ab815d1e3d5c46b60959cae1f1d34868570d9a624342b85c62b2e095c269d78200a60b058c98257078222020ab82c74f02ae49aab81c2772b5d354e2028d52ae035becb7756ffacda5bee0309512acdb59b4b77d0d5088e4282b6fc047047601f40309408a30718b4136804123055b6ea2f928ea8af09b49475183a8ae460ab63d3370f6d472698691c8ac7f09dcb1f569186f62b6ab40c29525c559ee2f486d2ace71f04396564388a23a6aab9d0d1095e3c12a69c497282b0a54463c8c7011550267459399888a39fa9cbc04125c7122c91bc08b0f7e1edc3d687c32dd2026a8dcc111237145668a593589aa709dc16d4d3182ba48da45fc5c50dee07f212dc351028e096c9cc472d84da022a381c1530cf51ad609e81772ae519ee3a692e28b4b1c0c38286788b43016c94e94d3252113e60a18088851b18aca2c40ab8156404c22984511b9246dc81140ab851a435c27c828d2dde09cc27c80ab051a10546fd90d9251e18ac3df87b71126201c2e194e31bda019c22085a121a650547b845a18ba65b7c14082bd0cf61e5486d44f981560a34b63810f042a428422391b721a913ce0a194152731085602d96c5008e4f1c20f8f912cb60852055c28d015637b4b399630815701041468fcb21ae55a43df87ad112609cc02d84f921b218aca0c918321aa011c12184f300fe3c1408280aa89f30a347e58041051a435cab487bf1126459c023805b00820a3486b95690f6e34cc69b84150b4643544698243214201fc08280ab1e0a5024869862d2c863dc2055d0d70b42109c2d2859f008255a43dd87cd0f7e1eb444982731a6234d40a680c1018a003c05580a905d607f413f8361237a50bc8ac82830e5e1ad2279c0472d22435a278c575272d0a3627985f7051a0104212841508a6111427c88bf04e6354c8db8e0d09e2381c24480670882174c39651b780b645526a9c0412ad21ee43db8415278e062470684f124761224a75828109d646da45fd51b2a96356c45f44f98bee234cb6d8d1f1a360a4227bc35104b513ce2298451088a38246aa88bf21650a4602d96c527890a36020828d09ee55a43df85c3088a0a447e4806711a611047ed85d3091259c2148c28d09ee13e402095690f72213cac484530f7e13cc8818489052113ce14684f709f213cc0338f91008255a43dc884f08a61efc3d688932cf655e46a9567b8b060a3427b84f909e6019c22085d3008255a43df85c32222355eb3a87d29aa735747068243008e5a0403f44f3808255a422284530f7e17dc68c8d1d09e642da27cc5f7088a114cb6d805b008255a43dc884f2b12234c8588d1b1a3e1eec3e687bf1126090c023940900fe3bfc082814d22ce109c06080a91ed513de132828d2df6234c8868489084a552c02d84410ba60104b0a808a851b0104b7e95690f7e1eec3dc88930f9a213c2288453088a38246ab8fd72166354c02d9589088243fc2e98f83027a0a348848d551ab25bfcb3d8f12851b0104ab487b9109e56243df85c311261edc1398415091218acabc941929d61f4c33c85830b4a168427b84f9051959ee02d95bfacf656fab7fcd552dfe109c8b356ff816a011c02d843f09b6137c2208085015202cc0608fb11bee04142f7807f2cf608fc89e56fd88a2441ab7dc4252a355be60568194872f0f4c1cb8856adef058c29c56dd82b25a1e3a6926aac871234b195615ad0e1efa6fbc42303ba00d263ac1690a7131c63038bb28e5b18ac04587bf0f6e))) (q (ReplayFast.packedGroup 6 0x16642f75073aa8a37e40d7907309b6137c03380850166107433a95ab124941ce33a8067083a0214aa295ab145a24960278034835f501c6fd8f051bfe06bc850483f82e64a847b4445982e64cdc7b441af9fea1ef43f6814d020e37e433a81af092641cc22e80671fea1ef443287b72292053420e80850ade434c86d867b21a211f427d847b08b202942b4829b0e761e2222cc17325423dc20d7c0671bf211042e98ff50f7a1fb43df85c30f82053408384250c5619e433e8281247605cc0d881af0f361164bca4585a1ca15d48754459820e37fc22c9407023643447b8816b09de249442544598a8217dc2838459107e1612bcad79521a55e5e2e39318af2b3fd43db914926a23dc2bc9c57521a141ce83981b0af23115c77b578788ae41f26fccdf92f0e501c6cb84891fea1ee4427978faec2501c70757879bf2114c77884891fea59763dc884f2b735d84841556f85d656e26fccdf9263741aca0396309bf3501c6fd826d1bf241ac01c808b0f761f34782814d007209dc11e862b020e33742cf84272ade07f26fcd4071bf65464822826b208a59748399045007237e2839c173119937fea038dff20e636e26ffd0731bfe501cbc3976f29e6470c247940726365e3c2df8e0aaf1f0134218847f1c154c6ea03826d26361ee44279774af1b213c3dc826d26370234bc2931aaf1315fcae987b9109e55e2bc3d0732f125e1abc5c5f50c415e26a0384451bc15e1e83994072dea377a2f9c5f32b4e104c0ff5073889a41cabc1d46f27815de609e8f5cade3012c13b823d05f65e1a839c4491bfe41cc33a804b04f210dc227930f20e208f434f85c103fe5bc431052d588fe4b22839c4491bfe5e0cbbc978920e65e1496a5789807218bc24784170e5a1edc40b844f2f125e1486a5789a0da13bc7ac578781ca00bcace5185a30a5672bc2c23d0b8e5c0abc1d045089237fcbbc90d70c5e49cc8685779a38641aabbbc445089a3782b65cde32d42368aa8bc33d2d9537febbb95172ef237fabc0c59f262d37fea038dff086e53c2bbfc59f2efb09b43225779aa2e5ddc22790d4aa2f545cb7ad407295d545ebbb976f2eee3c14b7a97812a2e4c660279318adeb5de40a6810700725ddc7fa87bb0f9a5df4bbf96f52f03171ca8b56f58072545c11e804f086612b406282eb03fa098413b90452e165bd2bbfd77720e6013c2e38433095a03040548f78aefb4c3ca8b57799f965dde22294072ef21134bbb94f2aef715fcac75777891e501cbbd8de11c16013c2e3843108fa09b4bbb577ba80e4c3c6f05779889a5de29a0c4fd268121b60bb935109ea21b2bbcd4071b715dde9e883f52eeb56ec70257738b7e10b2bb8c17726515dbea038dfa828313bc0a0867a90c30cd4113451d8eaa1472278d41310c213c2bb6c005285d5dae9e09700aed31074024926caecf04f404497658f72213cac4576382863dc2439c7df10e55d862c1849aaebf03dc273575dab1241eabadc88d2831350e1358d42aeb311442238d16a18f111422890c6addf011cb22486d8fb221b42a7566facde5bbababc1431e9d5cbe0a9972eae8705ac1e04ee99dd20564ba151e3a3c6051c0ae8ebeaeab04f40a98f72aea7416454c55c78ab2138a3b1c7632b8d445e2bf91169e5b160486e4ec99d92053409e8eb89d933cb40a18ec8a3a31b048e8575182c20bec1db52af896e02bc06f4d9f9b3e054c09e8da8a0ab1204957425d8826039a097c12f0266003c232825c9ea73d4c0a3815d1f1d3d4e7a9814920a95d3eba592dcae9b0c2c08f574b847208b41914fb59f6a05440ae8fe09f6b3ed40a99054ae930f6c5f655ff82ca101413d876b078258ec0f895feae8f0c74185811cae7f0b4c185973eae8b05d404e574382ae4152774cee902ba3c72ba0c1471b4d5cfe18482aeae7b1bac3b85693808a5a4c07282e906455cee18f82aeae73092434f827b2bfd569627d81632b4945ee020815d22f64a963a892a4ae6f11d429e573589123ab2a69c62f29a54c160229304ae671d4428e57318bea187ab97c13d1f1d5cb6280856cae573f840a48f38ae3308f4b8c57298b8258e2b92c11101015c662e09702ae031dac24086709b771b0c2614d9f9b3e36eab1cc69f2c715bfe16a82db07aa5502b7acd3121c95b7e9d78f3b0dda0802b36c3d90d2559a6b2e9044ac570a64b1556678e1a1c2431254d38082534ab22c2e305ce07eab15c29d0645480e03183d72405533e17d9666a7a3054c0a68d98a63705440a98dd6a40751bc90152b5930e3cec377853ca4b7012cb4b802500c64ad2901c20121df0b8cb7a4e2380ce08b42f5931a9bf3022c3db91490f7e1eb46a18f709b6701942f24d4386a252fc007812e91731f1441dc7b90e590e3e1f7838e848b1de497287990f362cba10fc21f280e087c122949d2d011b1692d8451088a348a122c21f280e087c122862d053e0a0486d8415088a114c6fc8e232abe019c2208e1b0ba64f446d94515a3aa2fbc6058799180d091628a821f117220ecb77805b2c92480c7c8949d048a110414b86c5229520ee45c8515043e18f40209669293a019c220829f23221a8459a85a321de35046a1955f293a415c873828104721dec2498d531076533aaa7c8cd0306085245cc21f0a2a22e2233c4f5028e119a45cc45108a659b46ac8d551c12091408b90569137) (q (ReplayFast.packedGroup 6 0x35b43b597a0987b12246ae47a7850e35aa0dacc912f32335c49282b106220c1c17282e308221e9c3b583bb027202343db87c3036a332c61e8c9f09160a14ba24c3d8f4e335cbcc892505620c44183841105ca0b8c648876b077604e404687b9109e56240da8d6f09f618c404293b32ed2344c2228d2e836b5e6404687b9109e1ef43f687bf100e5e8c66b89250b060fc424d82bf036606d4245822102e6041403880a30102319a3d3c92505620c4418384112f32335c35f97750f7e201c3d386990e42359c6b183f1057e182c3048bf10cb630f23d3cd7519ae5dd43dc884f1ada122c31897a32f32249436583110d261a443bc878b0bc6359c3d38c9f0146019c966c563087d1e9e3df8871100e160c1f887a70c160afa6baccd72eea1ee44278d6d090a122c3de87ed2f4624946978d21259a322a6b3ccd72eea1ee44278d6d09161ef43f697a3124a35d46b38c99259b160c1f88153259935b624d95bb0b0635b2bbacc912f325dd449257a3924a335cbcc82812f4657e440287b919225dd6158808d027209f4bba57a399225e8c3b587472f32335c6b6857f02a6574c3de87b910ca213c28c845d2b755e8e648979905ca0b8cbd1808d027209f41df57a399222494140979905ca0b8c3df8807057a0f9cbd0c27d07715e7e21b844b0d895e6e13e88d68d8b02141898311060e0c543628d231a121134b398c8099e311fc2df8668993b0a1464e4c91924a335c67883eb05625e6c18883070812324432f8b16af3b014caca579b99e2249466b979905620c44183840907d62b7abccc26512495e56027827d2ec95e4e13e85c125e95dd6188830705ca0b8c20883b6997f56546494c9185ca0b8c57ecafd160a0dbc58d492599d2249466b8c93197e5dd464854c1909e53044264cbf997e04f40468c91091605d43db87c30132014418883150322011c47188e124d9324665f8175027a324463c578f891656eabc6c84d2af158960b39624af030a543178269118d5dfe13494d2aeeb0984b50576585ce0b8c2e68202addf09e4b50541b85ce0b8ca0d56a184765bba492cce92eca107404282e705d25a840338924aee7115c6aa576f88fe5dcab50d6a11a37113468d56258ed65892bb2d76519d15da624093eeaecb3404a03975588a631e2b94d72918e61114637572988a65c362268cf8ade304f4bb29330ad9712b492f56a1a80e31e29b0c2e705d2107c9b0567380b65da2ae7cb9b06de2e1aad0cb0915fe0d8c58a559b953e2a741b18aa0a8af048406e4dff808209a404795a10f6e003c8a4959a9be3037c19e80e48cf709ec11e85c12c5a0ecc0fe461589024efc3b2866a8b7b09dcb9444598b7a4eda0c6c23d04f21704b1681fd0c4e1d9419940739bfe01cc30a818d0912501c33d8459238637c40a995bb109e21343dc8da528ae022222cc67b091211648e190ae9d9f450ca0c467ba80e4c7a0c6cecf031a019c20f861500e619d4a0380852ce6013493691c32d96573c427884d0f72367c044808d000e09d4b7896a10cf6375ab78c41f010a019c026926d280e19ec6d056cba386122422c967788ae43dab39d4072cc759ccb318de0ace7114cbc34ecf831a3b3c03955ef84da0232767c6750096019c20f80852a8a56acb3b418d8c2a01cc0c691c3280e3b3cbc695ce9d9f57bc42787b926625e1476755ef89121164bb090fc831b01cc0c68614907f001ca75418da80e20fcaf7818d2b9e213c42687b90e5a5bc400396caab9f1224bba418dabde501cb39884f0f72573cb788c6f03195bc6a5c813d1b4d59ce244978eabdf122422c845320f257bc2298d57109e1ee4998813d19660632af7c4531aae213c3dc933126d3054409e8f4a9aaf1224adc483fa6d2355c4269407107e001c02094eb1bca13d46d1483f907e355aae7d5cf02a23752ae7d4b9011a09d46e84d57a80e355a9b4c453007220fcbae531b8b3e4da429a46158c2a37fc85046158c2a5dba33dc2770cf537e63db94d08cf719ecad5959c8cf7019c7c8822d047257ba28ec1550a3906360b380671f2208f4b81827705f65bc42da84b70ec60f04200818c8c2b01cc31580390c2a013433d8df926364114ae780392eaa02243df889304da09dc20f808500ce49b47c8864516e2167ca1e886f03b657bea05809eab9f00e4baa80890f7e224caf74df980e600e430a867b0b1a5e4cbaa80890f7e224c6fc97932b9e18acaf7c27705f65dfcb1755cf84ee09b45ff531b80725c326fcc16d154919ee33d9673112919ee997859f0c565df230ac0730c2a4344a3981530f7a21947b884ef0cf6436a30ad31b1ee204f40338441007202243df88931bf2185430690db035e5c0c8224df9a1b606bc82281671551226e13b95ce835f09d444d40739bfe501c0d78def1bfe06bc6fc80730912116422b90b328cb5e5c8574459abde51ca0d7c07308b206baa2bc0072d4106bea0381af1b2d1ed63da94a29aaf5624703445980e637e422c803928ae355c2bf8f0ea8af5e5c22b8f12a0e755e442787b928ad355eabc883f9076213a3dac4e30d92519222cc073035f019c7fa87bf0b8611042e98d5680e73c14bb781af1bf218ac6ff9073214e05347fa87b72f02428c22c809f1fea1eec3da814d0076041c02880730c124c5a22cd149107e1162bc0c14d2f024c62bc9d79321a54a869c5853c8b33) (ReplayFast.packedGroup 6 0x307ebde8b7f0712307abdec37306e22e1260cc38506e63062bddc36506fe0ddc60f57b986160c74090545da7c25174ac4575588fa5d52bd7c0492e295e8e0a9814d1dc958e61348ff69b671e64bd14cd9809e3362634c04f18d108c61188db2aabb09ecb1c45e5846217927f5c57f1fd553f613b955ca0af3e4482b43f7878a0fda759c4971d6549ae2dc926aa837013ca0d46e98dd253f29ffc50127fd532e61e94caadcb062cb72562d8dde592aa02c2792c594af607f97ae81f703eca024cd3806e334a6a2cc7b1a892276249889c8a5314a495e557582c255d2928d3e924a12066b4b8818a87b012ca1e535b84ce4d6aa40c73b08f550d602485c7048610cc0fe8d5f24fd48b6a1a922d0f6e5202b5fc547209151c605094a9271919f631584930cf94cde20b96be8f8f052424b8175266e1edca38800100061f1aa74d4db0f7e12b444994e887eb09cc1fa849a9fef09b41328ff6a29f0004002914eaf6f05247a6526780b6499c9e257b580c2090c2e3927f26bb4d74ac24c85990a336a2d8c06122a911662d88458a4d707742f4926aaf67485415254e38c56538abd8c6cd0d76131aa0ac26d282953dea7b938aaf5f15649c5517d82b245f49a357ada75e0372b41d6830f7d5a8eb5181feaf571a1c1f18788a85b006c011807c9b7736eca169354858b0b1495f57a987aa0f840e857a784da41fa630cb1d18c25ea43cc97a6af531e4462057a78f3e3192bd2c793186d5e8e3c8879718715e7e213907caf330c5436884e2a4930b0c1a0962698132fbc6048795181520f6020883d08514906344821b0b3113e601f9249248213e2bbac14d0fd63fd266ec15719b95dce3558690a46f09cc1429236aecb018422095e700f95d36020841509de5d32baac4bd2b495d3640b87b71ab95d163ef884aa5874b0c6bc572984e6574c3df87bd112621949af84650e054cfe133828526be4cfcafc56998072023ab39c05b0149166e10b859b0be14c1625e9304a8431bbca10566b85de057c3f08810ab830d143768f3aaa3b0bb4a3d8228a9fb0ca405d82f0a99b185c8c74dbb8d6e36eaa16c6d10d7e130a5f1cbbd17721e5c5d44b6b96d62f8ca168b7f06ca2e02a16c37706d62e1a9f1c04b05f6080a07ac0f301ea027a96bd2d721fa15c486d4b1b8f222c6a9abc24516654b5e2b9857721a143d688290d30afa43d2935c6330b39490e18e974c9da35a643e24d7b84da534a6bcc41d08fa520a6bad19307c2027a6b7ced102a6053478d4d6d808e54ca6b5c55308f5359e2e6804f03fd35760a480889a5f129c07d80b29a571bbc79d480184ca574a3efc7df10024b5a693c03719f93486236846b07b20f4c3a24d0d9a1a00dc63d821f1a0134366908d0d08ae31e2686cd211a1a0c4c1888307062a5dcc6404d219a1a5beca7e8d549a2746f4935888b000a1feca5f4127891604a43e2862d04da1cb404680050002001c04c8125024e4d5ca5f4d0d809e08f4a0d41298f721cb4003812899b7019c2204cd985c6332c6344c858ba659c263dcc7b190a340266bc6bf0da20b8c17484c301c933460029170999f122c9214ccb84f208f42e081fc99933cec30f4cb785ce0b8c0258200993f0994a694c85990a5d5264ec08505ce0ba420f95c0990b011c6424c918c621204a414c859ab632142288d54990b0b9c17185c12859320ea0380aa98f74c3c6ad4c6b91f223d41b188fc98d30c4c183976518d209e4126492588fe2492634c2e705c6173410049258b7e10c23d3c27b299906d62b8951c806f249415881b50f4e021405580371a1a1074634804f24d931a60da80370f4e249415880ab1a1a30f46418067089a349a01bc925056206d43d380ab05ce0b8c01b8c3d2cb6011c20f8cf918d21efc449979f04865a341004c698f4e00dc49282b1036a02ac61e8ccf29ae32ca01bc92504e60c1c18a82e305d231ac42787b9011a5134947808b027231a401b945698d724941588273036a1e9c055808518d6107c033949d088249b414085d3006e022c3df85c30fa631ec469804f2a0131ee0278d0e98d72494139972918d6334463984571a465e5c2e38cb71a4229fc09e857f09de5882635c7a7090a5e7c226849b18d615fcbcb8c7a987b0214b3947a79926249414287a695e3213c42687b90f862f92401c48b10062f9404e87bf0f72201c42782bd034e126a401c7c50f921f0c3dc8807109a023415e81ab09351e9e49282650f4e200c40287b9124a0ac41898311054a0c1c2088af1192230f2401c8030f8620143dc8be5190932460d5808c8f4f2494158831306220a9457a8315057a0aec1108c3d192206443d34c91924a0ac40da86ab06260c4415282e705c633646428cdb0c5a122c3d188c715ee00dc30b8200987b06d44928c3d07e233642598c84987b06d44928d79193e12ce24593e3093506d6492979919225e8c0da84b3187a09f456c4c3d850e32723d3c2bd034e2ad2259d7750f72213c0da97a319225e6466b892505620c4418382e505c6104466584b307761e9c0b38c3d0936160c1438d7a987b117424484851e2e34ac664966b115d1e9ebba87b9109e06d466b8c3d1ad912ce66597750f72213c3de8865036a324466b89250e8e1dac6b684b30f4d332e49282b106220c1c20897750f72213c3df8807036a3244bcc8cd705ca0b8cafc8d7b0912))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec6e84b898e1a188c67b46fb82321bec18082cf059a0cf49689513023d2db60ac8ee096a711b4b9b4b3d95322a7c1b98aac96772db45c483731741271e4e38b1106e22baa4e3c38906ea2b723c4cf2f20891c5eb31812120e1056e11a86268243598cb18411982421bec37880d123b2357c19e830114fe271c5dd913502b6072408c415b82421adc37886fb06020b8c19e91d91776271c6af80d10e2e0ffcba5815b285a047a0adc2e3067a357c8ec80d102421adc37b86f10df60c044e38bbb0e2e0ffc877974b226a29fc35c8b3d2a261e245a982c10cd62e8c5f1815b16752e8e507821f1dd12d4ea8982d503ea316a3c4c78905320b540fa8c5e967b0cf48ec81210d6e1bec18086f1226a357c06889c717761c5c1ff90ef002e017c10c8c5c8e2f44d453f8119823235bca0387171679056e7939051224a056c88d49c79abe29fc06891d9067a2eec89a951703920464a03871717462cf2090c33d02420c0c9d78bbb0e46072408883ff018e03540688d5f05c6271c13c8b532dee41543af84fd28f23564ac84b53a4be2eec5a997ed21de35dc6b48cc702922f8a4e3c33d02420c0c9d78bbb0e460ffc06380d501a22f6c3b98d5105820b0c4e390ef1ad2331c0a48ba4938f076c10c81ff1bee271c4104d5182420cf418193af17761c8c0e4811107fe031c06a80d11abe317662e8c5f98b65fb262ecbbb18b643bc6bb8d69198e33dc0a58be298b708b47d882d52f8207dc2194bdb867a048418193af1776072408883ff018e03540688d5f2dee470c3b791d116a73ec4be04121867a2d4c0904bbb847a189c31281f717752ec65998b250a962af25a9c33d06062d4c8e191d90e4603446af94070e2e2ec45d18bdb03ee2cf6a968f6120723efc73a8c3916792f6e11d96fe97630cf479d823b176218945ddcc5f05a92ec611d81f71e76189a5d1cba31ea2054479b4ba3828e04f47d94b7b9ec2051c81c4b53867a0c0c06a8d5f2a820f54bf18ba316a609e416a4b618b82189a5a9c7232a825f9c9d797e307b203445b08b7b16a52e8e21981f705a92d4e5a9909903ee189a5bdc59317c52d8639195412fce5f8c6af96ff03ee54b25a9c77316a62eec5aacb55206e41325aac7510e9e42225a9c77320a242345d1909c959f0d445674b3d82ea2d4a59dd03918722b3e1348b68941f3d84843814b207103462fb91d501a1271e20e85d093672cf45ed49679f6217ba38bc3d7032117ce4d989c7141e0dc44b343d18e1e5b445aa8d5081a33174bef83d101a217dc2cb87172a2617cc398c3ff2a7917ce2fb80d10b2e1c5c386833d0df60c0c06381f903d25fa4166801110425f7420e85f30d36174238bc70d043a43bc2f883ff00c254f21e8c5ff159d03468ec97e52fd20b3462e97df18b6357c96897eb01aa03440ff81db2fda2cec1e881c92a82544ca9e43d196562c2c3cb85f70e625fbc5b08b7b173a0cd430086db0e2e2ec4459841324aa19d41e857ef859a41441b88ae4afdb1c2c1ec90eeafd70cf408f833d06061adcbf482cd11aa076c87783ff02395fa6bf297df05aa316c0fb8b34afcb3174bef82c718be2cf656886011679317e1ea870d043643ba62ecc5d058e2cfa5edcc5f0c062f6a62ed1d9161e3174bf28ae8afcf0ffc6b057e5849e2bda62ecc5b03ee0b3462e57df83e20b3c59a8c5b867a0b8c62d82cf2fca0ffc89e97deafcb316cbf1c23b27a95f860ab91e298b718243028ad297b30c0c35e80b297ab1e448284bd197a217ec304860517b12f465e885ff0c062f525e8cbd10c16316a62cd7df18b217fc62e57df8bf6181462f4b938afa411a5c7cb8b171e1e5c5c9512f883e53c25e9cbd3225e3172beec33d05c6107c9f488ceafb7144c2888a329ae7144c2888b1e974b35a46b98cf7174709d43aa8b7496bb0f4c1ac4b5596aa2d745d1854b175d2d762a4854717492d565ab8b550a8a2d72becd7d1154a143455157d1955a2c8c2878b30a93700fc698415b8eaa056c2578ba0a8472dbc5ba850d16d94ea66ea97d12089233e06a93a8879f1cbc1e7949b119e099ca1157d78c7211eabead1550b8e090c53f80251abe0802af6c48b2bd948b624a922ca9c31f0c40b809909d653829f0d14d27c15f4e38f918f0dd619a2960d47302a64b02aebc05b014201ec03e8d7501ea575abe8c45320695f3e02485c708655f36222904093fb15f4828471b95561c6c55386d90e2d1c6e55589fd155607c454b871b0c162aaa4fec9fd15395f2e39d8786af931054a0957c7895e53728bbc08522ed51d6767808c914711b4a3a425184a23cc44518e3caf8b40e461cc3511ec1309e613836318713ce636686c70a09391682683511e711aee36686bb098503ce0798bd78ab606525e9ce4517a617e45eb4e458c0e180462c4e359c6a3912be1c3c5078e2bbabe0cded20f950ee516803508760404273537da0a20d447cd475d82fa0a143ae485d883a50ec42e464f8ebe193c3b2937caf7f06140c59354af1b1a4c347821b0be116de02685b708615d6e0268924a33304f48cc54eb80825d9a9b7d4eb2f1946668cc87b72a8d493e0bb813d0fd6551a8a3c3d7081521ce92791472a5d15369b788730a994d2ebad9578a5f34aec6bc475da6964be412b475b84160acc11346ad8eb61ab43ae57bd85c60cec1914c1f983e0dac1c283831721) (ReplayFast.packedGroup 6 0x1cf48ba407580ea560403683a300ea036437e895d067a0b8c551811d07fa452c55fc6c3098d2a8e0238aa2938718b499f48c3af8237b4a7f482f905e3bcc0a68fba905f054c0ac8ec68eb35cbcb95473784ca3b7a1e8c03f07a101d603a81c912ba164a339c3d707aa59ca03ac82f00da0e8c1d28391074e0d8403a8b39158e2ba45728aeb15c61e74339875880eb01b41d283a70e6e01d2339c9c30ce5035611d8abc80eb257406a807504da29fc84446b3917622d443f920f0b5a1acc2584075905e257406a806d074a0e9ca95952d160e01d40de826d12ba03540368fe1029a0bec78e407587220d8403a864105f62cea03acb3716162afc3ce86d70e5e01dc461807496773c740a18f8e958b01b419e8ac49673508c59d8b3918012cee289851117ed2026036833d10112ce62878bfa8eb32bac56e8ae90dae1d62594c17529812c8e23c95b4960f2c8c2138b38959f13f4059495d867a01b44ae8ac5839220224aec06d074a0e9c29c958100da0e8c023895d154708bc37d495d80da0e941d3839105c65fb44ae81bd07fa452c465d6d11195257603683a5074e2b1429c40d585c60cf403683a707220e941d180d52fda25745518808958b0cf406c811c957b011c968807c954707240de83fd22961b84465495d81aa5fb403683a707460e941c893d5039206f41fe86e121de232e384870f023233146b8895d119529c6bbc8fba8e6f1cdcbec450d8a1a446a4b1c14902863c7a4aec95d12c60494552879d1559258e588879d1611257655e879d1589232e5558b0f024a2b0a389c46f08f219c21b9c46908e619c206ac06d07460dcc06a86fa8dcb11fc21a46e1914658642b440d5867a0354023811e87a30564a5e93cf01890dce117806d06a70cf417d811e81a3107c20e912f2f8101de1e6835280eb0dd43ac406d867a03448d483730bee47540368ba114e20dcc06883d10bee46bc03b807503e207842a4860512ca258c01a454992ba243c01a43d186e629c40368aab0c162a5a1b9c33d06e61bdc79d83d114e201b46af8aa30db62aaa1e8c0d1156a1524538806d07a20f5cbf691d9154a232c59d8a9e8a9301b45388aaa86e7357c8ec97ed07a20f5c0368a7106e607dc567882f0dca2e345ac8bb7173a2ed45d385490dc21c4a372c82f159e29c403683d107ae5fb48ec8d5f0dca2c1c5c78b2915df2d6c5778baa8dcb1b643728b9e96771c4c5574b07959e2c1a594cbc316522eb43898bbe960f29c46af853900da5f6487e4acf81a22ad21b9ca7100da2eecbf680d123b22dcc5bb8ab51abe2cec1b98539160e2ec42868acf1e892ec65c8824f16e92dde0368a7101a25fb45b9826316ed1c4e3cb871296ef01b45388a9896e720bc5d88b7516ee2f545b94bb184ca3fc25bed05116f32ab45578791155520be19e882e86e72de45be837316c91b8636d86e1177d2e2e92a88b094e3070c5384b7ba3e20cd4105822896b71e743c98bc0969341146e8844d20652ca65d68b5b0a922f0a583cb8b160e2eb2570c60916c52b1e574860515c92aee2fb85f117a1232e5528a950a922aba389c713119622c255ccbab174e181c5af406d81a201b455ac1c9081d01b6068806d081d2ace88b8fd292530774369406d80da04e4a8b80e68e6f04e46b997d08a8b36a40a38dd680db476406897ed17760f4418d83d700da4ebc6af8737125215acaef88a31566151455a8ab90e6a478255cc13916225f440928f7e956b144455a8375161e1e7487e4ab58a2241447a7879d024a2c3a559d3af16122cbc59985690a064784598837517a9228e23585688e6f151c08c91290d7a1b243b8873716122c7c55e8b31024a144c1ba8f4e8e6f15142a48b13169204941ba8f4c8a8b2ae45618ac70a1e1e5c87e41199762046456385451575151e7c5904880db04e46af82e30a721bdc94a806d03ca077497f90550ede1b24894854717622b8482445478a8e167682890490aee41122a3c547156501b609c8d5f252a14e405186f702222ad4036905504fe1dbc55986c915c244a42a3c119028e3e0208cc5470a922ca2036c33d0272357c29c86f70232228c9d782e308ee11ac39b84fd25fe233ca90876f2b22167403685e10bd2093435494ed02422dea55acff1014641247338f4d02fa0a1455a43d1867a034420490ef037a070c0e497ed07a233d40a38cc29777034419e9626974b027c152425b84d2096a10cc3d5043243ba5d0c33d018e2f625c4d2d721e92c1e1b98b6e95df1e445d74ab780d65ada430c151028e3caa37dc1db03fd046623484710a6d039ebf091e302b25d5a068c01101a20ac48ec8d5f02320b3416382cf0df61c8c07393af10c12ace5598371156d2b865718371161121865c48ba115de2e944308ae106e22c1a5d2cae906e22c3a577caef06e22b625d0cac906e22b325c4ca9715462a6c55588618416218419a86db2a991cc60a3815d1f19039e37d833d0606034407387310222412c2e393a88e63039c19e86fb0606035408c82cd058e1c8c16780d11abe1cc434f869d0b8e47dc8228ba126765f3481a4731a08a2e24398951320720184b374ba1a09a41140518ba10072114c81e8e631747125c315941497133764398845320711cc692f91c31ac25d4a073c33d0df6046416682cf01a2039c0ed916917121cc48774b898e122e225d0cddb1afe)) (q (ReplayFast.packedGroup 6 0x410422890352386411c4fe8cd099cb09cc6724cf7997e4e8c6ea4b39889641047f8848b209a114481a8cf716723b8a67bc48b1fe241341398cd10f72213c24d87bf100e32fc6ea91c3208e15fc7d681112f5e0884ade4cc7998e33d6225904099db114481a4ce5a7464132671c14d262d3366024976499a332fc6ea8cc71fe24e8c8268273289a023477191c32f6e411a663ccbf2df63752662c5c725dd32fe65f8457209532fe65f84532f2e40d265fd047007232fc733848b198a27f63dc884f13fa126a65fc44d2082115c82590470072234c8278cbf198b35747a64cbf8f72213c11b905087eb4f348268485197e3fc40a489fd07e932febea808299635e5c8234c998e5e01da649c4a708852f060578bc09917136c2214bc18096059c17d84b701c92b2e1128aca975f2ebc5e0879b17552ebe3cc87a3175d1c6e40688b50e35322623a93db2819321e6ba81948bd701ac2f5844099035854abb4c7f8dea12842634c79aa2a04721e8c10507a1010e2cf81fb020a0bac0214bdd8c5a09ac5ee4c738a5a1494299887498df18c434d96348a5312ec29446e584ca3344abb455d88fe013437293ff0ab931b63b086d285b346cc22140a3853e08c434e823d265a028c16c8017004a480a633d19300c60b54799974a98bf0b741e4852fa2ca2fda084c0ed0b22162c0cd850702111486297852098bb0d143904c5b868a34aa600c3d917bd2fee1f0968a97ef1b8c1bd82ec97c71bbca2346e98dd2474ca454bdb8a061592199c6f106652f6636c871882030404a864bd5874e102a5e8d7cb242619ba11bc4892b2d017e002808e80bb08dc02f805d25f508de03d807d046e452a5e7c52b09852ed65da8bbe978f1f545544bc3847a07f25dacd33176a33a25dfcc7b1a652eee5438ce8976f555c0454b8d80a62e3259dc1c1013d049e093826517762edc31e8b3a976f049c5db869f04da35125dbcbb7177735141368126976f049c13096a10c7a336422acc7b08a9049e6998d0d024d2ed610f803695f32f1c5e787950f3e1e8462a4af795e62bdc3cb8af897633b3c9474b9d841a54725b9c28f092e512a5adc65f0f2228aa41cc6471072225259cc03f246d273e2ca888510f616b2093cd33024e31ec31e86a68d9f18b493946c58c5649ca173c7991235049e3628c93024e1b3c1428b5b139e345402c84912726512c3e282e70f721ff46a2976d2ad1273e0938b390d8a1b3c5ad831306220ac415289ce96b70a1463d848b0c5a48dc002800104b22d668a29510939f3504030828505ca011c9b0926f135e273c65c8351208a09f46a28b590b3e168c9178cfc8d9f049c3628b390d9e31ec5ad8d41158a462a367c1270d8a2ce43678d41158a462c63b46cf96721b1409386cf18fe2dcc64c46cf96721b14093830706260ac4126845718ce1b3c5ac41279672049c5ce8ce519da115c6364b9d824e2ed459c8b9d2a0211566a08c7708aa33f25cecd451a1a353463b862d00724a3c5db9276824f2ed46a286c51672049c543cd0d1a65049e6728c8719da114466f81270896338a093c04900c249bc917859f196218b4543812696b3459c44588950f861fec3e0914f2ad11b3e2cf831306220c1c18a8c810b4631bc02796968d8b1b3c5da8b9d0d9e2ed45dd86c501562d645d88cde8d8b2ce414f949d0d8a115c2258c7297771b3c5da8d45167231dc6a08ce508aa00e43168cfd011649dc6a68bb78f7e1d3c449804f208a191413b859f2cad2ed631e869b167731ec67246cf96721b3c31e8c7b1a822cec5ad8bb500ce113c68a4bb5a806462a59dc63d18f6016c61e8cfd008255dc3df880705ce500c15d42e785ce0b8c110804723de07ea367c2b11672356c05586cf00b630f45cf8d2725224f1c8c98cb302e634141408487265204a4650880526ce4baa367c6cf0d7e2ed459d85d1009e32745db8c73089631da5dbc44f08ae345259dcbb5060e0c4c158824d01565a5c0278b3b18de59d48c54bb5856202ac63f8d411a1211346918bb1809e32725ced40717392e7e6418c3d19f92e766418c3d19bd2d6e63d8c7696731a7434c8b3916b52e363e1951096b735145ad8b8d19ca353463b8c8d00724a3c3df87b71126201c3e1923708be4a3424a935f0e9e34f469c9045158a57e415e950719a60f9c0b98589171f05940e74b8d99d22e3c5c68039089a2ddc6454b8d98ce31cc02c8b8c971f498c0288b8d171e122c6494b8fa51e1edc3e18cbe971b319c24582852b2a48dc3e2800524692dde245923696e7122c01c923696b7234c6998d1b18f12d66671844d18d92cee637970d19f92ce634c8d450d3a46dc02382432d2e167ca0d94a516722cec5628285191611146444b3b967634546468cfd0082124491b4b3b9676322c9cb8cf896771114644915712f2459a59ccce319ca111466f4b1196060d8c5884ac5850a3232465c56307ca03fc3c586c909d12176931801726c611b431c842f0862127c2d9455d8b9221721a9c55d17bd01d65978b310f222cca036c06d00ea0d4a404cdcb02b2363a03acac500ea01b41d28391074e0cf440481bd07fa07c40fc82e300fa017c98597ed11952cde5dc860b16c52c2e210841d08d214ec2654b078e8a4a9a56bc79115ad2bb65a988d6958f0f54163841092bb0cd430587188f9f1e44576404380864d0c25787ce8e7b) (q (ReplayFast.packedGroup 6 0x1e74539529d86a23d6a946ca7d0f3229ca93dca7d0f2a29da933c46926f14936132924ca4af12442d7525586a204ba926d3a722a548f6300891aa46f1bdc100495392a60e1c8da8a2aa46b1c3418d831f0e1649ea672c5c119c9457e00f802722bd48c637e84c8a41f11cc234937aa407436c20e841f24ba420a8f8c033003e009c01895dca3df254c4ff8375145544be007800b22921f0c89751e3810a140cbeb41f583ca07d401a51db861a49328e9c7c323130a54a814b91ab9e0d8c1bd8b90a30b0384b7380dca28b012c17d827d02c2461289ad195296544be0ba83c29ea3099476c4c0d981a48c47794ec59d8a05447a84f09a1be3c249e99070a24b55cc83550f58a025642877c5032b21427602385cd0b820486b31812120d5411e80382851cf140de6038c0b0f2e2ffa7e9c26524793eee21f84a527dd3eb6209939504013e3e3c2869296e709cc5b9828f000246227c6d3e11fe9212e20a884a8733449c1cc4bfb868e2fea7c5c7330dd61dba679c53326e922a605d8ede8e2b0d041678e5e8d630e9c19c82c72c4d16a632086df0c0e1c5445d88b510fe22a42d486b119e5277e4ef879f13b93e06a5b802f2d113dfe11f8047010245a419e81fa9ea35e8c7624f4f84da4b843964e09a0463a6ca038e089e9b409474e94071c151d6e07583c910290b0e1ea82c308210bb637182ed28f61d6a452c329016e1b8c1c388a48d5b1ab446482ec9e8b03fcae3454fa76a153a44bc3410592102a323d1950cd5089e1968595041a1b9c176880b101e220c43f87f710fa176c2d4822708b618ac24782b92612225c3234f37841a180c11447a989f614ea0afc7a902be1f8440f4f33a7d2110a795c6ef18b93c9e383830510be136278fc0290032037275fc64b1d7d3ba6325815e97e7192c5f9417f824a05fa771d3f901493b7e19488309d9f144c75f4ebd817a02e449645538aa63002759cf5b1ed611147b84e53a81239ba720c6e72a3938fe19c83a30815042e085806c9baf02dc37183872cd5086e347821b0d2536a623f85cd0cd916de23f85b69aef166c2f88423006935ce1e3820b065a4fca62ac74d0afa3152357c6310d321a3a2c0c5812e6516be1398285246e18b4002800104b24514aca45ab8b561abc2d74d5ba53a0844a6a4b6786de2d9a5facfff273e39c25f8cbf117e92fee1088bfa95db1dac5764cc384fa5daa576c8d719122bb2494c7610ece497c2e684b91252334236ac48b0da931569468d0898233134627879f1869192e62a81431b4e5d8c0a681431e62192c09c8157181a304401f8cc30e8e3e1462bc26d18ad330e09c8157028605347988c0d0c96330c6089407007e356a6b7cb31165e1e7c58a4d5b9f0a3d6c71e872d08fa122c3dc8ff3109e35bc24d4cc3998630467a684810ed65824202973904f630441e08bed0f1e47547c48f812c023e1a661c21f1f09192e0a1803f1986356c32580ab1ae635dc2288b771c8135de0a18cc31ab6192c0558d7308a23e5a6b9c03f1f0a55a422287bf1126170c7c48e3d1ed6122ca528d091f0e538c3c98eb28c97356c6618c0d029a050c798803f0272192a6b8c47d248e12d425d922f00c2012423b84ff1a1a4d84a2486d28c973d6c23e8f8504e655a432587bf08be224c322859f245d192e23e82732ad234243df8893118a167c32587471fe635be7c485771f01349e8c793132a713426a6395689987050c0ab8f4d0272055c0a1814d1e623034693803f1ab63d6c13e826501161ee44278cc3279a0124b04876b0c7a31ec2408d090a7614f42b7946311ae1aa424d92670916121c71f4d5b82863d0a693cf431a4e11447c14d279e9a00fc69396091f023e1c22284871ab63daa6b4ce530935356e93e8d518ba63202693d4a5088a3daa691c8992629315662a97629a3712d497f94269a1b1c3c386843c9a134d04b0d4d05843e413267cd569229a45ca62acc0d18aa050c22b97971f05315e3169276885b11f427e84ff0b6610b425d8c5698ab050c62a4c5788ea4ec497f4c5588a63d6a61dcc5518ae1e7c61d4c118d365222607d2ff096a4aeca514c0d828605647bf4bf39e1e052475e42ef817a0bba5f8cc0d17e61e445f84c0d8f321e546064bf598222fd43cf8c0e99ef1dac5764cf586720d041004ce5996209f41b94cd184fa4f8a663c6f5098532c63b08767254d2d6637b83028fcf0c5c184824c8abf157cab3417f879a495c0bf87e7103d116e10582b7044d0fd68228cc72096116c81a83f519612ce634e8249261a01724fec62b091609b414a88c7000a00045ac942e88b7411465f8dd5280e331c8258e67088a4104a52904f13fa116c82649fda08a32fc6ea9407198e412c7338445208252946bd904e908309b4324480384e6506444588950f861f048b980012ad1116e65f8dd5198e412c124869f08b6501464a8b6088b74f3481a845b04c2534a22dc69f04920b6a1fac3f5208a32fc6ea904b100640d44208e67198e27f47f8844b1dc6410467b8ce508b5210665f8dd52096532c67a4803a096114482243f5a08a32fc6ea83f5088a200a1faccbf1baa0fd4401c5b120810fd665f8dd5206a01241fa8f4c88b7413421b8ff1197e3754245944d0f7e1ee444988070b86213c24d8b392096116ca528841209e476c1478eb329c6200c15e95cd0f2652524fec48b0896) (ReplayFast.packedGroup 6 0x136451c42ada40618f42ea86b10c1225ac4cc84231322107c34c9131135629ac1e58a63055a1f9441485aa8797107420f870f19f610e452342ada40618f42ea86b10c1225ac4cc83730846264420f8699226226ac542879b14aa26a41e5821114d6049c068847108d21084016864f1962164c2c5899d0336150421c8a4709ca1564074831913060ab4048818093570cc43cc8a6714de1b642ca953b0b4d266623984690cda2774539496b8c120dcc9018657251a0dcc358863d083a1084385873319fa488a304c37313761ac42ea89990c124fcc513863d08461074210841f1446195c8eb8a1d143e1b642ca85a710f622d430d89312a7e285c21c905c8c370cdc5ec460993760dcc32f8a2289b31bd45e74373932226ec35885d50c7a480c211841f12d60dcc30d92ef0d3218648eb915f0c12289c4f18a1d1456522c3bf86df0b2a1e744ba85410b4e286c43c85572376285c21c80ef09b1182690186b112d6186c1b9860913ba2696542879515011826068899112d61ac490189bb0c364bbc34c8608933b107420f8ff907da40ca4b5c99113761ac42ea863d2406108c20f899913564cec9a187a12266269c4d089a50d32185ca91877f134625ac2a085570dbe16544ce85a7087203bc43c91bb09b126464dd86b101a2480c20e802713a626644c889ad13564d0c3d089a713421a64a918b5a935b274c4d3920301a21ac44dd89d3135a00cc00f865f296526b64c88999083a009c99d89a90f461e644d089ad134e454434c8b5b814a411a5a4c70908e611a4211802d0e724bc4b9e49e3944e28bc5ad8a2293bb1e7c3cc8a890cbe29f24e9c9bb0d62480c5a48cdf13a6277430d939693bb480c4ee89e30e1632c409389da93bb1e644ed861d13b9337e5a489bb0d6203449018473083a499ca8695010e121874658869319be0a1c68755018846107420f9501144628bc093869923ae32c450f86771a21543631e841d0e1633f46585501883a54343cc8a73024e197c65895011389543620e8a7d024e197c65889cd2a030ad4670526793761ac40689203083a009c933861b208e0294a4594ff15021e8c3cc8a592a462a22a7fd20328921e7c3ca95231509522e9018a2b144e1e443ce8a2f2a46286a30dc47308d2187430d8668a08f411c14a82871ca951ee1a48986969326ec3588b490b82480c239846928f60b942398469084600cc00f802d10ae1ce418d92f123c2080c32f891696931ac44dd92032916245c121841d083e197c47f88ed11f60d945a4548b8b8211cc234947b8cd218749da544b8f3e246a4ddc6b101a2107420f88e7068226ec1b9944b08160f4c12181eb1692247c47d836f11ed512e35888e7137609f41b9526788e611a434c86910c2219a21b9c47308d219bc30c83729377239c1a086b101a200cc00f89bb08160e9c1d592670cae080a933c47324cd4fce23984690c3a186c33649bb81a2009c1ea83d907ae0f4c05289170846107420f86990cbe475c9f989bb139a26c433b904699fb31ec67e54498f3e1e8452a5379927a1e7c4984711804e464a358c5d5083a41f2304c3e3257d17562fb85d5122e1c44304865f0cae1ac42118033003e107c535922703fd1ac648b86090cae197c09385d50bee03442398469084600cc00f802d26f2181c358870b0e664bc465891e1040517b634185ec8d63195c32f8127240651243cc942d28961ac48ad86a88d6300cc00f86b10405512e211841f0e1a17c465891a9861646a2a24c423083e29bc91389aca85b108c20f8a1f244e26629bcc657024e480c211841f14be1c342f685f10d0632c4185831714ce102c3cc8a1c8c131c44a1693790c12182c5315379922e107c2fb842301a21754388942d26f217b4342841d0cb651244ee89c505663fe42258ffaa893182ca16c711122e17542fb92031226108c20f85ed0846107c9138683135226ac3c889ac8e2317dc211841f0e2217c41858726a68726ac3ca89ac8e23175448946018aae13822eac6010e225124a1685f70c0217543889449268610745308a2328f63404a25547b88e611a40f7866e8bab11cca7d85d4a89719944e086f319624a9c924873913b6093c5045343a68629caa24c5f7267e0d1451147118c0217dc23984692fa61804388942d8bf229ca388ca7307ce480c20e84210e221e649778a6114fa1c2c3998d012b21509e38594238e664a9aa0dca270bf228725fbc32717ed4ea692491a322b518069d48601122217e448d53f988e628d638a8341158e1a5a300ccbd0c0117ee2fd8a348c034ea42fb8033003e4fe42fe860114c650568ea8200a7f317ec4d153a98cb64ea49b3923ca7ab09947fc53a98b964ea48ca86570cb6174c211842127aa456c8e288ed27e723cc9f0c24f11f54f5690186871246247c9e7c79112354ed648f891b0f3e23fa9d4c5f701a21aa29cbc9df13a54cee99d89aaa47b48f447353798c1629aa9b3c033003e52ca2eac41f084617b420e8cfb1a1634442ea8a68a6bf46540fd53438c02269a9a0d097052a39d299fc47308d2487439086ed0cd14c3618386bf0e41483e39991f8a2bf4c34536498d938a26ec300898c81a3483c8af80d0a67726643cf89a8a61b29ac3cf8a1ea5f7107420f823b11854bbe53b8a730f3e288a970c41d25c2378a96bd2d714a14b8620e841f20da113482f52d794ee)))) (q (q (ReplayFast.packedGroup 6 0x4654162850711be02ec3d084b090230e8c901896510b2204465e927a90b30e8c46f8965275e02ec1b080d108461074019801f083e5a8c376860f0ba2511c2fb8349127627d44d38a6900e20cbc3718b9c9023237c43c91950746480c46f8965275e02ec3d082c50a0e12c64fa8a5114c21b9c5fb852d0c02204451c8a4510b21274258499d8066007c9af820293330b1446f80d12406246c3cf891f240614c41d986f723e626324cad7a71389264e3d18a7293230fb4801498d931a29743cc8a54931b1e8c3cd8a8492d751ec4d3496994fa1e6c52849658e120b1421184210ec60c1c4c3493f94961e8c531492b874621fe3cf891e90f30d248d247e5943a108c019801f083e27a41008cad23ae203c50f887f0bf20ebe2ca85ac858b0b141d1c2ad11fd0d26019801f0c2e1874b5142c5922e237c20e920301a20e8c5aa82c5075e20a413b8a8307e252640b087e50066007c013907f0e9a3bcc5fa93172326167c10083490c3a48e410893c3049920a6a2592028fcb107420f90650e9a417a300c421083e1802162c41d2406034400f8027058a41fc3a6807d25c10b1620e80d10066007c16291950406485cbd389c0858b480c3cf8747055a034420e92ef138a269483f82c50c82277c53182b50c324bec54143a391be247c0688773076a0e8a162c3e30d0e0b123d9c027013e464c34395228e531bbc26140bb81a2108c20e80bb0dda174430b8a7681771074019801f00624ebc4fc8201069234ac51e8729127e038c05d4729a32e187453b40bb81763bc2388d20308e211a420e801f084200c44b4853d0f3e25945f193af0dde089a358c6f50991182623886ef161517c665087628bdb480c00f803101ba03940e48be325ad0ab615689168bcb00cc00f83452dbd0dce019801f0de648da166c3a723010b1e1ea966c855b0dcc06882ad058e103c90183a32baa17b2163c41d059a0b1c16788ed11e60c94b07839127c10ab61568033003e18742f282cd296517961b98027068a2b1c8c982ad0c3a184c30b80d1083a41fc019801f081e397c8ad826d208e47044d843738bca03441b982cd04fe00cc1568617003e18748e045e5855a0dcc30e936686e703441b983a391da1074bd3437386e60b34068827e86e70b340cd80d1083a41fc156920307460ea41c983ab0d4e0dcc0e081c91236237c48f88fb11ee236c471874d065604946eb437380620ea423883ab07460ff40938469083a007c01386090a7617c43858687181a03742f292b2855b03441b98917055a101435545f192d225943ce895a855b034420e907f06e60ab41d485f0855b034448b83730066007c35882cd059e0ab40ff46b181a2107483f91a706e6480c2f685f184da23b22f6c3a30756007c018891b123e237c3c88ecd124603741a18e5e8b57156c5054373883a245c1b982cd01a20c9447645a78846107c2f6437381a2107483f83732072400c138827f11d90dce06889170b4e589c1a283730846107c8d485f1083a09fc192898c8b4f108c20f91a90be2245c06886a306e611cc34b916f0b4e48f448945a781a2245c00f84730d46108c20f91a90be21a5c1ec840b083a41fc901803320721d3c48f873323d633d21b9c423083e489c9d482cf0d450c96136903a855b108c20e8033003e174417e81fa844f037426440d18d62089c192869901a20dca113c2ad0b560c9434c822701a2169c38883d525be2b1a2d3d2030b4e1754304c6090e5229743c88a588e531e5c3ce8a888c132a04542879314a917560138b3a8b4f009ca3496ba86e710741b942ad864a0ab4110865f0b4d16ae1138345055a088400f80332dbd0dce154904711e50c962398469064a17043344325855a08842d38227192a034411383ab23520ab4110866528de175431e847308d2108c016841f0c3e0dcc2fa944507aa589c71f8307064a0d0c97889f514c2107421086e70b56220443d87b1116a0bc405a86091472132e37a84ca8c1302ec38c893c86e70ab4110822701a20f6471f83728b4f00cc00f948c8aaf108c20f868522610fa682283511eb1089e11388fe879704947a54227883a03447fe83cb2406089c1f444d389a62a243cd8a5889a71e843ca8a5c87d3247c3ca8922844f245c3bc8557055a480c1f683cb0baa1824309861707d21e845368a65044e4ebc4fc43e98796247c2ab82ad0796182430b861324060fa415b832d0baa18f4210841f0fca275c5268a4b2f561c1410686df0b2a1ca439f85a7140a21e416f8883102a1ecca5080e909a6139452047e58aae0ab434c82b701a2548c013809f055223ca304d2032896247a2abd203055a0adc1e583e701a2155c304939725de1a1c354464fa8922a043d18a588c1347548cb88f723aa4c4c2ea841d003e00c40718ef7120602ec46d45578baa480c1f6841d20720ab415c83cb003e00c42ab89a523aa18243ca89fb2626465c0718a3f24422502304c27d1391155e3cc89dd13990f2e1e5841d0aae34046584557883a340a1e5c41d206a034490183ed083a3ff21b9c033003e170410042ad86e60ab437587090c1211cc2348423083a007c210802d0062261c9d7892f060e0d244958cb125e2264c5a484c3132a266c071836301763b82156c60906e626442ea9203083a1084156949707c6521c2a08a7306621e8c52891510aae25fc52280ef2282) (q (ReplayFast.packedGroup 6 0x1d8c1b9c64b1dc2051c75b43378a6e050e0a180d1017604e400f803105df03945f180dc855b11c4234841d084214f437784c8833b29dc3d08a5082874ebc068c91b01a20cdc0a183730a1e0b8c37b94268287034443f920281a30cdc05d813906f2050c15680d12406108c20e841f144e27fc38082df05de4bbc51591ef20fe169c36b87490e9a1e748af8a1b033a25d4a4583e51196156c33a8687142e1e2c9cb86b9041e174450e941b0b2a1764831908f110a134445342ef855a289c19b81430b5a509c37986f7143a0bbc30385f928590dce19b80bb0272107400f80310796039437a8d01284d0cde05d82ad240610741ce8a27145e1e44515833706e60ab41ce833713d2289c9018a2f0f2228ac27080bb0272007c018852b01ca154219bd203055a0e745138a2f0f2228ac1e58336873b480c05d83790286107422d839d0f32284c53e8367024e0e8c81a8423083a10843b195290e1a342c53385f914dd0e8e1d185f10a1d0e8e05d841d079630321ced20308b60ab427080bb06f203445068a7306ce049c1ce83a3075e10741b9c421198e0dca1d1c0bb0272108c20e801f084200c4258852b0ec627dc0728a3b017a328a1cec0bb0272034420e801f00621dcc258852b13ee039451d80bd1dc10de605d8139055a0344901841d003e00c489d84e10d62116c39c839d2a4a03942878a3b13ee02f41bc83a3076a3b82358d203055a44ec27080bb0272034400f8031144e288c517879114561ce41ce952513d2039436e85510ee6486c1b087e489c32634976419d93fe04e42388469083a108409280771e963d7440f83bb0a7a1f84774819d10ee24c20a1d20302860ab49da42ff8846108489c82ff2389116e4d2879f0f322a22162d2310a79050e2fb80bb2406107416282ef05c61bdca1383cb066e1e644c68c0d028614ac4a08a3f01723bc219bc2ad24060b8c37b9427145e1e5c50d80bb083a108420f8c0d1d9a050c29585891262285427083370db602e40848a16879703441ce80bb055a480c20e83cb0ee60ec435897a70f3226da1e5c8ff05c61bdca1380310272107400f8799131a284c295836701be1ac47a583cb08b62622358c2e30dee509c20e83b12f4e2732177c0bb02720ab4901801f00620bbc07286f50be214ac35887a3131a2944359c70b0e66049c95346b1883a286c3cb8d011a06508c51745f1817604e400f803101ca1bd4265c41d0842130a177c0bb055a034420e84210a1e27a419586dd0aa21dcc1b088b7116a203417784cb1429154690182ad017616b409c841d0aa228bc3cb8a1b0a56285405e83b51dc20db44a989fe8b5b049c51145518e661c2c211841d08421d8c95386f5142a02f4770836d227227fa287d203083a10843cc86b10a1e14de16580ba8a1f02ec09c920308e211a420e85370aa2143c77083ef06f20d9c76389fb13ce1624505450f883a143c8a891390b5a0f2c4f380bd14050f2e1b383ca8b5b25bc05e89768aa311c423481390a6e108c20e84210ed20ed4287870b22a247143b18127196625fc0928a088a1f28fc05e89fa876b108c20e8421194617c2162c0bb02720ab49018423083a007c2108031144e0b141da852b147612c44fb80e506f202f46518ca10a1d12c690180bb055a289c162852b14760344211841d08420b8c1ce8a0d06ce12c40a1893d0172328c287c7631dc1050e37b82e30846107421094110ec632d40a18ca2896304e400f80310962037a1cec6f70e720e743b744b1858a10745068367075e3d2c092898308b706fc09e8faa875f10741d743b5883a108466380d10ee602ec20e8373075f0ec44ca43738272007c01883728747034405d8139003e00c43b686f706e70394165c41d18190b1609c847108d2107400f8031131a295438587331326049c95386f50dee14dc0728a3b13ee143c05e8ef281770ab40689203084600cc00f842111be0b141d180bb09620b2c1d78531131a1c2c39983b514aa264c0938763254e47ac1b98203047a09fa1dad203055a237c16283a3017612c416583af0a622634399870b0a6617dc283842308420cc43d18a511466049c36d876323d624fc3598718875f17dc019801f25de193c29683af26760804306915f041a246c3cf8a3d13f21b6c2a883ed11590ebe97785f70846107c30c91d722be0ebc440887b0f6222d41da89f717ee2a021dac79f116e27e21d7c3af0f3e28f453285950db616b21d7ca6315021b7c1d742cb896202ec1d182ad01a2480c211841d0596174435c86f325de0ed44fb8a81134a0c9c5fb85a72f56203c8af89df0fee116c99d81ef138a093c50683df06bd116e301845a876b034420e92030596108c2e886f312550b2e25880bb07460b1446f82ad01a2480c019801f0402080c43c88590f46108c20f9227083a14c41da893f14a2293416585f9132240e243cc4b10066007c101820101760e8c16288df01a2480c43c8531076a29544c982cb04fd21e600f84b10066080405d8203055a03449018859a5de0b2c35544b18746266405dc0d10066007c25880bb2e122046211841d0dda185c2e840bb90220e8c16288df01a2480c05d85311f1625a205dc4b107460344211841d0066007c20f93af040202ec376860f0ba2511c53489f51276269c2fb820d064e0dec37180712a3912c69d79203197a0e8c110896b24f6) (ReplayFast.packedGroup 6 0x576a0a1c3450176317499f86ed12c2050c53097db1e36168c78e420b947247f44bf41a98176107cb4041a381e6068c16485e4834703cc0bfd3af133902de05b88fe81e702dc47f920312361e740768033003e009c01895dd24061e740cf819b03820724471892311b605fc07988fa82ff03ac1ec891705be1cbc1ba83cd00ee05fc40e85410f565aeca4886871226083c479419fa3e2071c46f419d87a60ce41c8840a81e70f6490040ed81da247c9e7920281df11cc238831b07a62c1a076d20301de03cc06880ed0176570419b40f394ee1e4c52840ef81da0d14019801f073903b63bc80b70176480c1bc80d1144628540c08427143902de05d920307ce02dc3bc879506f2116c93d80d1030228f42138a64816f02dc48f40d1883a007c210803117c61bbc69580f3067e089a05bd2030846107c3d080b710520344076895b09a6067489997ab0302293435c873f149648e450289a103460da4196820d0bfa111c5f1893700e239044f7833f01b60d2418140ed81a202dc41480bb058a067c0d48557041618041f186872f56548c3c686b90e7e1504a23923901de0f24115899b146e24cc51880ed140508ae21389a314be24e45218a0701db0cb410680ed08720b7c79341a9833e0cdc05d419fa406108c210841f232a1bb43079447030249ec51c89a7127629a430091c5065a1c141068a451412127407682df078a0c1442f843909ad034605b8829240602ec0cf81a9058a08ac068927b0302082a068c0bb08e6107c30085ab2a46034435c94470512183c0c0869085130cdc34182ad084e27644d18a5f1272290c50382b70e0a180c14442ad93aa266c51b89330bf628c450182b70e0a0a2603880ed051108ae05d91950416034435c83b52339082e5338427147d06a690187a1083e134c0ce89d71196290465e9203033a26840d1832d04160adc2fb86130c2e2934525844708722f8cabd893711121fe4115419f9052480c3d0819f033a275c4bd8cbd13420ab40d1c1a3149606060c081a8855b0adc901819d09a6108c21085f70c262934382844717c61bbc49b91c501d601c4502828985be35ca0d1c59f0066007ca0a419f816e20a40d18cbd016e20a416281a3033e09840d4837f01760a242fb8613055a27644d1832d05da4ebc4f842ad8dbe190421382ac858b107421086ef01e61c4426142ad93aa266c51b82b5065a082c2ca87f2851320a405d801f004e107c8cb807f1bd906a68ca9366834720a490184230842258493d89db12fe03cc30083c71472291438381a914c2465437689a7288e4714196820b056e24ec50481a305be0da43ad91cc8353109c05d419f816e20a405d841d0066007c21080270062067c388894b03021524213872912a9067e41480f3017623b448184271222060632d881081e71074210852d0e5103be4be842712ed02de901879f07ce007c0188139070202dc05a832f25de193c22d80ef01ba24f49e480df05fe06a450683c501e6260c1f2855b29220ab2079c41d084204940af8507098503be901832f0c9e116c1f392ef016a0e043cf841f01e6260c0cf834707920364b0289f7058a291c16e83271062283438380ef1016203439f8a0b102a1f8c41697ab0a8206041f98289272d0d1e0cf80b5070204e400f803101ca28ec17f8513141a0f14092815e865f04e400f8031065e2f8c9d780e4865f04e400f80312f590ab68af82ad0e0a480c327845b07ce4bbc05a83810f3e108c2108507097e471450682df078a0b1406c893d065e06a40af8125130653fc95e8687148e4e5c076820f0fa10b1605a83810272007c01889f701ba0c9c418880b103632644c180f387ca06fc07942ad8e0a480c22d864f07ce4bbc3cf841d0842130c8d086fd29265eac4fb8a47272e0b741938831078e083c405881501de260c068c3e5227d02de09c92030f3e02ec2388469083e02dc15680d10a7a28ec258851307950346901879f01a20d1c16289f6868f480c327845b07ce4bbc1c0879f08461074210841f05ba0c9c418880b09a24de4b028a4709921c1c35c97ab272e0f1c1d1933b23ae0d1c8af83af041e2052268d2030f3e193c22d841d084206a42649493148e03b445244b18272480c327845b0e160f9c977812707021e7c05d847108d2107c29e8a3b0a263c0477287d519ca3c7410f8edd249a1ecc71744478176480c0ce8a330c2e109c52543b58176465430e833794c2109c51c42ad816e04e415680bb083e0cdc1da83cb9e02111c78d43b58176107c0a48eb9088e3b0219bc0b702720ab4068841f066e5f6c2898149147228fc3098601146e3ae421c8a30866f04e41568f0e816f02dc9d78828858b04e42388469083a108416240b7870204e4901879f07ce11c42348423083a108420f83370a7614f415692ef08b627dc16e8327016e4de4b028a4709921c1c35c97ab272e0f1c1d1933b23ae0d1c8af820f0a5e0ebe07480ef023a06fc4c143a3878e1c1c19382dd04160adc5fb880b101a205441680e901de0fcc4c1819b07ca2f5a19bd2030066007c19b80d102860b2c1a5839d997a5b7a19bc79f083a27dc05e84c514750b2e75e89eb016e24ca0a1ca39017a27d2068c41d098902ee0688337017604e40a182ad05950de62698a2f14561e4c50d4337866e03440a18709017604e423884690846107421092b5060e))) (q (ReplayFast.packedGroup 6 0x7c4674511803e45da287c01f287513ce00f8d6a89d3007c6484459803e1162270c01f1041136600f965a89af007c9db44d3803e1a2a268c01f24d9133600f87348997007ca4144c9803e50f2261c01f099912c600f913688f7007c23d41ed803e07b201ac01f0069035e00f8049048601fc2e3958501ae076c0ee85f50d4e188224ec01f0092171c12191552be656148b4802127ea036419e8c7888e714a443a4471909a562a173c643111a08da141c56105cd057e3fe89352d5e04a4a1b942f297e142c141815e88d345a4ace445b9fd63f92223c27d2ac910e6140825a884f08eca0382790d3e1704a3582d515464582211cd6125f910863ef884a826f0a1409b4257a85625e45ee413786a213d40be93cb0f8a1f643fe8137001e095a20fc2370ea215f4431441d8e860d721f9c4612d090f8e2549590879b007c942847d010a10c421785bb18e614a468d43cb84f2319a1e3c70d2e2d028e2e380a2876b502c77143af888a3ee21d4c44d1f910e8e3a6857d2526126a1cec1ff03fa077437e86d28427084c3089162872732fc6ea43878c664ecc35d4383894a129c9f7896686f31be4969436d89de4a021a4d339109903163ca87991689030e062800301850d1e981817e866f2c245898797161d0cd61c3838315d50cbe1b7836d155908765868aa906da2c0210bc01f042e087401a432993664644a7642e7803e2f7ca40878a85bb53b48b189b2858704f4113d39d22f1083692c8ccd1e6102de1bd80b681df054413a808c81d7084434840bb861e0c6c20540b78dc62fdc464875680675d6469240318c5e5d32016c02d08921114700402d9bea114c8544027856a4894895401f922e007c077801f004e02ea00fc337003d009e075803324060b9c48b80b70de600b200fd203003e00c447f8027121900c605b86eb00622432019c01f11fd00c600f88ff016e1e6c48b802d8d66248a013c7a31235007e1618335003e0ce420582c3016e007c19c82dd12460cd410689031abe0cbc11388df08e2108420f831907ae5b4c0e688e309d214ac1948906803f0cd405b820d12061bd411388df058611a400f8473084600cc0168027006223dc265852b2bba0d1c18d831107a64bc447d827f06da3fdc4764347866a02dc10689030dea0b0c901840b060e0d14a13891b0f2e248a19ac0b7041a240c37a801f084610740198361074e0eac47b84cb0ed62674101891b0ba217dc456432f816e083448186f50586108c20e8421081e0cbc19a841106361b4c3b191a0866b0eac1d383412c1d0cbe161830706221042161c2b1016e02ec5da832f0dea509c4918335016e480c3cb82c2866b0cd44864337816e107421084d8866b02dc20e842109b20cbe1068902844f02dc106841d0842240c37a85330985083619780b7041a089c48b8675016e1ccc38582210846108409386830da6244c37986eb0dee48f4488891b11ee21f4b5288b6841b248c10689168587325448d420d895a0cdc48680bb065e02dc211841d01de246c19a83470de6195c2e885f70c1a244c161820d116622ec44187f70452112403885dd11b619dc1a181c9158e23ca1a3c4ad068d03be07780ba866f02ec9018797123603bc48b432f895a239c1978917016e0b3c19b834781d602ea197c8e7016e108c20f8917024e475c90c93f92406246c1a3832f284d0d1e491915b0f2e487c2ea890c866f186432b86a2865f02dc37b86f30066007c8d183ab04050cb628488168653152c2a34305861a0c7412642ff8872429a05bc0b7123d06362de818c841709d410541a3862a068a177c13d225d0bb6a038d5a85bf098cb7042dd87b22f52165c70b0e790b261bf8c1881e700fc07942c58b6a4ec2078c0f117410b0e36d895c854311fc9c34231854208c2156c06b2b910aae1fa8ff085131bac62e422b894a157a113c3d9055502de3a380b6841f00fc279418d8d3e0632105c03f2e09081e01f96dc8353019492d41a3861a5c720cfc1471bfd060601d955282ff1224bb04073833601ca079c2752e1503b60aa965e81735bbc99240b7922e02dc05c80ed08e21084013841f01e60d0416787150586476c20883d713120294b6982508287181430d807116f503ce05d801f004e107c03e968081df0604075c911084e240a068c17d1e6102e605b80f308e211a41a280ef01a2071c29e814301d605fc05c40eb81da248a05cc3fd06c2071c01880d1039207041a28709004e18040818323040e480447d93af0062007c06f80eb12de24b44a689eb024a02e476740eb85be00c400f80df03460b2c0d48513126625dc518832901d63b7c1e6819e83533afc09288e283470b7c4aa8943124e255c1e6832901d622a40cfc70722c9050e0e38031003e072406f856f01ce067a077c0f301da11c4210841f02860c6418883d907ae0f4c07783fd14ba284c4c485690de213a44fd8a4906de5afa0a1c0f3068a050c0bfc6bf1e75050e0d180f3068a102c00f8031028605fc1d48e3f05de0ea40798609006206040d480bb0066007c01391f10416152421389548417107c288864b1e02111478341a988e211a40b2853a82ff03cc0bf83a5133905fe07981a302fe4ebc1df417f833a26720a1c0f302fe068c0798345081611c42348393075238fc29d85ed0c12050c0d4820f14a227d4504820b12c1083e384801f004e) (q (ReplayFast.packedGroup 6 0x90c2e0860d088a40d40a38eb2909717d441693d7101d1bc637885aa905b4c3c2fa85ab101e090c2e0860d088a20b44259078905b11147fe86f180de121420b85fd8c5e0994143808d0f7e1edc3dc88070b861eb440b884f0576573415e96710cfe529cabc8f370f36150e2a18b8b0fe117d62d5882d0bea4c3c32585fc8beb10dc2d58675105a17d4378844528b6112c77b45fd8cea112c2fe482da61e21ec2228ffd089641f4132944d0f6e1f0c416487b888a3bc2416c5ab086e466c41646f1a61e1bc42228c0c8de316ac33a844b0de24c3c2fec4370bea501c2fe887b088a00fc04487b70f864d048ab45f584f2501c11d80470b821a7c665940503fe2a8c45f920b03ba0b4c2fa82af0c3e0c2479d487b888a3bda378d30f0b56112c21b887b03ea111443f803f01121edc3dc884f0de222b48db8bf4915b1f0c2d58417115a504ca159001278e3952456c5ab233622a68db8e6e8de3400c843881d2b161bc473a487f886e21ec0fa8445082e3b54779862f273e11c471393c71de921ee43d8ff50f72213c01f8347088a21fa444cff50f72213cb0e487fac3a423243dc485088a3b54779881184ca51022d5c4370b562044222887b10fe222483f88a784764c1425e81f5101605448264889847610dc441d72f102521fe43d864b0b56204478a481f903e422243dc5ab102221ec886480b84ee202a43dc8830b56204443d887e910716ac21b8883111207d4452c23b2e492226441887f0b5631ec408823b056201bc33b85c70bbe5e1434e922f075e5614826846d1e9a43e4256934904d201649c1808d22021edc3c087c328ee1a4a441c87f0b56204421b888303ea092433b488390fe16ac408823b056201bc242819b1106171c34e922f0c4e56142359421095a3d3478a90f900b24e0c01f910127ba05cc9f848838b562044242844b22325dec791487f8b5617c4408d30f1021204eb9281f49023567c40745fda80e17f22d5c5ab261e409443f88130b564c3c40897971106222482681471f09222625e9797086e59f408881f5027a229a441c059090a112c4528f22902321fc2d5930f008e22247a982fb110620440a488a788963e5a444c87f102601642d5930f090a222478e88a5807e5654446d14d2aed22260ac8f1490ff16ac987887f204922162e38243256e183a441c5c7048622069fa807c90ff4e7c409c8130b5621f6987910c90f75e5c33b48639c6632bc14848138b564c3c431881290f30bec43bd3f522a9218e2e38243075e31ec02395d71d39204e2d5930f0ced130640981592e35127692f84c109724f0423f85cd0939217e0b08cd105f60444b604859975e2e522d5c44520fe11142d5880f18f63ff442c80590b82090c242885f04ca4e7caca87c50f72513477d860d207a051c7b2485f8b82120412186990c6219a45b093af125e35b242cc4372102090c2e083af2756394a418c40f162d16ae21b85ab2a35207e0a48f628b5711147fe880f0b82111412188310b56422c9cf815d02b2216481e45ab8bee20a42d5881f206921663068efa909705740a48f4a906310dc416d1b71ca520a6121869916c24ebcbc94821807e55da40fc15d273d20760ac939e9023112c88c480f8896111483e480d897e50321dac29f0d3a08c411e8d8308020fec1e383b4901756740b382fb00391fe602783cc8fef00ac00881fa8fe71dac0b3827d05f60efc1e083d306bd1f9613e97008fc71a6c31894fb01711f8625b816325311f7e942804f2a725ac4a30453789de5b32041d16b004a14dc04147d1896a497a3d9c01b2a69184631a86108f63080c18297bc842f085c6bb47ab9c1a1de6a038e9e8ed318c4b1a90508eb705cc3abc4ef09f11cf62c58b2c8e6b452c8e3472f84da574a394c7b72ba51c662be86d48e0b1a743824715a7be3e0a388c2b10e1b01bc7a64707aec2386a124c69d05622eec12480492cce2ce2382c29f078e4eb2380c57f21ed14fe29f961688e3481c23846f993fa3972379c44d1b911bc69e3908e80bb016c02e46e58f721ff437246ef8afe054cb09405d9aea0172371c6fd098d1b769e68485082e3a5c74e832d1a111afe0bb836c8d770524297432d8c5a0cb48de46b38aee1b52358c5830da91a8e0ae92a48d1715c4242958e8a1312142d744b384ce0164316848526b612cc9c985091c6d19de22591068c9f13b42b888632b15190e27d9287258519062bf81f4827f05d41a8813f025d187608896cf27f5186eb6a94428c2f15c474c461388d61e140c5856c84974f1412592ea8c23140c23d460fa79a09fca1a460d84fa56ba304c3e52889180e2228ffc8c03140c31c847a8bfb111473a45fb888a39ba2fcc69f11aa2a8c0ee978a8be3111483f45ed810a016c06b45e58b0644422eec579220517661f5902907de3fc22eac79516851746190831b03225b4228ec4ad0a3916b614394328b0305542c045aba0f24f3487b43eb87d640fa2d3d4fb22ea11ea2cad2d12869157ea74808c83eb07d47e44557ab520af22a4c69b0a91154623e827924be173425a94630ce21d7c1ce454984f61d84a444537849201242e381ff2b0a080413b8d5e8a5f15f4b09449d84fa24a433843af8e1a1c2431143a982ba057a0fac3af0752112c6dc849d1fad007e00f81f48a5b007c8f14521803e1482294c01f26d9040600f81008a27) (ReplayFast.packedGroup 6 0x186a12bc4cd0ee1094e25480b2844f0c1c189824d2c89057e288852d21e9030e18b916324290166226805881471f4466140838c6209f46d440598186020c0af8e05014617d4061808304a60ac402c844b044e5e1415582571c19112e02c80830bea121420b85f90f7e1edc3dc8893109e175c196958e844f016405185f50896020c4fe8e1c80b3094c2fa80c300b2089cbc286cf07e9016604180c302be089c2e38a7f04a61a7411e86272842028c02c85f5090a105c6cb868b297a563c3168e070f6e15bca704253814617d404184b30de5028e04180c302be17d4242841708d2381405182272f0a3754b428da68147020c061815f1c0a028c2fa86f304a63832234c0830186057c70280830bea11a42fc87bf0f6e1ee4449884f0106030c0af80a30bea121420b85c50f55175e2e28d9c88d3030c041815f014617d4242841708d21ee442785fc8b8b0cb4abc4469810617d42eb8d9d1b1e094e316927308d1057ebcb94f2814717d4061804f0106121421b80a31c0a057c1588bbb044e171c2ef823d0d3a5e142188a7f2cce37546c2846d26924eb414f82530c5a1a4c0fa884f260217ea0afc0831c0a028c041848502be0ea642795971c1d089e04194f282bf02d42fa8083090a105c3dc86f32ad209cc1138801000a057c04640a381060ea406185c5014653ca2fdc7810e0d0ea62fd8417090a020c2fa83a9109e381420b84850bea17f63df88930f6e0cb424d45fb8bea020c2fcc5d71b2d0ea63dc826d0e5a175c04680051b1e36649e883a88beb030c98780831c15175e01f872c8b8b020c6c245b58b9e4b22129c7b90106121420b84370e5e07d4a299647286d04d63ec87b9029213bca2a8d5d011a094c00181348a8b369c0a485448b2b09dc11e92aa88d309cc2258485082e1b942fe8287100a213c44c93090fa60aecae682bd2af2175c11481ab0f361fd4a4a422784e61ee4046944d01de0dd20d7c2cb0ad5030ebbb8083844e06bc04180c2835f06bc11380c3086e11a4b8381f488d311142ca936908d116ae13694408b2b066c0d7822701860ac45dd8445047609dcb8182fb0b6a1714abf84690272054cb888f81021a29c45e08d030a131d8c369832306aa0efa0d7c2270186020c28480c310f606bc0ab83f4835f21ec21b85ab03ea14242229083007e02243df88930186089c1588bbb0b2a111402383f51a0606bc59c90808b5721ec2d5803f27be11147ad45ab844e030c04185aa8a13089c061823b04ee14242fa84450c963bc22fac0c304ee089c222823b086e17d40fa85ed050214242d591570f8a1ee4af48ef08beb030c13b8227047611a4284c5c7157911a62ca8445090a09b436e4227818608ec21b880f044e1424234844b0bea07d49828731209517d60a981512386414a234c509018608ec13b84688a1317e40618595090a10dc284844b04da18b42fa81f50bda0a04463803f1e2517d62258227029a3c4a2f6c23b24e914260618227280e112c3258e30844f030c11d84370bda204c2f6844b088a121411394410be9089e113844b0b2a18f482c42278a1217b4061823b0b2a10dc13b959d004a4ccc0fa844b04da089c7c145ed8bda17e622585950c5a412c789820b221517b628485ed018608ec93a82810896455c3e28f130f7257a22f6c509089617e2284c0c3056217ea061c0c30bda14242e395850486180c30793f501b257ca301c5c7048621e22fdc06f0c0516862c68aa48a1319dc28485950c7a17c412180470186168408885fb00fe171c968968f1ad917ee12192eb0bf51bc617d816129e9168628485f10de2171c12183af2f2e12142ca8273086e07d4a208037008e168474b46f1886e07d4378813d086e3aca378c43703ea16541398445090a1b76b2e808c8be317c422280c3089617d687b91c320f917c62ca80c3090a16bc21b84850b2a09cca2081f50896587c74d40c38bda030c2fa85f12f2e1b740ac901e8dbb3b6c2fac0c30bda165424285f12f2e17d40ac91b70b5e3a5a2fac5090bea17c6061864b0be10dd613987b9011600143fe89352d5e52fc1ba815e8be3112c78940c38bda1b742e39585095a090c2ca95ef0be24554af987bb27ea04143e682eb018517c62f88eda8dbb17c433bc44b2045180e2258e088be34e7c2f845f9886e07d4789803f0e2917c62ca8273011a1efc44987b70bda17c48db85f5007e5e5c36e45f5a36e38b22f8c595090a09cc22584371e2617c42fa88c51d3635546ac859f052251d488445f59d36016ca3490f70d1643fa2f8c273011a1ee4427849b03ea1c04139808d0f7e224cb4688c48bdb11147fe85ab0a1314242ca45ab888a22a44074595886e17d42f8823b0bf217b42ca88a7110516562f685f90be208ec15885f50b5601bc33b97851e9a1654130947d011916562e385948bf317b433b85f12f2e17d42d5871121f23c54a3e94bc8be319dc06b97970bdb17d42f840d78bea16ac33a84370bf219dc12185c7245e11bc30185ed01ae4b449fa826105f63d4c04687b70f8640948cd8e9c8c0719dc2fa85ab103e1bc48db860323361b943e2481f8bea409233bc5f50ced180e71981591d4d17e62fa85ab00de121420b8445200a207c2fe45f58bea09e411d85ab0cea10dc30185c10bf1180e987880e8beb212c2fa882d27ae180a425c5f5105a4f5c21b86f11096)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ee07388fa91ff09e449f48fb84f22f2c49d48358c120b3413c80fd11c64114318869b29f60ac45dd866b295607f442b816f2e962dac90f944511da521a304c2cd0fc609e447186310d3653ec1588bbb27b249ac025892b126e18242e5893301c623ec11c974b120e4fa40968941129a250c39981bb106a232247dc04b01c60ac45dd81fb05b60b5401284070372252a304c2cd27b209e4318869b29f60ac45dd892b0cd65954a5581fd045a5d2c95992f70dea18244a142cd82da23ec16682790d36253c47f866a929f2d64905955a92470d0c03c42cd91be238c82286310d3653ec1588bbb04f224ac49188fb05ee3cbc5e593e909c204b44a7894706ca0b344a848fb91c6411479788fa92ab11bc48f4953802213824a6c379087d252eb158943ac96040a4a0d62d087d24fe331909d23f2133449ec02b03f524ee60f8b7516ce2da249cc101087d24de02582b1177624ac06e89338bd64aca476c4df087d238e47688e292631bd4b25492998a231343cc8c34924f1a6c14e91df2889240e5b18c711771238e1588bbb04f24f6434d926b11be2f2c49389290b96240c471804700c208ec262893103f65c9c9f649318c6253ec017802b0b4e11ac33196a72d65238e494892702da35849ec869b11fe23ec465c8cb11c5240e49489272b62064c2cf816d1ac24f6434d88ff152a23ec71a904902f2240a494c9272b62237c318869b29f60ac45dd827928f224a4498893304725d2c26f81a30ada1a3420682d6926709e434d96590cd524c646f82b11776449c0c8831d0c1124a60c9816d1ac2220c2c6825116ad249e46f816d1ac218c434d94fb05622eec13c93d9124e24ac494492d92be1382495c04b004600bc056974b03f60bdc191962b264124a61588bbb11ba247c48382f705b60d0ca7a492791be05b4491c6310d3653ec1588bbb04f24f649c4965508de247c056974e923f012c7d8891a91bf09e446f491b86464fa4ac1843e91e7241c16d42c991e62fa41648c2506d630ba48bd64b087d244e5c687b69223387c2299098921b07c4335490784724fa425848ed8fc623b2481ce691cc64f4c71248ff84f2172c0f891ed05b523ee13c8a9911be2a741c2836b155a215c54f48e78d360a7447348f7aaa2566495148f387ce5eec5f448eda7b2598a473d44507b20b4a471cdd108a2376246fc69b053a51141ec82d68c1318c434d94fb11b60a7430448dbac16233e9f4843e88b7445c22d48cb88a6115c81c48c9acca41da45dc791079d22de3b386d2916b361c70a81371b5922ce0c587850ad522b63d0836920a122a63c8937c914f2b3422984572f89220e9348571156522063428cda90ff171418e84e3156d21ee2bf96aa90f32b6c56e836315bd1dc634287708d2311fc348866890971b4c26d843e9063333c737482d8ac6110a414cc87013d208e11092ea8a9b15c42a646778afe19da40fd407201520762bf8e9690271764550413f8f5a452409f47f5a9de59bc831438ba08a39b41f48ffb20ee41b47ac828507151fa686f90f122f6439a3ecd29d20691eae7a4902f0292555ca5d47718456110a3b1c57721611cc618684e28e5f15c427692c72b151c5680781b51dad1c1e09a884e8e0305bc07388dc8de7121c2458e828dbb0a741ff82d68d175ea4152438b84c6052c1c584f71045180e7fd85fb1e8117f636480b28bf7010412d45f98a520c8a291d30b016200d2259c27d2c190d7626691e085431e645de40ed81da1a6c301823d19964ebc5b040d182f20342076c059054203b436e835d1d1612cc02c868a8967016431885cd27ae1f9482287011e09112632581471d750d761ae82a100b213642fe435d854203b436e85f906ba016431884b30e0e17349eb87e52cd24e7a1aec5f90dba0a84076848100b218c4042805b0a22132c27f804709b21124822878906ba11a420785fb279a497c69385910a4614945ca8b9b170e2e643ce8f7c8bf73edc8378f5920ee15ec3f445f98bf210dcb3745f9854203b402c86310d3217043f2846910611126240851109fe13f4318876b04fa1f9433795910bf617e2150c0591bf6112415086f328b61c1a388cca9194e1b4a150c507054252bc30185c125aa1c1a348c7112689134613e86f1005e4f8a076c0592026180c379869101da0164259939f02ba170482282430c19092e0c592ac81db180c9e6805920d6180c34886f304ca0114042805b09a21a6431894fb0496016402091530f7a1fb47e585c1048618348228715014a05cc07690da8e2b1834822828104b63dc2388c4cd26911c060ab939e8d23016486882a180b2404c34886030e02207402c8ed91dde0a849e682611b2a4e9c947470180b2404c926869180b21a44745860300b2021434c86310e0241aa383c05920d51a46a57860300b24f3483586910c064f4c2cf86990486011c4148b61066622022d3c6010b4d1c069d98cf118fe497a379c05921a1095e23f863126ee095c33846dd80b2404a348c0591e091a2e926906a8cef054cae987bf0f7a201c3f6860f87e20af49a781b28c07016486a930f29f117f669b82908bf71a1c8c945f9861e1c246a7950b158e09945f845f597e20ae462297a5188d020e041937524bd175e79c847a8b8b5ecc34844b380b23a2a234d0450bb24ae47d0444b83ba012c04281a91bee080428980cb019e) (ReplayFast.packedGroup 6 0x49c033949d0d0a2fec22180e1257a074a211c02f2af90b360b682cd23aa03f42078d61106a2a840f585d9084609947d146e7987636cc6298795186d0bc63879636859b03f416683090e4e05b42c9840f016a35845538a9d15422a9455583270dce0bc43d1871a916b1e0c8d288a791024142166c63101fa1fa4166816d11c51fa67c89234859b0b348ea80fd0fd21f9c0b68835881e35845508aa7152e2aac2ec86071f4e3ecc1f68fec8fd303f40b6840f179635845508a9f0bb211a479883510fd10b3607e82cd0fce05b441a4881848a2c7241ac40f179635845508a9d153e11a41b187e9881e358455085d91b6a115c7d9477191025272166c04b01fa031c0fe820127ea198432f802f0056076c166816d06120c6449342cda7de03f409386310ee248d407e840f261e05b45e58783059a41123b8c09f0ee25272348ca2106c627ca264d29f02d9031e06395f10991180e301836b2a61180e57d8377160913ce64e8290843308646138c30843308641bd836f1855086660d8369184103364418b2c818f031c07e80cd0fce086406d925f1069086607e80cd0c621f9c18483d529f6012c935820100561a4439386dc819b03f41ea80c70c6253ec30180cd06020bdc06593e90432477410d8ba50d250866334866b08de007a066c0fd07aa254c31894fb0096132449988a7019a25cc10c9536819b18c407e804b07aa229c06384c91796254ca7d89330c0613cc06688cd054a51143f493810f020c8c67988b50d021b7245ac1c7120d1fa64668bcb123e25043f448a78616076c07582008fd32f2c191868103fa0984453904529da1fa2453c8cb29da1eac45a88a700e2114c61c8a9092830c1436e491f838e521c48344f3809613245e580fd07aa18c4a7d89330336180c31e80e32a6e4bdc011802901d60d041858681174a511448f866709e6521a48fcb0d167e2d041fb8b168c0703f41ea80c70c6253ec30182f727d205b448f843f2c1633042b1821a923f02849c6460381fa0f5431894fb099224cc30143d586260f52301c0fd12a6247c301962d156e0862301c91f0992031c0dc8bcb01fa18c430181891282256e10d82a50d2525064a9878119e6241e3c188db91964112301c0c7123e033407e8953099206e40dd8bcb0c6253ec93588db060a03ac0cc949f23ea019c14081ed0cd6241c4a090450c06411413788789283255c5738941162d255e82490510aee4d5a4a0c37706ca3072483c68d120e127c22148db809618c4a7d8201069a076c46d491f81fa1324025863101c654dc01180ad015e03ac185891f054a06649669444923f557c27195448fd31fa4838478395fa2c441b4837b15f513260b680c687ab0c1c1268cb6843325cc9fa8940818f18c4a7d926b09920b8c180891f07c2086405780c70da61e0c34983d50396182249fc3f920050866264863104320184025892d0c12044403f47aba05a400c3d58e60925b07840f5803508de19b210cc91f0c620f8426482f706020b8ca7d80fd24d6182449f8219015e031c36981cb125a3484334493f8c6211fc92f86691abe24b210cc4c90c62247c1f0830101fa18243f3895b0432255c0e54219863218c4a7d8219127d256e4ad8915003d256e17b83010c6219ac496895797921b72496c1cb23ba24b248fc4c905c603f44a9891e92ab4b6c82249538c6253ec935847f24be1a4433484b9120e25366778692923f132417b82e30c6253ec48f80ad129717ac191491f89920b8c17b863129f64fa4025891f122a00d248fc2e305ee18c4a7d802b123d03ae18280eb049924ae01a8d6111b9132631880fd09920c4418483e1125625344a58608929f2a741978a9e929b012c3f3894c899318c4a7d80fd11c61324634892a899318c4a7d8609129e066c2649045009649ac31e8cd712663c7ca7a80e125b6008c01780af12822f2c101889711fe199c37a84cd0da5253e31894fb00965a5c10089332d81238e9d1894f045e08fcb498dbb00c2012c471494f80965a5c100802f03b60374b4493ea929b4fd4100801d12821b72264c63101fa18f463d892b09920c241f086092cc6252e08881cb1287589c49fc3d9288924de828890d11fd24b6b13869287c30f941f08692924f012c1268201005e515a264c0fd0c7a31ec495863129f6012c49384c9040524ae31894fb009649ac23f925f245e1a4433484b900563c7c4838201043646ba493c6090c7a31ec31894fb009624cca7a80e1004600bc10088970396074c95e843e81d744f4075490d82ba051c7c949078dea473a47fcb9117062e045c283f716fd238e0569583021a588c08146099ac22aa2264c02f03b60b36025891b2d12598a07ec69b04f203f426482cd11ce249c48644c982de238c822860901fa0ccc9ec869b0992167c0f88b371e1123ee8728f0d27a641da304c15d02ae3c1a264c33305d6411413c866b0e8e2d640738239120641c47bb8041032d0b3607e82cd0fc618c434d94fb05622eec13c892b05ee4fa4304895305622eec318869b29f60bdc9f493d904f24e2423784c903c220d68ea86dda9da1c5a304c2b1177618c434d94fb01fa0bdc9f482791256238c82292db125a0ac45dd86310d3653ec17b827912564f644aa938881fb0b3434d82790dba0b344718609106a05bc13c80fd208a1a6c47d885711fe2dac90f920f2889)) (q (ReplayFast.packedGroup 6 0x2a620e6c06706ae027a0ded05102e32d0459f879f162d020e07e801d0e02020c0b881cd232e0d741ad92c5037a2ad496c83d907a6108a1adc01d02de00741ad81fd066613021adc1cd01fa00740418171033618f433080e7232e23742b0841d27dd0736041801d07d2073432f946c839b00740b781cc868b046448341cd87d203f400e808302e20d140e68701033a07f433093ef083a154c8d38422833b0ccc19c819d08160f64211434581fa007404183d708160ce41a281fd27ea47fc33093ef06b60d4c2114555a0a2167403a432f954a2a7c54e832f0b39108e073888087d300740b7801d01060fa4380835c87d303f400e808302e2074c0e5842306660fa4260c0e708772a8454b8aa7155a2aac54c879f0b510fa600e83e90105108e07e801d010605c40e981cb03fa0fa6073866111ba4fbc2aa858a82e3103c762817115422a5c55388dd0bb20fa41ae8aad06f62a741998aab0f3e181c7f6435d8cbe19741ae81fc87d33fc46da82251f65020e00e816f010600748cb94ed09822aa2041c01d02de0fa400e91a70876482c0fe866729da130421188dd01050fa600e816f01fa00741f4863103a6072c3ae915104361a4c2c5955f24651d7600e843a8e27039c554443b8c6219a423f843a8ad728b421f45038c0621e222acc2d18460dbc620443b81ce108e38b8ae117650fa676281711551020e266808287cb18f46348454866f05747ff42cd808221a20f2c019005607fa0dccd2f0069050e8a7808a818f0f84b3c4095866e4112035d139012a2f2a00ec0fd0096031c09382cd003a0c0417b91d500d61c8c0858d5f022217ac68692b3049a050c32f865d23c207fc01584cc8287066c93586310c7a050c0e783e507ba031406e890d0ac1050e2c593ff0f0a1b4c06281db2052414448683db15362a8415b8a9680d7031c00e806b0cba478400884cc819746ac4749229036d01ae063801d23aa0bdc18082cd024e012c07e926b0c6201ac09c80cb0a06050c0f287132c363ec412692d103fe1fa421f81d528e20fa40dc840b07b24ab43ae842287d31fa4a3881d107d233041f288e283cb012c00e806b0196140c0a180db24be0b3406391d505ee049c07e86310fd207949f497a9120206e41ec8697087604642b58907971201d4882490183a20f94286c0c510b507960f581e523aa007caee890f11ca2464480891d0c0e4844286450380c201e40f081eb0e2600d20a1c06b059a071c0dd801d01b6032c06391d505ee0c040cd8127016a03f493586310b164ffc9c085eb1a1a093419186d30f0a076c28187af018a0f6caa481b70cc22a345748ac915ca050c56c48e38846031658e80c516362c62211d029036e108c5748ac90c0e2b923d7c8e11232240446c92290f5d01ae00e82f706020b3406380fd0ffe01ac03088e30b1501ae07e80c7059a007417b87ff00d6162a3ffc1cd228e074a035c2f70602049c025926b0c62238c011802100d6037c12692d10fd219849f786010ffd238e093926b0c620bc41f488a985e2049c0e58263033a076c369454b968e2b0c2a58b26914f2b5456b8ad291032a5c5538a9f15562ab455786071151158654f8aab155a0fdc550438b80c20e2a1f4c357031606140ed83230da6136c55b438b8d064634221433799da412a131c4db0a02110c341856c84af1b2427141b7a052098c82840b793da02dc52b40dda08a41445c986e6803b0b34af882cd01fa007406e87e7036e070ca9b9313009603f406e87e7040200ac06381fd0cc24fbc166801d036e070ca9b84a10c620f6492581b924d61fa432f841d0632049c07685610a064d2442d83372cc659941f441b781fa03743f380c7059a18c402587e9003a08040fe86610cbe00ac9f7841d0f060e2c0db80d303a20f9498981be836f411492f88ca81bb0b3431880fd00961fa40638127179603740db91ab126607441c594ab04064bdc0158257087e24c4483438b824e197c3c1904524d618c4465925f2692162c0edc5032d4d06de06e82cd003a012c31880fd0fd2031c093926b01da07f410093f50cc2197c017802b03b64fbc9599537094223340db924b08160c341a283530ac218049a496632cca0e2a42dd66321b515862b0875d971201d22b0c4e3171204645928b2f15fe216c54944239d5e3e6c9be911b0eba447a1a9c68306a6110a0dbc1d126260d3419193810b150376166801d1796031c07e81bb037206dc06e83050846066465e804b0ac252ac10192f7005620d40df865d099a33ca41ac6831059158631886610cbe06fc3c1856120a22894aa444238ee2031a0dfc783114d03760db81b90376012c5e581fd040254dc330865f00564fbc3c1905105064c4c440401d8c6203f402587e9018e049c93581bf08460c643f381fd0402198432f802f0056007406e93ef0942576420e883507b22ad447186012692247c493966312a9249e5778aac923f4144486894e91c7138c5c481190a8e2a9241ac7830e370e4c8224423837e18c407e804b0fd20b340638127084608048d589330395108e025802f03b657aa0dfc2cd018e012c07e84230fce0f941ee83d7031607f4100865f005e00743c180dd208a06fcaec89568847588c31880fd00961fa416680c7024e2f2c21182030402198432f91ab197a588c0cd863d126e1c6c0cc898127de15842aa88808e37) (q (ReplayFast.packedGroup 6 0x1294108801d08d6006c12280eb032210441eb92ac83230d0425940eb848a006c00e84a507ca0844944846b04fa03ac32e81910cce1f9c956860d07ba05ac1de4191861a0c2417994ab08821a14341949d0322228a075c4a5048a007413e801b07ca0844944846b24d618c433587670ec21b4c26d856707c20d0c075860d0c350d0e1089289003a0f9400d827d0cd61d9c93587610da6136c1a14245803a09f400d850507ca0844944847f08d612ac125866708060912333d3e90cce159c41a85648ccf137c4a5424584fa12cc1798681295620d4122885a8a0b47548d281fc8957007400d83e504224a24235827d24d619ac3b387610da6136c55b856711660614191834385e652ac21f401b803a12941f28211251211fc235846f04fa18c42e586590cc6141433382c7037a0d0c55b85670aca17e43c0801b2b2212ac2628917004a567230dc7d502d62aa21a1c631003a0f9416385cb0422137cb2584db2b2217ac0ed91d1072a0d0c30d8bc68ccf198c32c801d07ca0844944847f08d611bc13e86310cce2adc2b3856507c21e04a3f85f985e607a40fc85f88ccf18c426d959103b61cfc8c7861398c2216a282c01d094a0f94108928908d6130c3c287812b22136c55b8567030a0c8c201801d042212941f284c30f0a4a243c0959109b62adc2358567030a0c8c179866304fa51fa261c65908d618c410d88a30d26514491942278c26233a108c4a5044e007413e84c30c620f941b786710ec20e9c8d881fd068208421e7cb33165e2b8c5848b3100ea1b5c1e79028894b4f6409042278b16130c333801d04fa18c411385050cda19c40938761094a1b0e318827d0ce2552400c802b19a2080c2d483b311b9161622d85851fa1141611385cd10b5089e333801d04fa130c31882270cda19c409387670ec217d43ae93ef094b141436184a510250916972824526ae1e8c5a34813887e52ac03492d105e61f9c928475d803200ac77381ff0fce521a391c57b0ae63f32254d48712b5089e2e68667003a09f426185eb1a1a1c8c3b0909d0cae089cac8875d27de12a425284a12a8a10fc012837105f650fcace475d812647ea391c01d04fa130ca44872305f60ee450594cd01891c8e261801d04fa52243b885cd06e11c4e00c802b226a2892333c58b0ccd1c062c18feb0aee3f72333d3d910b6199c1588bbb0c621a6ca7d84c3271200742a4959123f64fbc25486310d3653ec1588bbb04fa237c479466789864e24304c5cb0e3d181e968843e8beb47548ce81fc8bab2e2459645a992c615863258ec28aa72e9c5af8b9516de2eac2d48bac89bb2fc43738af9099a17d415c8db30f3a3122182c4cf245908463f38305049a44f41088696899b13342b9857d202d13368158577202913265688ae705662bd2261c47f024103c60788b2c87bf2cfc5a1879116810dc6b3196651dde39b46ef906f10e63d621adcdc7296a3fea19acc51189e1e5461a40fd880a0ee41ef873f01b903c65a1879316810376202947e803b03f400e85cb06e2011c03080f10992137432d865702de039c06e96c506060cd420583d307b224ec5be43358b96018406e96c50606195c32d84c324f9037632c816f0cae196c20780dd2e4e0d6c02381fb0056133206ec40f00c2011c03c81f10b260cd406e44dd81e20d4a264cbc900c2465403c43e380c20bc40239361006a0f8c9f7425389c2094c9f740f186e203c403080fd253e103a21dc047230903c61b88061008e00742e5843b03e207a403c92e90e4603c449544c38d060dfa21dc37100c2132421d40dda0a2289419780dc88770dc400e85cb0b9a03f421d865b0cb2195c7c087210986358446e84cd865e0dfa261c0470222461221dc371008e00742e585cd230a044430443e991d225c447282b311dd0e164e38b3c820713740814371803a0dbe2e6812086cb23e447a836f12390d7658b85d516810cd61ae833516060e2456d435d953a2a641c28aac8037006cb3f42cb85960d741be837116090d7656e836715bd0b2e54f8a9906ca2a820dec7e7068203aa0cec783037902ce3c88c50810744a4421401d8106007407e83e90e020b2c261816f00c20d7418186bd16b20ccc3808047033a078401a80e7016634bc54c8319088606dc205868301890676030835d16b20ccc073819d0875130e030804706ef07ac00f80f100f10b2e00e83e9010603f416581fd234a05bc1bb437f818a0dfa1bbc1fd0e02130c32e832f06ee49241cb80e715322a7c1278a9a898707f43188671047e0d6c8d1840b1a422d740738b79123d0d6e1ad84238d0649f2165c01d02de020c1f4801d0e02198419793ef0cbe018416581ed095246941ad8897063202ca1adc0c506b50cbe03086830986110a165c3e90cbe19840418047024e01849d1801d24d601e4100802b098a465c9f786ff01ce107421182cb0b160cba1aec047047e0cf403c435382de1c4a041c01d02de0fa407e80830fce0074380835d0cba4fbc32f84cd23c252ac1a991a523560dde1bb80e715422aac3cc8aae86ef4144b898aa1153a0ddc54c43e9803a05bc1f444c1962e2cfc3cc8b4287d30074389435d803a05bc1ae437fa0a206dc56f969115d50d7607e8083234a46ac00e863d06b6031489c80e7102615821add0512e260d6c5508aad03d60dec54e435ba0a25c4c5508aad06fe) (ReplayFast.packedGroup 6 0xb1c32b83ce8377161438087231e5a3f3a068c0d11ce63ef40ba8f5e81a3034472381771c71069e00d8047018e02dc03081a7124610420d3c01d04fa0f9400d80472c8a2e2406380b70b1e018417893a30c621a6c2008549104a46c41d6821b12361f545d440c7803a09f41f280b70b1e006c0308047018e07c40f19195037607141f18029263a577447088fd1232069c3d1845b1fa107163b08355077106ee11d81e30b1e18c45c481bb0ec2195ca43894d07c506ee13e919503c608bc0f8823b0772282c3ae8a29010a28641a189b8822b011c093891526c1031e00e83e5016e163c00d8631231e2e2408a81bb0cae0f840638251178906ee00e827d00360f9405b918f022a239c18c8b890b1e0184a44856d03761fa41dc41bb803a09f41f2801b29120cbc8c780472c8a02dc2c7806105e249ac31883db06aa0f7434b959107060d1208ac047022a09f4b22806105e218c40dd87610cae521cac8821b0d260c8c058835f05b6256c677851109c212841db959902d506ee023827d1712163c030882529121cfc2b682fb03d224e41294115808e09f418482f3069a1cfc08a876106be05ac1db40b78036172c1f2801d04fa18f42618721016e06ec1fe8607177e01841788631044e186c9aa9549030a00a49c041bb8fc609f493585cb008e167c03082f1274618f4125843b03760b9436886cb18f62eec67e8d392ea23f4c38841bb845e011c03082f109e618c430d9549005206ec3b086572b22136c12287350ab6256a0ddc63100c20bc430d9549005207c413e948907820ee40e281bb2702098c2e844a986aa564221dc27d0c62591430d9549005200ac0fd959d098a4ff4ac8876103b61e041cd8a29205216a44a2894705722542125c27d24d6172c023806105e218c41ca81f1045e10ec09386570b4e186c1dc9591049647145ed84df23a110ee023806105e209f41ca81e30c6219bc3b0891507c50e5613e86312c8a186c3fb9548816f00741f285cb0036130c39080b70b161f8c023806105e213cc1fe84a90c0e078c5c48395065e00a4aee439584fa2e240f181f100c20bc41fe87e3008e13cc2548127044e195c1b08675079e172c9d183950eba10ec52b8a5314b625643c885a88c0f0ff4023806105e209f4b22822700f112a613e8631095219ba05bc58b0036011c03082f109e61f8c00e827d07ca18c405b866f0c0e1d84188878b12b502de00e827d07ca006c5c485cb09861c8431e86570e2607c40f183b914161b9c3ae8a1914ae296c39580b68ebb4fbc3a183e28e27195c00e827d07ca006c5c485cb09861c843f1859f00c24e8c2b6832f0dce1c4c18c875d0fd30bec129475d8782058408f88fa8e274fbc275804727461cfc17d8f1921fa5f1c841456d937228644cf87130ad91cfe13e81fb077200ac1af874327dd1b0e03082f10bd6198e8a5807e8c0f007413e83e500362e2403082f10c6219bc3b095910c0e078c52783e28c0f00741f2801b1712172c261872100c21f8c30391fb1f75181e10890288987463c25243e580360184023801d0cb2198c93783e50b260184178804704fa18c426182c70bf3089c03d44c380c2011cb8f81f10782071403d44a5847e0bcc201811706990f9600d83e50cb2007431884a5098617e416384112df6006a2fcc04700c249bc331846f05e209f4b8f81f109620ee4ba180af015a1746ac8835526a9134626f95548987007400d83e5094a011c030926f0cc60bc49d1827d06160c2411f95d105e6248c1dc97432db223da252c04700c249bc235846f05e21f8c12584c3231e1e04ac884db156e159c8a585f9030a4d54191840306990f962c586590ba9089e087806d2afe452a059cc4d0166313a108c27d03cb30d45ff82b91799047e88584512105006e00e827d24d618c410884a500360dbc282811f0cda19c409387670ec207940c8822683cb174426d8501156e552412681e4844f18c413e86710ec21d9c336812724d60c3c17986d32956140413195490d86156c914411f803a0dbc00d82270322047a113c01b09a2047e2c9926b003a09f41b784a507ca084400d86070cce197431885eb1a1a093411381fd0c1a4b4426f855905fa047c45486d30d030e6c0ed46678c6253ec335876718d9181e13e84db156e093430344d18036164c00e827d05e6199c32e83b925060dbca5584a5061612cc8d7847f0a0a006c108926b09a206ec26282630dfe4714286466786de007413e82f329560c3c1f2821124d619ac3b38761109515b615c9028848b0f843c2856c80371294108801d04fa49ac318801b048a19b433881270ece1d842d385d18fd21b4a2d3c4db0a02159caa48565004220d2122c01d0036129410883e5048a06f42d385d108220c6c1eb861b2559174600e8211094a006c1f28245037a169c318873e8b4f195c0af827d0c620c3c2018341224e186c2b495490d0e0fa20dec5cb04fa49ac31881bd0cde169c1d3909d127909163ae82110036007413e84a507ca1a04122815f0ba2195c0af86310c365524333871311d223f418b92ad205248cc915475d803a09f400d84a5042218c41f28681048a1cfe3f4861b0496199a0afcf9102bd091693582448d0349ac318830f06160c240af82450cae12ac30dc50121dd12aeaa4871311d223f41a1c2a5245640a2122c5cb0c6203ae48a85a68037)))) (q (q (ReplayFast.packedGroup 6 0x257c0a38f30803b006c31e801d09d202140af8027060e0c441898c7b177631dc562824d054a2b2c6a04027816e006c00e84e902be0084178802b003249ac3188083004e47640ed884b0b9633d420796e50815009e274802105e2120431887e5037a58240658026816f064400d801d09d2057c0c58083030a23f423480b7250a598a05bc15f0322006c00e84e911fa17640c5808300420bc4015926b0c62212c0ed878117961f9c38f80b7022a359a0c8c01b003a13a40c5808300420bc493586310fca17342e5884b0f0202da0c2c4e92c121624b7289091796061447c418b824e24520c2c8fd115a2472041c01b003a13a401082f124d61d94041415f80360074274802105e2120493582b1271220945dd85cb01071d7c425401d803618c4041801d0162057c1838311024e5e6c204415f8036020c00e80b10c62103c13e88d70196009c1878ac72a11009e31880b1081e1f942e5827d11ae1dac93592ff004e5da456383e88197476c3f38341227a28d2058c4810c621a6c13c8c6f271253ec16385cb081a08e4013401d810618f4058801d062a0c1c188831318f62eec63b8d3d1972334c0ca824d1a8208940bb8ab0803b02c4041801b090249ac31880cb003a057c9788085263a46d40bec8e111fa23e42ec8a011e6238d40be8f3482bf006c065801d0162020c935808725fe1074942859111b61e0c18086fd18e903160b480c51102414406dc1470ac1021e24097690a224c7448e88fd11c217647988e35028e0dec1b488dd11ea23e40b491d5010e036c89c80b50f5d032e00d863106de1f92058c01b090249ac31882b10d3609e46379389104a2eeca7d806b11be172c3af92f10f161c7c91482db11d21da40f886028107006c240863106de1f949c480b101060c1c188840a810702c41b78083003618c400e8481271249ac065875f25e2197c8d88085058e256a065c01b06de02c424093890c621f948d580cb0d7a4a14063840b2c4e0c641eb923b09c610fc9fa830106e1032e1b786310036120433493890fca02c48d58083003a49ac97f80cb2ed2058c01091ff0a7a38fc21f83192715032e97f91ed23fe5da2058c36f0106006c31887e5003a066c065831102be1d948da80b082bf032c184801b06de1c9c24093890fce0c4418c80830c621f940cd8669022a1af494284e3087a1a0c28641158036007493592ff01625da489c8cab145223bc47288fd056e40a2075d0510b3a35ba065c36f0106006c24093890c621f940cd863d01960b8c1838313024e31ec1ea930d049a19a48228d41089203ac293890281d72f2c31e9769123223e447e88f507ee0d8c48e90510cbe521c26040cb86de020c00d86310fca2f2c00e819b01624a1409040c78d7a0c3417c84e327ea10fa05bc0931452216a058c01b24d618f497f871f2ed2246447c88fd07ee245432f891c8107006c31887e5003a12049c4926b0cda19c4282812725e2006401581ff0fce521c065401d86360072013d26b060e0ce497f9769003224f200ec631063e3e44a7d95090d360a9200dd26b0c62007413e801b2746011c03082f1016e595c01380830b2602c40c880c7047610441ec83d7058e03ac3708263116d031e13e863103fa183496e920b07221314b0d81db27fa2062058c593008e09f4b2b806105e249ac058878501d6031c36984db2b85031e13e82fd0ece0ee41ee86e08163164c058823f008e09f4b2b8aa300c20bc447683228163011c13e965700c249ac25981fd0c1a0bf403c811d2bfa137c0d784d0810702dc01381bb0b1e006c0308b2b01062cbc02393a3087e01ec8d986052f3e2c7a041c01d04fa02dc28240278036011c00e827d016e595c551806105e24e8c93586310fc6217c01384c50a0a1294041811522960c8c0638185270200bc05882030cce482c1d288a8822b1e140c580eb0da6136cb9640eb8c621d841aa81da818f011c13e965715460184178926b0c62452c1918185270200bc05882030da6072c3b08680804f009c00d80b7003a09f41fe806105e22a8c0239657229601ea013c58b004d020e17e87670dfd009e00e801b016e217c5c4801d04fa006c01387e320520994571402781d6031c05b801b004e078403080470c6249f421f8d2f006a24b43418ee6804f03ac00d804700c2007413e80b724d6080c015802724fa10fc04181150706197459640278036011c05b801d04fa03ac03082f109e61f8c0cd8aa306c21a2c0e881d302be0e8458a8ae315fe2cac5798b512f86009a0afc66b07161b9a08ac66b0d061b9a075d1a5018f006c023806105e2007413e80b72cae2a8c06383fd0cc5031e00d80b7003a18340238b890b1609f40ff802b03fa475431880c70cda19c419783b317e6216455c910a818f006c9d180b7003a011c5c4858b04fa07f48ea806105e213cc3f180c70cba53b40f287aa818f006c05b801d0c1a09f40fe87e30cea19ac2118b890b1647541b084dd0b52154c1cd83ce816f006c03082f1008e00741f280b7018e164c1ca823b03e208fc11780eb08220c441ec83d70c3615a2075c27d0b960184178926b0c6204540af861b01d6195c2d383b9095212aa063c0b70036172c00e827d06c218c433a858f018e31740dd81a7047608fc0e28410834f007413e80b70376172c0638c5d0b1e0d843188675034e0fec0e2c3d307b2) (q (ReplayFast.packedGroup 6 0x2de48a2880906b601c4229845726822a3a126c24d04fa19bc237866b0b9616e42e6801b0e3e2e242c58c112052216c0308211225a5b24258424d84fa19bc237866b0b9616e42e6801b080a564c07e878d03c6360c38f877d18c207ce4d9910a81fb101433583090e4207cc16981f101fa184a0f9c309063210148e5861283c7078c11c912d2e9607cc0808f3284970a8c7c741918322192c7804245965a2cfc3cb8b42847f01bca784231a80e535210dc5f705b908662fb8328837f58940df41e9a31e14120f2d79509390786387837883b7136414841cb8c72076a0e2c4850de506fe0b38aec837b0c9c62f4087810e5dca0d7c489237d069e3168f4e83330c7c0cc401ba61e006a076c6f3214a125473e401b810e170400d82430d32189c04385c10036090c9d78876803703b400d931e83330c6c15283c6832b4b9c0b6959a83274ebc4c3824103f906460a4864b1d71062e187831f049906162c585d482fb011c8ea921d27ea0d2c03c4169a7ea5b120afc7b3019e1b8a09bc1f51f8d04660238115a61601f2081c047047e078c291935481eb011c03e8f7f261503ae1af83bd113605aa06dc05b013e35d40428047061a0c8407a852903be4d62043d30f010d031e8ea91a5232e35b2062c7b329e902e68048715201902c6023831d061608bcabf806d26b1025657487cf15d5024e1f68454810f006c07680838fea59bc82d4033806633ea035d30f118500a62e688c2804f42b48348451219500768ea8c5d0591006e31e801b003a2efc2f186af0e661a64318921529f6170493580270346081430f93af0dd64fd464586d2804f1a6431885e3242a521c357401d8c7a2efc00d86990c621704334848108de178c3578447242a53ec935801d03461e04102861f275e1ecc9fa844309b61c747d8804b06a5007600d86990c621704334846f2aca178c35794050bc648543c586c90d7221fc2f1921500ce08c42218beb145a0c340f68cc8803718f400d801d2746009c274808500d61dac0148c7b177633f465c8ac50bf64112014c01b004e13a400e806b01261dac8da875f0eca00a404284fb00c20bc4240926b0c621b4c26d93fd0a5612dc2d385670106449c1cc8086810718c4013801d00c20bc400d806b0ebe1d9493586d309b613ec24084e900524ff429585a7048a159c55b804722965efc03c406b8c7a2efc00d802709d21204412806b123a00749d18631012a024c47e89190f3e1b5c1989029010611a42ec8fc508a23fb2041c5070c7a0d8413e87e50d5a23a447a82b903e22392035c01b004e007403096c52dca5824240882508160612013c01d008e18f4013806b062a0c441898c7b177613649b08d3d197232345628199054a25b2035c027003a0184178804700361204935863100d6020c3b2875f0ed64bc4369840f005200acb62840b1286195c32f820323da042c0b180da810701ac0138083012b007403082f1003649ac3188675081e0d8413e87e511ae172ca6692ff2ed200ac4b895d1123a246447484111cbe1b5c1e98921117623e2041c01d008e0184178801b00d6009c9d1848101065da405891d92d8a469c205962706320f641eb80b9156a492c03c92a1018a07ac1b28094818b17cc4e5904920a2152c3c8891c81730184b62840b07b2469c8ec853b0a6a155442483648163011c13e83fd0bf1020e0358027003a0184178804700361204935863109fe13f497f95910fca19c48d38083156a147ca8780788107006c00e806b00c20bc427f84fd2b22011c8d380270c621f94b62840b0632138c1eb9627180213cc9d181190106447c849845121d5020e57b8075016202e41428e8e80d7009c04180c5010a01ac8da80c7263a05f2063c01d00c20bc400d806b0eca49ac3af86d3018a00ac0148083008e031c32b865f040607fc19d87e116b1036e25b80de818f24540624087a3f62d64635905080d7031423b808300361204318808700d619c43348261018e41440139029010a032a063c093003a108c5144087804e021c00d406b8b96031404186310e3e031c0fb865b00d629d4828869113c9031e2e5871f0056009c00e8061018e07c406d82c91302414206dd13906fd031eb62804725d24ef2062c083003a0184178801b090249ac31892f12a9213fc27e95910cd20cbc06d848109fe018417884fd2b2219c420e92ff0b2203140f588b4818b164427f806105e213f4ac8841d018e031418081be81b7006c2408631003a0184178926b25e2552427f84fd2b2219c497f8083008e066cb62872706ee006c20e801d274618f437f80db0a3e03aa06dc6ff0a4a147c25f88ff0432036c05c8448818f13fc03082f109fa5644063872681973a847c48137220902e62bb80b7a0f6114487f40b189aa404a041c027003a018417893a300361204283926b0c6219d41b0827d0fca1dac46b85cb299a4bfcbb485110106064c47e88e91232247441592050dae40a4a82922b0d0e2482041d4cd00c205945f683c10a7a282c17d81f10eee28a422190290d0a020c058898b056a263a058c2b9056e26ba041c9b5132e0acc4e84027803a018417880470036120493586310d3609e4637940704765bbc05c9389104a02c446f82d30326172c3af92f1290e1644be986d3005200ac7738769004e58ac9de810d0205009e023802b03f652dc19e8169071a) (ReplayFast.packedGroup 6 0x1d7c06a801b0552484c0ce804f0b9a497c01984b50a6614ac1229029031619540f1920b235202ec8d58fad0fbd078e03681d3248646ba0c5c18b0c29067601381850ed6035400d82a92426078c32a8665033a40a482881eb05120e5c8d58b0d29da4df20f5c06d03d61f9c42b951e833b1dac00d9213033a0a248d586dc833b12040ce41e38ed6078c0db8ae683c71d943b581e30bea130490591ab03f9078e3b5801b025a078c14491a923564e5426489b3127e40620f1c4c11422475426485031fe1071e83b90f3193e3a520e1ca9d153e0dac54c419dafa613020c5c18b099103960b192af015e12dc08580e4832309a460540d5804e09e406a85c1047a064c5b041178afa045c08fc86908ba14ba08bc03900823744b23841f1bd1035613c811728b6067408f80d510b5047e84e811728b6067413c801b023e064442d411f804e045c096876b28b6067482882790036564c08f88c91222070c0f88502838709e400d821905a5067601381170ed6120413c801b03860a240f1866d01aa18cc0e3912d0339071e1448407038e1c5a0f1c02703860a2408b82790036484c84e819103c607c4122852b0a620724070837083c709e400d82d504321c5a0c8c3ff04760644b9d82d48387009c13c801b2426047c260419d98b21c5a096c76b2369045e987819d022e09e4013812d03860354464812d0512101c1cb8279003624440e3924903bf2bd4573824f1619071e0fe8bd30dee09720e1c279213a47e4360885b03230ffc2038190825b09e4096419d822e09e4202812dab26216a08bc027022e006c1448119a426046208bc0270036484c13c8117023f2844b9f921c822f2e242c5892881af15f42bb908480532ee41508b96804f009c2e09405088e061424086690c6a00a492f932f250a518c187831b0e1202ec1818359033900a6013956504c2501400d81172052035c0139405022e40a400d82a900525a74b6d909e822f006c01385c1030a120433497cb08ea045a07ec11f00b203f208fcff91cae534c808411786ba04b4081cb4116861e4462d8b3e81fb3fec80e94d31cb1035e06b80f19d12433ca699068818f42ac0f99074812b411402c90332086534c732406d95a22c5c15b8af4805301844218047048601fc5b081172bea44a2013d30f030a1204014801b018e5aec081806d004e02ec07e812d1e56047c04a81c30cd203c45548c892cde0dca0e1c04703de194c03e802108f502560638185090200a408180bb01fa04b4795801b00da009cb5d8587012903f6240847509fe13f4ac8866880db00a4063810300365aec0c291a701fa0984036811f022901b68d4848100c2011cb62840b0632071c03c81c3039201b429c8fad05b1071e0f781df0cd22c8c2cc96c8823f46a4afb91ab114e1c5cb32860b208e305207ed1a9003657dc240866b25e619bc2dc93950c6a1d0409681e1088601848d5811f01f904b629a81c70a79040e0638029080e040c0358279008e08ec8b497252779040e13c80c70cd616e41ff8407025a006c68693e903c6040a08fc0f1070a236a063c211018e047c013c0272051047e01480c720a2061400d885b044e098408ac11f0229089e03084810cd619bc23c8741059215ac2704027804e035e02c8e95249a41da063c17101ae463c06340d78036061401480d723aa12048c7866911b61d043c14211830a120413c866b0b9a006c5e8959303d2184a0fcd2cf2d8907ce9268e92832308ec10841198b160912063c0c7118504568798e9529a641da081c4410efa0b5206bd18f234a475402380610402104c38f872708861af439840ad851e2bd203ac78d0f0e0c2435c872080674c4c92f402984fa19ac2e68075015a1b0401488d702ca2d4c3f9948e805309f433585cd0c7a07e4014803301ae33fc647924d19cd02b603a827d0cd6172c00d80ad0902235c0b28b5317a211e49e09313022a0ff4014810301e9045613e866b0036569c1e08c6103e207ca056c07504fa19ac2e6859f03f200a408a83fd044e04649aa80ad0322009c81485f111f502b605686f08323045413e807503f200a433585cb18ba006cb5d863d01e202545bc819101ae192c7a840f1838e03c208cc115080609f403a802907fa046208ac27d00ea07e4014866b0b9617342cf801b022a46740f883b9078250940b08c610c7a094208ac27d00ea07e4014866b0b9617342cf863d022a0c24390824d02e209461288026849b05840889710822b09f403a8029008e0934252811484a3035c47d424d84fa18243354029805219aa0fcc27d0cd617342029593118501d6686827d0cd6172c00d80750902235c0b28b5317a211e49e0863509464c4caff82a903f2100c1fe93e906be13841df41f9878231840f880fd899240a203ac27d0cd6172c2dc801b049a11e49e080fd055201d420183fd27d207e412880470423089c9ac407581fa006c12697cb04fa19ac2e593c108f216e42e6871f1712162c63080752052018410881f9a25a324c25840fd849a18d413e866b0b964f0423c85b90b9a006c202959301fa078c06e8d8303f20bcc3be82af27d2110c2538fb0849b09f433585cb0b72173400d866f08de093462e84032d760ff49f48b890b1601d41139279225a12c49d2935480eb01d442d425180365aec13e866b0b9631742e684c92052229c07881c70392))) (q (ReplayFast.packedGroup 6 0x6c03590490a8e035c1f6826f00b202343df87b9100e213c15e8281220608dca4e90ba81af151c82480d7022e1224020841504d218bc04784530f6e205c0c3902b280e38420c3c19f2c8e501c7a34117a22a3e542be875104d2594a06bc5472092400484294070ea2045a035c01d003601ac06b804104ca55dc3df87b9100e170c4279103091218bc14385572af104663cd82bc81af561c06b90851ebe563c0a48ef502c22aa2035c1c70c5e071c244863d18f60074035902b20025d347a3406b822a501c03540bb85620a1c0db877f017503c63bd801b04ca09f40c840bb988646a41588287054e305a00ec1df02320072049c6e511310076049801d2025024e08a801d003602ec07e81df0ef6501c5dd80f100ce415ca4e9649080e1dfc04940bb803a404c08a80bb280e03c67d788c2817700740ef877b022a019c05d84cd202a13b4317889c8177019c3bd801b2c921e345a14093988641145e580f1186602541b1833f185101b682b827b2c81007608a801b003a01b43c6877f043a061c91d9680803b007408a801b01761204036878d0f1e5f2cb5d92130efe2f440c386692476016413e81f7012640ca08cc62f050e1b9469140bb803a077c2498115003602ec3c6877f030e48ec02c905f025a565a05dc0bb03bd03c6ac6949d119a2ef40e08c4306fa0e041b38c0b18ca0e7c619406dac0e077a035c06b0229007608c80f100da00720c8cbd1181501b600d811503be1dec0c8806d00b65b1410881f904c208747f8877b188607ac0f98367070230cc8da8c6483e72ef40b18eda83d71054317820f1e8501b63bd84930aee07cc6e4401d81e2046400d811503be1dec249857703e606447f8801d04c245ec6e5821d00d900760ef8115003602ec3c6878f2d761e1c909877f062e061c35c86c72aca19ac16485ef2ce600746e781f1136506460ef877b003609e40f540f1803604540ef877b092615dc08c81f301e212040c88dc51fe207e4130862f043208763c6877f030e59ca10cc2191daa058c79e81471779086653d820f1e7907e62408bd116850646a0382791ba22f440c841f38072126cb09884f10a61ee4438808b04c207ac7f8838906fa1e92078c119003604540ef877b092615dc0f981f91ffe3fc43a880f083f3124ca0382791ba2378c317826909da1a8c4df941e83e700e424d9613109e1ee4045826103d60cdc7f841eb96865aec3bf82d6823307ac00d811901fa1dac22383f8823307ac0ef827d008215dc249877b0036584c09c811883d7077c3bd801b04fa07ac24080fd02ca2f446708bbd037e192c76a41eb83be15dc3bd801b0b1605a462883e7242652c460841df8216077c08a801b03d6121c2bb81f303f10846339840a83e715dc24381f283f340f41f6826f0936213c42987b9100e4a3ca2682bf1bd2208c77d41eb803604540ef8577090e07ac0f9c0411ad107ae688827d0936213c3dc81eb211606fc4108efa83d7126c42787b900b2419c033827d1a2218f463d958f1df60bec9dc8de92d8a4a44abf8f9e83bf006c0ef90d883c71e9c14d829729fa4e320efc1c70036078c0ef8115280e006c2298faf08a238720f1d007207a09e41348ae683bf006c81341c7822a2eec00d81c7204e006c22894fd1f5e415c22290c8838f2eec00d9007280e01aea7e8faf20ae01aa0dbcc172d76304a08ac19d036e04540ef81c682fb09bc0be41df993e323401341c78c7a33f401341b7833a006c6a48026833b18f463d802683170aa457a418580363a7a0bed18722a505a662896bb186904b6372884e82333c4403641159776009a085c01b21b103f63b5963502ca09ec202938f2f964ebc63040f18b16313c9098c50817715dc05d40d5852a544205dc77b00db162c628402781aa02ec01381850ed606dc814806d008e006c07e8243279a071c02c80f12e2a24bc5b040fd81aa02ec01381850ed606dc00d930f022902ee036804701aa006c013921301fa042c08881190ebe1dac3b28163255e02ec369959103ba185430e852b237233d43ff40bb81761302085c12d004e046403680fd0036484c085920b072e141c0cd82450a5614c40e08aa9167e2c045868b351642087456086d90656049405e966a825b009c08c80d500360aa4332812d03bd0466013806d01fa006c08c410b8036009c909806d098203f607e810b0486261c9d78168821728440be40fd808e17043329195243a47540fc40e580b21d8a065c79917dd025649480950f461e6c63140959252310c3cb8c3e80db035401381850ed6032c0c2818b27ae012c0b180270eca1dac3af80d500360aa490980fd033a1704036839701ca02ec9e086d30c2a0b140ee826119ea025448a821d0a42042c3ff406d80da13020ced3d700961d943b5875f033a0a2407280bb2356564436e40fd830a062c9eb804b004e1d943b5875f01aa006c0f585c103c6039405d93c10da61854162826101f9078e013801b242613049d781e283d71dac02587650ebe006c909819d0512039405d91ab2b2253b4811419d8e3e13020c5c027030a1dac06a818b019740a482881b70195062e01381850ed6006c909818b24160e5c64a819c8317062c01381850ed6035400d82a92426130419981e300db01b4120898683c7009c06a81850ed63fc48da951e833b0914298821d0e35062e01381850ed6) (q (ReplayFast.packedGroup 6 0x97602c8571215d06ee05b90db03760974131c05921710976a6584870b5e3a82128d1c31b2d07ce2bc8db88377436c02c80b71c1e42e499182510f7e170c6b28d6303e63a840dd911104a7217444741f383e6234c888425188ae442a122d5452dae48ea120c4870936213c3dc8273289a02340cd9569000e0dd20fcc49f1085079e13295bc82030574a6d40e989ce03a4baf8a2d241a133c08084e103ce099c0fc8be70dd22d3a118c4b103de099c4de42278e4a07bc1098267180a301c5fe85ff05fd0866a7890d4842b167c46241f997f2312c0f38a2d006907de27681530aea536a0f9ccdb0ba6019ca01867c83d716bc74641dfad8637ea03dc05b00f503b607685ae839b3a2c066c4950b5d02de81081df016e434c22b8e06816f434c06681cd016d036e10a80db15cd07368699101039a0164a6590b083bf033487f41cd9d32071e24585ae836f336446241b3809201849b891c326fd033606690208323178ca7b9362819b44040d981b70322434c06681831d3206ec88185e326c617ac686979910ba17120c1c8d32a8a3e44bcc85c714fe127c271830d0632060c0dfd4291dc506ce88090d3032206cc0df8e9883772dcc11081ba837f5294121910303770a3c13988030b3e18842e987d3113222843dc87cb17c906cea5296ec8323064486940cda042440486980cd036616c40dbd2e320f506ce0d980591d0607142d741b3815641ea066d7970199064602c90b0819b434c2c680cc830f56ac287416988fa34fc69e891524ae42946b88473248d0466139862d2d5e0a14b4f927681af044437840bb85622eec13c928508fe17343e893be80d711fc66c922e806701ac01980bb016100ce058803319e2006c06b863d18f601ac1ef858b0e12518c92f4033803600cc0b483de80eb313c03a81190f22469c626417f8b2201d205dc0bb0b1500ce01980b080eb3144b5d921300e905a6b5d817082330cd403ac075182104562c5903681af5f2c9098cf0817714ac92f40b1816202ec00e801b01ae43a47e7901707e203f614382650dca4a5a06bc0b101ae007407e840f0bb22c5a07ec01b017602c406b8169022a1dac08c817f109e1ee441b80fc823302ec06b8115003609f408c416980b2160c84890311f2a4314020813d2a8e584c3df87bd0916201c3f68ead00ce099430740d184d24952058c0bb21a602ec00e801b1faa160c058904907de03440b48151025d05a67ca80412a8e01643de90c50fda59840b981751d5a10e491d40d187de160c8488861068e05fc01c88551bca1fbca0380d12cc102c600d80bb022a00747ea827b0232440c2448583016105560ba9188825f01041a341199a0e42447af81bf027a3bd401f8346822b0074078c1bb0b1e2cb206bc01d1faa02ee06b801d023204bc08a8155021603c413e87890bb20984249877b0af6006c020808f0f6e21acb5c80bb1e8103c6085877b0902006c5e880f1081e176462140f18902235c31484930ef610542bd819101e23d020aac1150232035c00e801b0b22071a08ac11901ae0074097815504f205a400d9045030e1dec240857b0b22006c82282690229061e1f7857b02a252e43de87ed036e59820b4c01b0af605a43bd8591030d064627a81770a9d061e13d818682d358ec2cf827b0ed64bcc00d8d4b037e010478585910ed6120400d85351ef612b49a887d70851055600e859101ae04642bd812f003641d43bd8155208a0fbc0b44155803641d42498cff04f606fc777886d1eb104be0c8811901ae04bc82290d1036610540aa875109e106ce2bd801b21c613b40aa87510599064608c80d7025e41141f7801d0b1e15ec00d81b320e904be06b8119003a163c0c8801b038e07343bd857b02d20fc40979014839b006c871901d29a21ef43f686b51ef5071e2bd8ffb20ea0fc40d9c77b02d1064600e858f023215ec06b801b04f6061c3bd90e320ea13b43bd857b0082054c0c88e93280e380ca3988690f7a1e543f681b3036f05dc7bd4191a3323dea0c3c16918a20f9c909877f1822191c169412faf9237e208cc01d01ae3f2a08acbd11805040e7c88d2c81fb120402091532972098409c866b25e6241206bc01d0b2201aa058c27b0082126cb09884f027220dcb1d88bd19ed01ae2bb8b2c803b045400e806b01ae41bc07e8f75003643a480b8041016241241378147011e1efc3d682de8163006c80b8d3f1a7a1dac13281031bfa087413e8c0907fa02c4118410384ca006c87482872316111c87340fd803a006c06b906f00d60454a0380fd1bfa41247ba803d04b60a047d7949d1185035e00e81150036035c824810307da09bc08b91530f7e201c15f82bd04420a049719673162e47dc0404103a09218f463d81030082114c08c94071e8e051c134835104b6023c14087bf0f6e59cc3d6914902e604ba08cc0411b9a36ac63e825b05020f2a081d0491ebe4004a038de506a2113458681cd20c1035e0358481003a045400d876b02ca035c08b92e3043a0f7c1ae810316a65704334411780b2561c84890610dca019c44c96ac81af01ac00d80fd003a4082035c01d022a01ac83790dd1eea58a486e80d72092006c0cf90e881af437420a8041003643a40a480d7202e09943178287011e1efc3db8807102e20cc13e8be116e21dfcac68c0b02322ffa06bcd3f1a7a078a035c01d022a) (ReplayFast.packedGroup 6 0xa403a80771a8a01e404a80d721f102562be90f880f301d401482a680eb435c014c07700ea00a4674807908fa491c917806126e24cf466c822f087e1c3c8d996e5229501e603c802905c901e6809802980ee01d423e80bd00f21d1c08b807700ea0124bcb8d2700524f1c0ed83de8053045c03c874f0e8e00a403b807500925e5c693847d065e05947f982090166059402c83df02e22aa450581c1161a02545604079822e01dc03a80492f2e349c03c93c703b6032c139821d1681032e03c805b2d8a045c9e381db00ee01d402497971a4e0844260407980ee01d423e8079017b4cf491781ef06950256092833a80f30464014c11700ee01d402497971a4e11f401487470e9e41140b28ff3041202cc04a805b03b631841fe81c9038201e4b39822f1749025623e87470e9e41140b28ff300925e5c6938b3f0f3e1e4474596bd039a05a2014c07700ea0124bcb8d27250a11f41138165094a00a403094cb26e24cf49179247021e08bc0f881ef046216ec25a8cd905d206642844029844e045c03b8075012a0d849e381db00b60214bcb80491a4e2d040b2819b04e60d640f3852b2a7203a459f8029075607245b88bf917ce2ff45a786db017a0cac0844029a78e076c0b280290196059430e864b1e09087657383ab0981079e0f38bfe812b045c03a80772f2e01246938227168215bc1b093c703b602541d58267206d076e38581db0439089e03b80752f2e012408b8d2716824a143b78733208a0fb4138836100b65b14108809517de14c4295861d08922e5a059c53b1822300405942098e8e15bc3ce87a10f2614ec61f8c0118c501d608b8075060e01dc5a0820900c24cf494f8226841301d41728208860f1d3480f420980ea404a03dc1491e8101d603b8049022e01ec1af82090e8e1d341b2807529960d9a03ac11706be0c1c19f93c70b1601d4059870b03b50cfe02c833e86cf071c74b420980ee0824030933d253e089c5a04209822e01ec18382090233016408c422780c2089c923958508de12c4697843e844f1bd4091876c8233046473f407b822e5c3c03b8b4100920d7c1338361010a532c02d93c700f6587c03e8b890b165d7c5ff822703da10cc251956086cb465c9d791a5231e54ca1b0c1191d150d7e12185c72ab2189c9d78be31ad90d2e1398ae6860f15f41944209a78e1cf20f3c3ab0129062e04b9347095a1efcac288930b3e4d9206dd047031501de06d902501b63ff406d8c8300ee396c02c8451201635ec18340db81b641fc06d80772dfa320c74e8059216a529415b910c81b701dc02c827303ce045c1a580db04110d2e0e38076841333ec73593c703b6418410e960720cd079e641807703ce16c41a241e780ee1144641834a81b7340406d8e6e812f05643a69347040e1ef4232972280ef404c86b807720d6320c745407786be045c13981190e8e1d341b2807720da3bbc0b2944d0f7e201c3d682850b5e46b415e8495069e0f9c3d0906f077616249d78c1080ef1d243a6827306c201bc8a987bf0f6e224c40387ad0f8643440b282850c5a459ca0b81e7235a096415e95cd0b3e08841048229001607543cf804704021fc404b93af103601dc5dc436582321d1c1af906b02c209cc8a987bf100e1eb414291ad057a0d3c1f38ed2818b0bec062435f822e41143a7811886bb13b4a1c888b2d5d0d6e92b905a86b30ec41d385148197032c605435580b239fa1a1c05920b9045e08b834300364f1c7509029056e44421a9d08108a244221a6c059278e39fa1a5c1c71d350d1602c81c71cfd0d0e81490db022e443c9e381c71d410d0620183fd06450cfe0e38e80867b49f488685e3220d0cee71d81c71edd06e621f95ab03710ce615b9074866f006c063433588fa4c6ca9c43319ef205249cf41eba1c240548518e8d092207aa197c05920810ca602c90ae8637016485b41f980b242ca08bc2ff2746045a0cec47f248e48bc2e481f9098d045e0ce91b720520bfc0ce90db00360c6c08b80592c3e41747ad8ef1119a13d40b984f886370bfc00d831b03390c9e73782b721010c7e2459734833b436c0ce82fe86375bb4b3742b7851e125c31782650dca231c3e282b6862705745b6431188ae408a144c1530af2121ca2096130c9e18fc144430f8c5a0a243964307a04652948134301930a029caba42ff816e40a217ecfa31b92041c76d42e580b2402a171c0590b62402a16ed4390f6d0b660838ef085af019c466882901fe55120ddc5d319b502de05b81bb21050b567dc94d71eb50b4e7c88cfa859b16bc73742c7808e06649aa86c2816f06ec163954b058e02ac74e80b7058e5bf415394a5193e4432164c0ab1b090b1e16380b701560b242298d8485930b1c05b80ab08a2016473f85b11d350b1e05b82bf80822dda05bc0b721ad0ae61219714816f02ac74580cd016d0ade0009172856b0a9c22885b1220d0ace4078082855f3d9429b903c8203556425682430b8e016485f857109da5374781811124fe35b496882fb04c2040482642a780b242d20ddc1bb221d0a9603394d92dd65b247d842a19c160a6e22b9106852f15c42bc8fe081af126cac7884f0f72572c826849b109e532c06b86e5028721343e1884f0ffa1ee40a18eb081af126c42687c3109e1ff43dc8061087e28b406b8863028709940a142918d6e2afa144c0070a7d))))) (q (q (q (ReplayFast.packedGroup 6 0x3f04316826d08ae231c0568fbe812b09dcb1f84050e8e5d441a780951b02368c2458149017e379c00d8de91bd618bc1a48236817f18b41368d12812b141cb1f8277080a5d4439c978704ee08f4b8c88bf0ed9005602c8277002a36dc6ee963f080a5d4439c8094802b0bec13b8039002a02fc03b971917863f042cf826d051902fe17d82770a0e58fc20297510e720254461823d1786486c6a940958256527200ac03900b200547e1801b1f8209b439687b9109e0e8c7e2407788ae3efa00ac2d304ee58fc2029751289e1ce4095949d20cd0036283800d033620bc5dd80151112364c01c83471df9005600a8ef1297a1ee442780772f1e360203bc0bf1cf2006c04a8076817f52f43dc95ec802b141c0cd882f0afe016413b816b002a3bec6c98eb72de23bd41da9790802b52f43db87bb0f7a45243e68865017e006c14f805102e60052028d4bd0f7a1fb41b6814f1b45005601f923b014a41947ab805104da02a40a2894916ca095400a40bf807e37a47b281070152594496080bf0e8e55ba006c27717760034065848901da035c05c40ed8a0e30347e08ec71e6205ac136944d09de252416e40d780b209dc06b8ef91dda18b4136955f11d611c477a40d780b252f43dc884f046e41a406b8f668197016413b80cb01da3bb4ad88efa81db03b40fa8fc31e62019c14f84ef280213e2076c05905a6513c06ec05920ce3d9406bc75b1199032e00680cb1df2389c6c9826d00721c6477e40cb819600fc04a909b1cf209b438c909e81975e1c6f040b98172032c77c89fd1c4d032ea5e80bd8f6e1f0c9c88e6e817336044fe8de6815b0a042ca4095a97a1edc3e187bf0f5a165414088311b02379ca88826d2dd1023e9c8807788ae39d2006c507181a01f40068db726621ee442782371f8900363178489003609dc03b808f297a1efc3db87ad0f860254277800d102e004c4a482590cf60a549a084571b0102566d193911c71023e71381ad1b250036277862f091252f43db87c32672205c127800d2a2239ba03bc40500b209dc04282d303c601dc82b830905e621bc32c86570c9a5e8406e874308f501f600d908080f700a4078405d80aa02f4bcb801d80fa015405e85c7012a090c056805d003a4f1c06b93cd2012406c80a8e5900f63b6420b849104da00fc04787b7287213bc7a0407d80ba02f406b82e480bb007405e80d700aa4f34085805d017a035c850405d80aa025405e93cd0486171c132801d278e035c0f580ad00fa043a00ec0ed012a02f412180550b8e02b4aac84ad01ae02e400e8055017a017406b80ed038a025412185c7015a016408080cb1d02563c714410181da015405e93cd0202071c880410181da015405e80d7279a042408040ed80aa02f49e6801d00ba035c0f5901301da01f474540ad82c202b203ec49100f90176024812700b60172087ce2b1d223a340c58e948173016405c410b854e071c1a6410984ba0902076ce7d01da42a2074d4390f6e578203ec5af06610176b0f807d0c3210cc148805c81af01549e694a50d4e0072065c25d1d31025605e8055279a221202ac095017a015417140c784864b7204ad01300ab02548db80952a9e0acc02a906a812b015405e80c700b216c404a40c780aa39b419c80551cda02f400d94a506b641fa059ce6f09160b3202ac05500eb02ac00d805b008e0bb403e40558082105403780b3018e015403a85b100b23a1c24480fd0dca3204132862f2aee0a1c402884f113219fc3df87b705765734abc879b0f5a205c79b8543294d01d602a96430165015e243831e80ab02cc03a85b10bee0a141328059008201bc04587bf0f6e201c3e182bb057a5734a8195110792015c02a82290fe2347468c881480eb031c03a80b2818f02cc02c801b018e590ca5283451d09031e059801b0082031ca528b77054d031e020801b08a219d40638b770679031e0e390c6816702cc00e8029018b16c4a0440b3816616c405ec029003902ce0598c9f018d02ce00e80b3294a00a2059ce8b249a4282056c11101890256735848b0b5e0adc83f801b20cd01e602c905e80ef016477695c520d101d62288c9f221100a6355801b0d51007601493a300ea00a400d8117003a4f1c03b96091fe23ff4813977f1cb501de03a8ffd022e00a400d801d278e01d403b901f1cb6409c245862f2e9a3d0a03bd01300eb01d49d1802880eb00a400d8117003a4f1c03a82a9064e582403b8e9f00f2399a03bd609015a01dc8274075822e00a400d801d278e01d404a80b3017a0adc73886e5109e08da05ec0950052006c08b801d278e01d415480b304ca327c14380fd17c20fb413e8e6681674f1c74f848b008e0d4c15c811121f6571478b40958052045c00e93c7012a0adc7454095821600a203ac07520160164809807580524c3c03a407987da03f203bc3ed050a05f203ac0290036045c00e8075278e01641548af5050a0a1c74340758052045c00e93c71d1600a408b801d278e0adc19b4029805240940148d4500ee045c03c94cb00ea02548e18e9d091602cca6388211e2902ce0308577220210fc26f82b7221a5b94163409580ee01e401494cb1d3a045c014807700f201d46a290f9091602cc04a848b0936213c3dc94cb2b96413405e82b7028502f61af8061087e137c17894cb0bd60b1c1a083090f0a1c9c26040b3822e) (q (ReplayFast.packedGroup 6 0x7e00f8507005e23340b98107019e3f6478a836d1f09033eaa280ff19b6179c7c8976f0d3e033c24f82472816138a083c4571e263f5c2bf81072ee9047e18e80ff022f110c2f785990bad033ebb785bf2842189a017c01f00ce3e440428507009a05b46b080cf124a336caa2811709be136c4668357031e08ac2b18235005e00d408f85c702bd047e217843308da047c2d9402f8ac608ac2f0804d124a00bc06f8cc5269211b408fc7730e89045eaa288830b1a467c11e91b316be01c45a640cf8a0e007c6b0816d0cea045c4668357023e0a840428067009a00d42838d6102da3e442ae80cf072652740ca82c10385047e1ab80671f2202142838413088608ac2ac811f154a2a7c2bf8e4481bf037c6f897b91181047e23f86110aba0e1c9a441178a0e35840b688830b41007e03396491796415c20380850a0e045c073816f07262a8454f830d05960d8c1b48a9d155a0be400f82790bfa1dd208bd0570a0e32fc03396491796101c11c82f727ee1dcc3c140bf821602fc08b411989724ffa08bc10b022e4c3c74e4117807212243178295118e09a41c9410b820210dc08584570c56122401c826d0e5a49dc17387bf0f6e1ee43a9874b1126170c3d6884f0b4a0b8424d958b065a004c20d841904b2580c42388450526234444388b10bb619e2085c10b261e0a6a087c4571d35042e0808bbb0a0e03c2080c0bd00b241cc2be90b881d727f473f40bda61e0a9a056c05908ae42ca047c00d011e02f40808457221202b40758bbb1fb651cc3de88650afe141c07895590a3a0e4a075c10901d6141c5dd954500ce3e4488691032ede5d6c34f85bf09be50846ba815a81d71504886845701d5040618d80bd811e56c4006808f015a07d402c8641017a2eeca3987bd10ca115c14490b11ed642cc1da8537072502f6ad88059017102b65dd80bd015901b634f806c815b021401c8059020602b418d80672abe527446690572c920a040b981011f2a13bc12d84f904da41241808f20820300e4243857109da040422b8f990c5a1cb40a496c68203141c2e3955910de12b47aa826d29b502b602c810300720404aaf949d119a415c14081730216043c8908f950b9a02b427784f904b621bc775410f89da115c466817300b2040c8918f99015a13e4792410b9f5e171c7ce886f04b64132080c059261e433205ecbbb0e0a514cad8803908ae01648618f6d2196121c35d408f801a023c05e887d0202042622b91088203141c5dd831b01e2122c827804b1f0d03c6662846d058a171c11e83af2ab209dcbc28bc325a2048c21f86fd25a503ae88191092ede5d6c25681b51e2d00ce82880332091037606e80ea817b006c02c80f108ae441c05e90b481e3115c07880bd007201641368719217103c613680390e32442a075cd0d01d5037634e93630bc6343426f84db10ba1a3c90a8781046a16cc310408f81ba023a076ce9b1cfe325c075c69d04a5037601c8ea11c7a052406540d784ea45fa065c57d0e9a047a05ec69d0bc6171c11e86208173006c85a409580363f62047ce9f00ef006c74e404b84d60fca00ac69d0bc620b434a400d801a2eec00a8de100ee012c81a815d00fb02f4998404b8072012c047832520fe4a3c3dc884f0129012e025850708ae283a03bc03900ee15fc0a9807d0912584a03ec07700725e1c03e808f8036332ca02903d05d61d1c0cb8f6480fb51cc3de88652a3215fc46982af213501de01c805900fa01dc7dc8faf011e41946989032811f141c82b8faf064a2334aaf840705ee0d5c94787b9109e162c5c482372b42414203bc8c300fa0164169808f00ee02b613c9057113e101c11c811305ee4e1416d408f8072115c056407d80b200e4028801b064a4a3c3df8893003656c4ad98bdd20650146833903d00ce464c21c8f64802b003400a807d1bc20c4c99887b70f8602e4047869f00a102fe01c8d31197d02b684a8d31207101f603e8dd11bd2360400d848b1bce0c941f98da280fb01f418993310f72213c192907f012b0e8c841404ba6621efc4498457212e40e400d8bdd2129005600680150912012c04a977b1b250256189857f091200e4b094051847a2d841998cca8097016482e83130a0e3ee4033964902de2f2c3ec8a9e802b016400a857f0096364c6ee8de900ce0a7c052817300a1012e00a831300b251cc3de87ed21020a7c82e857f247605cc16c81b0802b016400a804b2b623772025c29f0626016499887b710d6012c2438571048a5462025d5b103ea514c830401581ba3bea006c00d1776012c00a80951bc2054ca3980390f6e0d1c3e193911cf5025600a80951b0237a4245801b0b56379a04ac01528e61edc3e180952f0e16541408830812b51cc3db87c31cf2122ca0e8f6480972eec0068015009601ccb3197192a95012e00a81530afe016417d804b012a37746f4806700360a7c0528de702e609b404687b70f7a45243f68865036204146d185172536537a04ac01502a615fc17d827728e61efc3de88930fda025411e9719178656742cf8025015a0a7c34e80a52b5a360a056d09b0c5a5df204ac01500b20b4c22b909720c60a7c711923b0a0e006c24194730f7a2194042857f033609dc7b096f12ca2423c3a3818f2816180420080ea802b005404a8db71c8e02b47e189fd1f825c6403b40ad9c8e122c6db80390036) (ReplayFast.packedGroup 6 0x6c5dd907f2f0e01f4136803920f61acc841407d8d3a00e445c85df0bc613ec2c492872dca068c2458ccf264e0a040b9932b055a4c1c31c84db2dc501b6001801900da01f40564099a632167c316826d28b101f600c800300da5e5c194406d977601b406e810e80db2eec06e806d2cee2eec06e84570916470c7eb8f131fea1ee44279761221501b65dd806d00360374150406d97760374b3b806d08ae2eec06e805901da470c87f8f1310e63e0a036c47d007213ec2c496e5250e4a14316826d0e5a49dc3df874711263fcc43a85350c8a05945e58479096a167c0e5967b0fbd0146a5492a908fa0a7c04294a305061a5a00cc0031776006403e96630686420483c805100da026434f80b12105026602c82d300720264aae8fb907ea05441a390828133021422c84db2a8901b683c805120fe01cc7dc405180b200e407895870132014483390911eca01b484d909f025215dcad14099aa3200e402c80f1293a0a0404c869f00da02c4019825b1ecd026604c907e81e3557c04f961120660a0412d8f56813f0594202858928cd01f600c800301e24204bc38e6f00fa027c2de907880fb0fd47dc815100f903c607880192cc503c65dd80030032420483c80f10d3e047c013869f2c1209e411e8ccb280a482cb9f8b58823f1a7c01381630d3e120427d95a527b612dc11e937b0b825e0a078ce6f013f27f483f40198006006419497970159006600c8003013d02ee7c8928527ae1f4405d82790b9a03c4b178cc3060503c602782390aa1039e27d84db0ab2135c3b28534813f027cbcb804f00ce02148e181b881af013c7c88067010a415cb24949d119a0c34185823901ae110c20992410efa464401a94a308962b3a06bc22b0f69033e66d85e1010a3e4421694a32a8a557c82b830d04ae18ea04fcbbb01ae59dc87c80672eb6033c04f40d7a1f6026601c949d05021cb407387be8033000c00c809906aa05dc0a1409980b2430474089fd08ae42fc85e804f04f2173411e847f280a4dec34f86fb032618ccb984019823e000c5dd809901ae3a5c08784fb1a1a006474e40d78006047c04c80d72f2e4c3c15040d781322eec2459677009e03c449280d6813302640b88e9681332eec095809913fa122c136928f0f72213c7ed9761222102664fe810909f61624943847d00a6122c31e826d251e1edc3e1809902e64a542b384db001211ec39d85b30c7610c42f09484803311f4492976f0032518c23d415b8b12013c23e827924be17342a880bb28c64dcc167822d0472073c46081d2823f000c08f815b06aa05de02c89fd216d056e1948143a8b60a9a08fc0031776047c0a1815b02e3115cbcb8e9a82b7050c4fe97970211050e74b812b93fa43ea06bc0d72099047e095930f023e115c07891188257015c987904d01ae047e23e8cc50541035e88e8ea700725e0200fc2972225000e0018dc900060b9400f80031ff9007e001801f01ae234c18840d78622047c06b812b05ae233406b95450ab2242c7d18f43204e06bc812412baa8a5d6cbb7811b05fa127c4668f451525047e188806728d2060a08bc0391a61041e0af8df682031f9c95f40ff8036409206bc57f1f45007e0018e5b0072122c7a181490a5e40a2001c01f00060032047c14909de062a017c88b2379003602c8dee8007003400f815b2b62003400f815b1776000c01788cd02e6023c6d887571b39023e0ae848901ae369a001cbbb02b6023c0178f910a0e01340018db11b86367c277857f03ca3884136862d29d2574a001c02f1f220214283800302ba04ac6cf810109de03fa080cf3100e636ba07fc0851f22122409581011b5e035e0a1849b000e1c1a001c08f005e047c2838d9f2c8e21ec0808e171b5e37040bb97670006537c3ed88512c39023e017808f1c1a05746dc84891b4e563c6c8826927ce1ca2047c02f011e05742838d611f22021407f8db11bb613bc06b8e210aba12b4b2694da81ff3e440428489025603fc039817081ff36bc277818e811f00bc04780ff1b62370c70c86bf1b3903feb2381170912063c2838d61020d023e70685071ac2023c0ca80731b6a03fc6de41958912591c0c7408f8a0e11fcbad808e828b01cc6dc411780e636d4a4d8d8c81ff34c400391e881cf170c0dd87d2805f557c2839057005e0c34aa2830b09c61b3466d80f10bdd012e70b8daf0a9a366a017c8cd02e6557c03380850a0e00bc70c8db11bb6121c134804b265238846ce8113022d00be46681732abe591c2838489005e039c07f818f028a06546d08d9104da22ba0cac7550a32219c4498bdc81ff0c34aa280ff09c500be186955f00ce0214089802f2a89045e0268925022d063e283904d1b5e15140c5c62f04d20d442309744822f0c2c186847f005e045a0b8cdb500963cc20b6c01b1c15056e0ad816d1b0a122c7058171075105f62be8e0e82e304a46d3416fab16213c3dc830e82db006c70641699c160e4c1f98da682bb15fc6dc415ba61e382c0a7c9fd1b0905162b88e068287126c42787b91aba369a085c49b109a1f0c14a95e52825041e70396cb0e5d0406244936f000e584a05fd30f1c15023e4668067010a041a00fc00d011e02fc0808bbb0216007a095c47f0c22157425c85b6823f3e440f24107823e20a207fc49f24bd00be0268a2d09c600d425c82f72aa1007e00f86c50725))) (q (ReplayFast.packedGroup 6 0x814a10862281af00e45bb8e9e819f3a5c62a8ea0816700c4006800326461edc3e185f70cea4d4c06780ca802b02840068003056200c405980152f2e234c0c190fb22060a247ed40b38142551403380850062003400193230f7e1eb44038273293a136c14082bb0442013cbcb85c72ab2057cb4d8034814300341a18031001a000c05080b2819709cc5d893230f7e224ca7186df0b86201c02c87d30576088c05f407180e20aea050c015001a028205fc9cf2af5028646990808063016405080311bdd028601882a7261e00c4a8c4093a48211ea018c0a1012600c4987800d0006006c6c082b71bd102c62458d8a814300c4705409398f600c47058093017e02140338093003611fc662804f24be1734006800305620284a4e8611020202c4bd8877d0886136c0af8fb129b1024e00d800d000637a4047c093009500c601880cb001a000c74e848b011e5e72067c2871d3d032e01880670196498c0068003293a0a0488382652315032e006800305625bb205fc00d00060ac400d8085009e0a92018d30f006102c602780671f22021408c8107269100c60068003006202c4bd38e77050a244c94740b1801a000c018801b01620ac406d90470552122447888ef04ca4eec56c84eb0ca2198423d40b18562411c73c80532a22023e01c888c80630034018907e809712246424031803600348408015801a000c2448cdb0ba600e4640400d8096005415f800d08a600c400ac0152d01012e006954280630ac4164400d8062114c006403382ba3812018c01b08a6383400a84530062327c6c240318912010400a8d5119b500b600d90fa8033006c85b401580620064001801501ce36e200ac031005a02fc00c80030066012c0478015086e109402084512a9636e46c291c904da1ac200ac04b002a023e095811e809716f4b3240338062006400184250066552c6dc8e050082054c0658e0e8067006cb6d8e050912037a018c019001a00b405f8019000600c40949609006500c605f8019000600c410f816c806300b405f801900062eec04780f90096087c018848b1b1100c610f8daf00623882025c0f92abe233482b80b102e6121caa284cf019e087c02540cf82c2044c17a94c9257a0382047c02d017e0064001827b011e5c64b32408f9c0a369c6cb966517e613bc257869f019d00b606b808f005a006400182ab2e82369c0b694b904ea1efc3db8db9027e361206bc003003200b404780d6823f1094aa5814f1c19035e06b8db51b4235fc6ed954702ea474c3db40d7ae8252e43db87c301ae5b6c6c281551b4d035e6be977f1b85023e02c802d017e00640018415011e006c06b811f1b4a37cc6e9963d08ce37d208fc425023e234c465411fae8252e43db84512292234c6df8dad2d6a385206bd681002b109400a408f805a006400180d7011e04c40208eb5023e3832098c019005a36e206bc0d701cf381ca758da681af370c6da8f311b7a5d0424480d6811f0164047802d017e00640018bbb1bde039c095ce0b028a5b6a073cf9109f60214240847b0c66203446680e72a89005600a966281bf00c46d340b1843e385a019c4252cca02c4707402d825602fc001802d1a0a1094465869f006500b609580bf0032000c5dd8041043e5d0401680df1b5e385c6c48269176d037e01684512e82006c09880278d3e009a016c451043e01040a18daf01be00b20a1d74100363ebc098ce1d1b5a122406b8e148257000c05f821f011e02fc00184251776552c095818d2cc904ae2c484fb084a415424084fb250e20349bd9662811f0aac04780191c0a382c6d3826b029605a424c88908253109410f954a81f3087c70940b18d3e02c206fc4392939023e00c8e050556000c00d96db003212240478da681af13d41a882690c5e1082067d4b90f7a219441e95b70a3502fe6e4801988a6000a00ac29f00ce005491d40038032372400c80031ff902ee7c8806708fa0214265949d25f21a2464540a19f22019c942804f010a4f5c92f87d128c6135ca518df7159e0c3418c80f9037d008623e926326c6005c010870f085e4b0c0c8400380060064bcb831081330594af140038032000c80f4019813200646f040998032003400c80030176381400d80a11b2e382c01f809881772eec00180191c0a02fc06780bb1b09033e70580cf1b0a051470640cf819e3614aaf80d6819f033c6c240bf8032037c05f411f9b720d1c70740a3a50a173405140df8032037a078c59f263103b60f98e0681bf27f470640a1816a094203ec13d165101b6768809a80a3006c87c401980a2016482e80192b6201b2028c01900da016400d80031776014403e90b5014207d402c90b12de23daa050c0ed08ba021402c83290142037c8e18ec881bf05cc02c93310f7e1edc68f8f6b0f5a452496184f91a8604c477f9041014e01340b380de81db07d402c832923863b2402c9331015b1ee442797612171028627d928b0ff101f600c806d1776000c028807d11a6115c7eb8f832de243fa03ecf91010a01f4961847d009e10ba03ec8d32ced014602c801b2b624cb400b8051217e34a41e64051a65a005c05087052b620164194847d238610bc21884bb096a167c8b1805125763294325931680db01b400c801b20fe01f40368e6f00721cb43dc884f091656e47dc407d80da016482e806d1cde000c00c806d20f2) (q (ReplayFast.packedGroup 6 0x576455d408b8916225444987c110a6530c04681a1093501ae02c848b0bee00cc0018a87000e015e024823b04ee17b41268281053a0a641b284a522b23294316826d007e231a019c0032df600ca025c061087e03dc93e85e905e211f48e18d71118a4a14923811d03c2303c8d98309248a18e43c08bcb0ad214ac3a2403380b200cc36790408067016400194071cfe00cc0fa848b00b202b402c80ef208100ce02c80030476020482090af022209d4462862d1dfe167c66e400984765e5c02485ed053a0a6469384a522b1001e0048006803b11f48e1922f2f5e16ec00e4007863601649878006803b210c794830b0bde49f2003c009216a007400480072016000c02e81f504da4d2ca3a81ab01f9001e0038215000500c63508d52803b002485a80090006501c0754009800606dc003c059001242bc02c8007003900361398014800f0164004800d0006501c244805d0c8207d424d884f0f721bbc0038801026a3cfa00fc5c725e9007600490b6801b4c3c004831b00120a9c02c80eb00130074004804b003a003400f90f9003e00740068fd9003a003400f910d003a00340048003006e007c244927d006256acbbd944104c258e439b93e32bce5672018c489000601242e38243057201ec1309440803f01ac001400980060074006803100124e8c7f0400980064e8c0188003280e002402b801d001a444c00f8ea702f2126c3ac94c080630024001801d001a00c401993a31fdd00ce00194072746054c0308eb122420c1421f403180064e8c0188003280e002402b801d001a39447f38297021500c600193a30006501c0048057003a00340188eab2b761bbc4268007282500c6001940700ae56ec377884d00021f0c06a4009803a00c40018061087e136c01b82f1006611fc0ce85b700121842019c01d001a4434018c0310912000ca03801d001a4e8c0508ea704c209dc31782951f6a5392018c003003a00349d18fd9003a02841309788803b000c03082f1009200748b58a8704664a7c99e831724fa4e5489697b12b09003600680330062022c88a8ea91fc65624a2e884f000220ea045c03100060034019806127da01a42cf808b13fa392a045c62b011609b4ab6408b93fa3a8a018c00d011602c4018408b80660034058808b0ae227f4726408b80065ed4136808a816309b400a408b80060184024934b0b3e48bc237927d030e10fa034c06126b9003603490fb00d2000c030843f09be49f4006863d00924fb40458fa9267a5d947d281532de656140698aa8811701a47ed80a104c20056ae987b9109e15fc24d845d08be0052034c0690066003437c80b1001a00cc03486f9016655e442787b9011a4b9c0508277055501a60348033016202ccabc884f109a1ee449a808d01165aa4285883e816727f405940b184c202860018061087e137c93e8037009208ec9f6807b0b2e171cad585ef03f60c2c08e80d90a2611bc923407b80c210fc26d82f1009256141ce81fd01b2048a034c00300c210fc26f927d001a18f40249371267a5d947d296f32b0a034c1068aa8801b0034158804b80065ed403d4033a996000a018c16f1fd1005600180492ba6054ca74400d8006018421f84df24fa0ac431e804904ce4dc499e97651f4a5bccac280c9122a07b457340038006003400a8de08007005402c8def0066121c00a8e070062000c23e8033091601a405d80be806300cc24380151c0e00cc24580bf0006012c0344003800612640194003802a381400a804f22da00cc22f845d001a000c01882730abd00ce0678059002a37bc0068003056201a40588033014211f405d80310c7a032c3b882fe817702140c484fb14f2134ca4e40a1802a3814058801502f900ce0348037014200cc94280ba816300c424d884f0ffa1ee4a4e8281034d01a600a806901ae122405840d780d2033e0068003006216bc05f406980d2016400a8def001a023c00140cb802a15dc70340bf802a3612050c01501d900ce00a803280d3383400ac069002a0282059c81d1c91012e94280370175005622b804b006200340018039002a2ddc087404b9f2202cc0278c9d079a012a059c031001a000c01c80152cee3154885404b8062003400193230f7e170c00a804b0211028611f801503f101a6b31801580d200e400a8059001a000c0188b771cfd01a6034800d000600c4139803901161ee442780150142039413140a180b2499424d4069801a000c01882730072022c3dc884f0142005402c85c700d202cc09b80371a3e1fe4857857f2b76054c22e962114fd02ce03480a10b8e013c0428015031202cc2c4928524c235e4a9c96d1247e127c18a92ba816700540068003006200e402c90b918aa42ba034c0a10b8e013c0068003006209cc01c808b0f72213c00a85f700b201a485b95790c825192034c00d000600c4139803901161ee442787bf0b86224c02c831b031218aca0c94e32af2032c24486df0ade0a2c21880bf266a228a00ac031001a000c050801500d202ccbcb955903224c8c3dc884f00722ddc754958b1d5902ce034800d00060054050803126461ee442787b70f864d4cabc97970c2e3a5a034c00d0006005401880a10166331423682c508d655642e397971a1a4c8c3db87c304e600e406b92630bc64d8c067806909161b549938ccf0ade05cc14088a3255a4cac3c081272692) (ReplayFast.packedGroup 6 0x428a022c003214100de00190088067000c68b402d800637ea00cc0031d1500560309332801b000c868400b8006404a003cfcb000701540038003002a016c005800d0066006c13286772221001e003800d0059001e003800d0066006c001805500ee006402b803700b2011415c81052206493c7c3405980ae01540068037000e0104019801b1e2e440c0a684872c25015e03b80190006005466d85e70bc25514003800d0066006c00580590206016c04280550c7a31ec27d84db09ae015c45593db281604e40b3923b29720fac1328281230d015e019801b001a01542f280150006001c020805b00163c5c1329577029a1efc3de88070fda183c8884007800e00cc00d800d210100660068018802b0034041400b8066003400d9027001a002c019801b0115003600a800d011e015a00ac07b0006015ca038079002a010424486ef203d003603d800300ae501c02e848903ea01a402086ef001901a60018057280e01740fa805900f61224003806927aa510203dc057012a023c02b800300f201ec00a80412ece501c7a1409580f201ec04a812d2b11025602c8003103e015a03dc07b00ae023c03d8079002a03f41f8925c80f701e402c80150006015ca03808500ee00cc31e8c7b2042402c67584fb19b655142f084db09ae01ec097902880f704e40a693db1db501e60018057280e01740fa808f1f45005602b8015011e001c001807b00af000c02b80770136025202bc07900ad026e2d880590016395c07e83f11d11025602b809500f301dc001972100164e6203bc07900ed022e3bc80028107002c0c2803280f301e402c80070106022c0059642812b000c02e800b1c91022e02b807900b2001c041c08f010501e6003807909a901f60ee84d680f301e4001800b280e590a03cc0790005015e02b800b8066000c03e80590016006c2d890b680fb002c03bc0330036001c1a9400b856e000c03b800b05c501de0058007056e1352005c003008e00cc11d827900161704a02869f25a257ea005c00b00aa1144885812f027a3e0a005c0550016022c245807d052a01da045c19b000e054c538407d80aa001cb0e907880ef213c42687b90f86479c044400b80aa001c03b8d57006609e402a848b000e213c42687fd0f8601f4317829515e2026c134800b1e96097c3b58167299d01de02a80071aae0154003884f109a1ee43e18ff5231205d475b40558116015422880768117001c7dc8055800e000c02a808b2df600cc001800700aa006c213966e8117001c001805500f35bec00a402d805a00ca01bc0330036177200cc059003200ce0018033056a00da028c2fb1782059c28440378066001c83f4033806e000c6418033018a00dc0018c830066590a01bc08b0066015c028800700b20b4c001805b0562017401b8095002a02847789081015a1ee442795bf00f102b600182b100ba001c16a40a18006016c003805104e63fd40a687bf0f7a201c3f680a10c1e420a050c0070b06420a04ac0150066022c04780568117001c019800300ae01eea038ffc8067122c2d7803280ef000c0fa85b11fad00ce001807700f616c41fc803300f701dcb7d800280f3001cbae407785ca00541369153043e07d424587b9109e5d8492e405180060ac4028406b80ba3e8a028c05d00a101a6003807880af001c7374051800e3ee2019c0071ff9005602c800720b9003622290ae800f003400180070036015c0288061002a01a401982650cee443a019c007001a00cc03b40698006001c006803300361c3200ac0070036000c00a800d00ba3f6202bc00d0006005402e8037000e006c028806900ae43e2034c00d0066000c00a805d000e006c0d98ea680a302f4006c00300a2532c006405780c20bc402483cc801b000c028801500ba00cc0d9805700d2003474b40698006005402e80331c91015e0018051002a01740d980331c8602c472e40518006005402e81f500ae003402c90af000e014400a80590006017401b80491a3e0f32028c0591cfe00ce0018069002a017400381b300f601ac019848b1022014203dc015000601740038033012901ae0038015006603fa034c0bd00670244001801500ba00cc03481b300d600341b3406b80d2000c00a805d036601ac00a901e80d702c4019406980b2122c00a85af2015015e02c8015201500ce2458003002a01742d78fa2802b000cb7d8014803f09dc056401580b2001c05c8003150e501c0038033002a08ec13b805700d20374bc285c72ab2007c96884ad05d601649f683d11c5101a60018007150e00cc00a805700d201aca0380b11c9d01a612480a080af00cc13b8003047600540358a87280e001c02b80b3294a5ebc0568ea480af501c1248c9b00123a9200ac0032df600cc001806900b2122c543800704da015c00a81f480af092402b406980d600cc0018a87000e01ec11d827701665294bd780ad00d23f7c2cf862d04da022c32240b3800601640358007016642f434e835e816701640359797216501ee00196fb0006001c124805900d642ca034c07b00d101ae00196fb00d502b6030843f01ee49f42f482f108fa470c9429247023a303c01595d0814308ec050406b80d6000ca0383548143501c02485ed053a0a641b284a5192e4562035c06b03ea17dc0198003047609dc316826d011619142cf958525a22a8c46a927f03ba)))) (q (q (ReplayFast.packedGroup 6 0x59d4022400f801602b4008863d04e602ac05d8013001e0084015979700f20a1c372880511320aec08c8221003a0112010c47d001609cc315805d0b1200b401c932324ee1efc3a387ad0f52059408580ea801f004431e80ab0176013c0058273015a18ac042800d0042001c0a995d324e61efc3dd80ed1126201c3d687cd2832167c007805b050e16b415d81d5044200d40889584801f001c31e80ab0176013c005802d050e16b415d800f03aa088410082eb05f606040584021801a18f4055800b04e618ac0cd805d005a00e499192771a621efc3a9874d1126201c3d69419050e16b407e94a72b9a462c0ec83c524a5004e008863d015602ec00580ad018a00840038013001a5e5c35280b70ef615ec0bf402b84e600b499187bf112603c4a0c40138016008400380c5002218f405580bb04e65ca40fb801305fe12b401697cf0d49008605680110c7a02ac05d800b04e6017401693230f7e224ca0c859f00264c640064013801602b400980c48023035c98780108027099401c849309da4eecabb80132741004606b800b010a02b405d8041004200ac13295770f7e1eb48b881d50022016c0238035005e00f407580412aee1efc3d686e511320b7c69780ed04fa01c403c8119087e0112038c5c1018d00f604284810c2203ac3f9810a805f02ec02095770f7e1eb4006805b04ca02b48b8800f01d64dac4c24011815a002c132800701760104abb87bf0f5a03ac09e82df01da09f454c801102ce046c0838a8c8023002c00380eb027a099405d80412aee1efc3d680ad05be03b413e8a99050e2b64016917103aa00440b581012b3900ae00580bb015a03142498041082a18bcabb87b72c6603aa010c0bb01ae002c056805d005a00840628493082a4eec27a80ea804302ec020800b015a0084b0480ed050e096c0754021815a002c02e802d024203ac008c26501760104abb87bf0f5a45c40ea800f0f761f343728805050e1704006819f029203b413e93e3000602c403880c080130184002c0110056002402e800480230014004805d007a0384016800b24ae0114010811e80130044004802b812e00b2008c009007a0ac45dd8005009e037c016826d0c5a014c01c928f0f7e1edc3dd88930f8645243e6802f018a1624baa96e509f60cd405880eb0c9612b425a864327ca02a4060802b002205cc0828a790f02173c100820304ee225c0e8402f8f8600b4a9780ea8013001401e96fb008a105c2488009001a0254017808f89de03aa004c62d01be0ac45dd8009114a03b4058820b0129001601e800704da0014005828524ae0114066808f001a270c04a411faad601e2066c00703664cf4006822102a6118a002c005005a023c04bc00d00720332047c03d009e470c23e800701c2037c058811b020e053454588d918e610ba002c26d000e0014006811f04da574c3de88650f7e224c316809704765c0c2cf808f0129047e00680b1007e03360938094812f49cc0764005800e038401e8005008a0b0c075408f8e0611943a68840807b02ec01e80618036035a01ec061043e002c02e802d008255a43db87c30f7e1eb44038273011e00f414294312a0e075c075825b024a05ec076816105f6315c15e81bd15390186020800700c2002cab487bf0f6e1eb4139943105de03aa030c061230601e2030c04100c2178c931915d012a1cb4316826d0f7e224c08f402fa8721d340174061803602ec06b8061043e0174b404061808a001c05d8041025900f600d80bb01ae02c403080cd025e087c005803d001a000c04b8094807b00f410f800b2ad21edc8a487c30f7e201c13980530b12192c07580a9078605cc095412f80c2014c0038ff50f6e1f0c8a4813b01d5025e1398096819b02c4030812f019a0312095c28502560af407683e7171d04be097821f001504be02980071f1a0312030c0bb00c204bc005924d008904be020806101ae011410f8007025b4f7c0754061825a00b402e8061008e558a096c02d294a035c03c80b10176168c10f8ce3000d009e23f804f0b9a497c0ad87d104f2009c9428cc328c6043c33884130ebe1f7a018c05d04765e5c018412b850a13da092c7fb0f860a148d681252a0d04a602e80be824f18b4136874d24ed048e0b094c4823f005c34e823d023e18942cf93af0c9207ec3a7827701d9047e31193af27e904363e6934c80db201415d405182ce202c17d82772e2212fc7c0957f021a0142025c46d0c7218dc9a48434803f1fac046400584765ebc00f804a8003125c14a8ba304da0014000806c823b09bcb4c40d1828e034205bc2b1016d046624796948223128c0af410f83fe4e6c101410b85be03b2001c003224904260018218820f000c0ef410380062e7a07fc0031a8103e60018cba81ef000c6a340ef800634ea076c003208903ae0018f7081cf000c68a40e580063532070c0031a65037e0018d3681bb000c66a40db800643b206cc0032035035e00190d681ab000c80a40d38006339a067c00321c1032e0018d388193000c86f40c58006434a05fc0031bf902f6001905a8177000c83540b980063b2a059c0031db102c60018f04815b000c86c40a180063dda04dc0031f99025600190da811f000c69a408b800632e2041c0031ee501ee0018f6880f3000c86a4077800643c2034c0032155016600190a480af000c85340558006) (q (ReplayFast.packedGroup 6 0x24009801d0189004e0038001001e00c4a03802d007203ac09e80890f6e45243df87ad1126005c00f800905622eec14f8045018a019c91d80130c5a09b40768e2328164b2c437401781d6003c018803301760ac45dd9407005a00e4000800701be04f404487bd10ca1fe40068141012900260078031280e00b401c80eb09ea002400b8417091a001c09e80e8802f00d402240098002003c07584f505622eec018932d2552008c00b817304da002499480ed01be02c4a388113024500260a38351001204ca01ec7f9001d00d600795b1000100ceb7a800e80630184000402f810a003a014c26d0069009613282870dca01b200ec00f000200cc00e93c7006600c401e802d08d6593c23f946900c6514c00880252952171c0d482050072011a012c031007a514c9e3802d08d6593c236946900c601940338025002e008c014824b008211fc19192b305ee048c071827f085600ba01ed3c728d2005c0338033006214b400d803d2c9e514c008808508f618dc021802d0072011c2e3804a808f022c6a280cb01ca052401a4043805a10bc9a4804181ce113c07f403d8a0214b40189453007a2eec06985b4807b4f1c019802d0a0214b4018946900ce005c021803d01de032c02a844f00820322021c501011601ec07c844f0082028201ed3c728d2019ca78801b0a0214b40189469002e00f407b8d450082036a01ed3c7005a00e46ae87bf11261404296803128d2005c139803d01be0384020c5b3086100f601892c90b3e4d9403b40358c5a5a1a019d453010a13a405580bb24c2162404284e909f651a40318067031211f4272923f0d7a02649588534803b2fcc04a8061001a1d3400e4031a8a6006c05580ba805f1ec40ff402b812a1d34030401d84da49c48de4015802a017200cc129017e0056a03800e800700b400e8001000612b406f8019001a02c407594bd09de0db401f80148033003c00d8c8301760064081808500064b0c0588061018a03ac139977080230994008401d805a003ca03801d005a003c0019407097a0004006800b00c2009eb948094803f3e44019401d80ea02ea00ad4dd0f7606940864003801e000c000801b190602ea009c25b269e0342001c0032f9e01e2001c04929ce497c009800f280e0174001809b01aa033c8b388950f82535c0414003809210bc2368433004e003c00097cf002a501c02e801d003e021c92f8001001e501c02e80150056016c61e8013281e479400180d704ce0084b41808c8057003ca03805d01ee037406991672286200200fc00f280e5f3c02484330b7610bc235800100ba016c04282130b36085c90494ad0d0601fc05380fb062e5d1c05281050a265be40b9957f0aca09842b7802b02a6007a015c9851e61007602d801d0b7630f4024808529f65e34061935500fe26cc10d9133042e5d1c05280af2df21e042e74027a996003a010c15913c1000e007940700d603640598153262d00060008002803b012439286ed179201fa00cc00f280e002a00ac0010006003c61e83210092575a009c04908fa10ba007c001003100263ee87db0f5a1ef402f94be800b000400d800280030024000802d00720014058800f002603ac9c887c50f72357400693d701765dfc00e96648003004c00a80bb00024c3c06b4015802a002400280b100025dfc06b801dae3203b200ad66f0c5e00241588bbb000a02c406f823b002a001c000977f01ae03b430685b900a200343e380ea802309b406c400980260adc0054005800a001c7fa87b70f8600240568497052a02740ba80ea801f035c0048001015900160098005003a004c0028053007e0044005917319f20a3c3e287c901ae1ee42e1800f01da5824062862f262a0252008c0df01c200440098009000a01bc05a80910002009c06b4011802202d4010802f0056002a017c2b7002500ae05d821f031a035a010c013000a0076006945f2979004600980110002035a009c00901590046002806f0025003e0ab811c800b0014007930f01750016007800501ae02ec01680950c5609b4103800d01e603b433a8030800b035c00280ac801f00b402e823b01be087c06b80b5001e011c13c82b117763dfca8980f522d24c449de82d10ed65d22007c04704f200340ac8081157a45a40214003803202b400780030022035c00e8073000d0076315801d01da027c062821f017609b401080452386105c058820f01d5008604f80c501c2415c46680eb02e64ca405882f5022612f4a93401d843e02ec8e180b101e60252008c003001e501c04280e101be007400880a30006003c00e8085280e00442de8120802309e4003802d01c2037c076826902a255c43df8827004200440904021999650141758747071e0252008c04f2386173492f87d1250a01f40874003801e02b40088007000601cc06b4003801e0044003800d280e054c010930f02425c6433d84c50006046c0838b4a8043003ca03802d001a004400394730f7a219405680ed0042497c25685810129008600680bb033e03aa008c00f001a501c01680ad0072007406b821f01760084076808f0022011420b848f089e03a403c81592f0a02c2008c02101da09dc10f80bb009e09b4a03802d0072038482b823905e603ac0fd81d500210086a038117005900760078faf280e004e98781208023052427795e10f7e1edc3d69337285e) (ReplayFast.packedGroup 3 0x7c0098057044a02f401c801b004a01a2015c01b0081009e009801f026e007400a8059005a01ec27a91c3017a105401c801b10664eec0344013a38600442408012803f007c8e1800b0056001c0188027001900ae028801d082e0004018800b001a0314015848d06b9014e00a8839005901468e1801f8002006c008c0390175003e00f800e80130024008404f80120bfa025c8d3001d012666d800e808f32740074043aa8a003a020c0092dda003a01cc00f001202aa017c02f2ae900dea4e800e80170024005403580123ff2019c2a3001d008e004827e802f002401b4013801e00bcaa28cdb293a233411580928013))) (q (ReplayFast.packedGroup 2 0x1e05c8003803e0114001804b0001000e00f8045000a000c01b82810012002c8c580788007003c0018006801f001401c80bb009a0054023801300020014004801d003e003c0248043006e28b401986850d1a00bc027802303d2045200ac0150211004e00991c3006a00e400f802b002d004e8e180270006) (q (ReplayFast.packedGroup 1 0x1401f800f005100163a68013000a15cc276917c800b002401d8c5680030014008800101c2037c01e40138016099c018400f8a0e0082004c01d0031) (ReplayFast.packedGroup 0 0x9500020034018800b0e9a000c1399729000e18b402940038006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37686 : (runProg 6 (evenMask 217) (s37686,get4 s37686 0) p37686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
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
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h36 h38 h44 h56 h72 h77 h82 h85 h103 h104 h108 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s37686 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,Z7647,(R u1 Z3 1)⟩,⟨(R u82 Z933 82),Z4478,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1643,Z5492,Z1643,Z1643⟩,⟨Z2656,(R Z6860 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3783,(R (R Z7752 u44 44) u108 108),(R (R Z192 u72 72) u100 100)⟩,⟨Z1148,Z4724,Z1148,Z1148⟩,⟨(R u101 Z1939 101),Z6016,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2834,Z7139,Z2834,Z2834⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4014 u8 8) u72 72),(R (R Z7824 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R u82 Z1353 82),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2313 101),(R (R Z6542 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7259,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z749,Z4242,Z749,Z749⟩,⟨Z1516,Z5116,Z1516,Z1516⟩,⟨Z2451,Z6738,Z2451,Z2451⟩,⟨Z3251,(R (R (R Z7378 u44 44) u77 77) u108 108),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3596,(R (R Z7668 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z989,(R Z4538 u56 56),Z989,Z989⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5601,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2696 u100 100),Z6881,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3825,(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨Z1193,(R (R Z4757 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z6194,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2906 u104 104) u128 128),(R (R (R Z7157 u44 44) u108 108) u128 128),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4046 u8 8) u72 72),Z7846,(R Z616 u108 108)⟩,⟨(R u91 Z1392 91),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2358,Z6578,Z2358,Z2358⟩,⟨(R Z3100 u128 128),Z7285,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z781,Z4288,Z781,Z781⟩,⟨Z1536,Z5163,Z1536,Z1536⟩,⟨Z2547,(R Z6768 u77 77),Z2547,Z2547⟩,⟨Z3280,(R Z7426 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3660,(R (R Z7698 u44 44) u108 108),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u82 Z1030 82),Z4624,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5748 u56 56),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2771,(R Z7064 u77 77),Z2771,Z2771⟩⟩,⟨⟨Z481,Z3868,Z7785,Z481⟩,⟨Z1229,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1229,Z1229⟩,⟨Z2163,(R (R (R Z6267 u44 44) u77 77) u108 108),Z2163,Z2163⟩,⟨(R u121 Z2935 121),(R Z7184 u77 77),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,Z4120,Z675,Z675⟩,⟨(R u91 Z1425 91),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R Z6614 u104 104),Z2382,Z2382⟩,⟨(R u121 Z3149 121),(R (R Z7335 u77 77) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z813,(R Z4356 u56 56),Z813,Z813⟩,⟨Z1552,Z5191,Z1552,Z1552⟩,⟨(R u82 Z2580 82),Z6790,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3380,Z7450,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,Z7736,(R u65 Z118 65)⟩,⟨Z1095,(R Z4680 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1882 37),(R Z5869 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2795,Z7114,Z2795,Z2795⟩⟩,⟨⟨Z508,(R (R Z3982 u8 8) u72 72),(R Z7805 u104 104),Z508⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4804 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z6456,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2952 57),Z7238,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z709,(R Z4176 u56 56),Z709,Z709⟩,⟨Z1500,Z5082,Z1500,Z1500⟩,⟨Z2424,(R (R (R Z6649 u44 44) u108 108) u128 128),Z2424,Z2424⟩,⟨Z3193,(R Z7358 u77 77),Z3193,Z3193⟩⟩,⟨⟨(R u82 Z911 82),Z4418,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1596 91),(R Z5427 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2623,(R (R Z6841 u44 44) u108 108),Z2623,Z2623⟩,⟨Z3456,Z7476,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R Z7652 u104 104),(R u1 Z9 1)⟩,⟨(R u27 Z938 27),(R Z4500 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1653,(R Z5504 u56 56),Z1653,Z1653⟩,⟨(R u36 Z2663 36),(R (R Z6865 u44 44) u108 108),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z3792,Z7756,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1154,Z4732,Z1154,Z1154⟩,⟨(R u37 Z1961 37),Z6130,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2845,(R Z7144 u128 128),Z2845,Z2845⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4022 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u91 Z1379 91),(R (R Z4842 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2332,Z6554,Z2332,Z2332⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7268 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z759,Z4252,Z759,Z759⟩,⟨Z1520,Z5129,Z1520,Z1520⟩,⟨Z2465,Z6745,Z2465,Z2465⟩,⟨(R Z3259 u128 128),(R (R (R (R Z7382 u44 44) u77 77) u108 108) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R (R (R Z7672 u44 44) u108 108) u128 128),(R u65 Z28 65)⟩,⟨(R Z1013 u18 18),Z4546,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1737 u38 38),(R Z5649 u56 56),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2700,Z7044,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z411 1),Z3837,(R Z7773 u104 104),(R u1 Z411 1)⟩,⟨(R Z1197 u85 85),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2109 121),(R Z6204 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2910 u104 104) u128 128),Z7161,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z628,Z4054,Z628,Z628⟩,⟨(R u27 Z1397 27),(R (R Z4882 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2366,Z6592,Z2366,Z2366⟩,⟨Z3105,(R Z7296 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z789,Z4304,Z789,Z789⟩,⟨Z1540,(R Z5174 u56 56),Z1540,Z1540⟩,⟨(R Z2563 u18 18),(R Z6773 u77 77),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3317,Z7432,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R (R Z7713 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1034,Z4648,Z1034,Z1034⟩,⟨(R u36 Z1822 36),Z5752,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2778 u38 38),(R (R Z7075 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z489,Z3879,Z7792,Z489⟩,⟨Z1238,(R (R Z4784 u8 8) u72 72),Z1238,Z1238⟩,⟨(R Z2167 u108 108),(R Z6286 u77 77),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2940 121),Z7193,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4131,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1429 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2392,(R Z6622 u104 104),Z2392,Z2392⟩,⟨Z3160,(R Z7339 u77 77),Z3160,Z3160⟩⟩,⟨⟨Z822,Z4364,Z822,Z822⟩,⟨(R u27 Z1559 27),Z5370,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2584,(R (R Z6822 u44 44) u108 108),Z2584,Z2584⟩,⟨Z3388,(R (R Z7454 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,(R Z7740 u128 128),(R u65 Z129 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R Z4696 u56 56),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u101 Z1890 101),Z5962,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,Z7122,Z2800,Z2800⟩⟩,⟨⟨Z512,(R (R Z3990 u8 8) u72 72),(R Z7810 u104 104),Z512⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4810 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,(R (R Z6466 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z7245,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z718 u70 70) u77 77),Z4184,(R (R Z718 u70 70) u77 77),(R (R Z718 u70 70) u77 77)⟩,⟨Z1504,Z5090,Z1504,Z1504⟩,⟨(R Z2432 u103 103),Z6660,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3203,(R (R Z7362 u77 77) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u82 Z918 82),Z4428,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1615,Z5441,Z1615,Z1615⟩,⟨Z2632,Z6846,Z2632,Z2632⟩,⟨Z3469,Z7481,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z7658,(R u1 Z16 1)⟩,⟨(R u91 Z967 91),Z4510,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1657 u128 128),Z5508,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2677,Z6869,Z2677,Z2677⟩⟩,⟨⟨Z300,Z3814,Z7761,Z300⟩,⟨(R u21 Z1160 21),(R (R Z4739 u8 8) u72 72),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1971 37),(R (R Z6141 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2855 u103 103),(R Z7149 u104 104),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z602,(R (R Z4028 u8 8) u72 72),(R (R (R Z7832 u44 44) u108 108) u128 128),Z602⟩,⟨(R u91 Z1383 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2345,Z6564,Z2345,Z2345⟩,⟨Z3052,(R (R Z7273 u44 44) u108 108),Z3052,Z3052⟩⟩,⟨⟨(R Z771 u77 77),Z4260,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1527,Z5136,Z1527,Z1527⟩,⟨(R (R (R Z2486 u104 104) u108 108) u128 128),Z6753,(R (R (R Z2486 u104 104) u108 108) u128 128),(R (R (R Z2486 u104 104) u108 108) u128 128)⟩,⟨Z3265,(R Z7386 u77 77),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,Z7680,(R u65 Z32 65)⟩,⟨(R u82 Z1019 82),Z4592,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1761 u100 100),Z5691,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 Z2729 101),Z7049,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R (R Z7777 u44 44) u108 108),(R u65 Z447 65)⟩,⟨Z1201,(R (R Z4768 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2138 u44 44),(R Z6246 u77 77),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2923 57),Z7170,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4080,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1401 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2371,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2371,Z2371⟩,⟨(R u57 Z3118 57),(R (R (R Z7300 u44 44) u77 77) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4316,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1544,Z5178,Z1544,Z1544⟩,⟨Z2568,(R Z6777 u77 77),Z2568,Z2568⟩,⟨Z3339,Z7439,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3692,(R (R (R Z7717 u44 44) u108 108) u128 128),Z88⟩,⟨(R u21 Z1046 21),(R Z4660 u56 56),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u36 Z1830 36),(R Z5849 u56 56),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2783,Z7079,Z2783,Z2783⟩⟩,⟨⟨Z497,Z3883,(R (R (R Z7797 u44 44) u104 104) u108 108),Z497⟩,⟨(R Z1248 u72 72),(R (R (R Z4795 u8 8) u56 56) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2181,Z6314,Z2181,Z2181⟩,⟨(R u121 Z2944 121),Z7198,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4146,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u21 Z1455 21),Z4988,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2407,(R (R Z6636 u44 44) u108 108),Z2407,Z2407⟩,⟨Z3174,(R Z7349 u77 77),Z3174,Z3174⟩⟩,⟨⟨(R Z828 u72 72),Z4378,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1571 27),Z5403,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2588,Z6829,Z2588,Z2588⟩,⟨Z3432,(R (R Z7467 u104 104) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3756,(R Z7744 u104 104),(R u36 Z161 36)⟩,⟨Z1110,(R Z4710 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1898 101),Z5993,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,Z7131,Z2804,Z2804⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z3995 u8 8) u72 72),(R (R Z7814 u104 104) u128 128),(R u91 Z541 91)⟩,⟨(R Z1331 u18 18),(R (R Z4815 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u37 Z2287 37),(R (R Z6506 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2976 121),(R (R Z7250 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u70 70),Z4206,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1508,(R Z5098 u56 56),Z1508,Z1508⟩,⟨Z2437,(R Z6688 u128 128),Z2437,Z2437⟩,⟨(R Z3207 u128 128),(R (R (R (R Z7370 u44 44) u77 77) u104 104) u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u82 Z924 82),Z4448,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1626,Z5461,Z1626,Z1626⟩,⟨Z2644,Z6850,Z2644,Z2644⟩,⟨Z3508,(R (R Z7636 u44 44) u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7663 u104 104),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z4526,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5587,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2686,Z6876,Z2686,Z2686⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3820,(R Z7765 u128 128),(R (R Z322 u5 5) u8 8)⟩,⟨Z1181,(R (R Z4753 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u36 Z2016 36),Z6154,(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨Z2886,(R (R Z7153 u44 44) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z612,(R (R Z4038 u8 8) u72 72),Z7837,Z612⟩,⟨(R u91 Z1388 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2353 u38 38),(R (R Z6573 u44 44) u108 108),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3076 u44 44),(R (R (R Z7277 u44 44) u108 108) u128 128),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z776 u77 77),Z4272,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1531,Z5145,Z1531,Z1531⟩,⟨(R u121 Z2525 121),Z6758,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,(R Z7393 u77 77),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3635,Z7693,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u82 Z1026 82),(R Z4608 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u36 Z1773 36),Z5736,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u101 Z2740 101),(R Z7058 u77 77),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z472,Z3861,(R (R (R Z7781 u44 44) u108 108) u128 128),Z472⟩,⟨Z1212,(R (R Z4775 u8 8) u72 72),Z1212,Z1212⟩,⟨Z2152,(R (R Z6262 u77 77) u104 104),Z2152,Z2152⟩,⟨(R u121 Z2931 121),(R Z7179 u77 77),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,⟨(R u91 Z1421 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2378,(R Z6606 u104 104),Z2378,Z2378⟩,⟨(R u121 Z3138 121),(R Z7304 u77 77),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z806,Z4342,Z806,Z806⟩,⟨Z1548,(R Z5187 u56 56),Z1548,Z1548⟩,⟨(R u82 Z2574 82),(R (R Z6786 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3373,(R (R Z7446 u44 44) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3713,Z7727,(R u1 Z101 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4668,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5853 u56 56),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨Z2791,(R Z7110 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z501,(R (R Z3974 u8 8) u72 72),(R (R (R Z7801 u44 44) u104 104) u108 108),Z501⟩,⟨(R Z1252 u72 72),(R (R Z4799 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2195 u44 44),Z6338,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2948 57),(R Z7230 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u6 Z689 6),Z4162,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R Z1495 u85 85),Z5067,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2415,(R (R Z6640 u44 44) u108 108),Z2415,Z2415⟩,⟨Z3181,(R (R Z7354 u77 77) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4400,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1586 91),Z5409,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2616,Z6835,Z2616,Z2616⟩,⟨Z3443,(R (R Z7471 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3775,(R (R Z7748 u44 44) u108 108),(R Z188 u72 72)⟩,⟨(R u82 Z1134 82),(R Z4718 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1903 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2827 u56 56),Z7135,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4002 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),(R u91 Z550 91)⟩,⟨(R u82 Z1348 82),(R (R Z4825 u8 8) u72 72),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u37 Z2296 37),Z6534,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2980 121),Z7254,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z733,Z4226,Z733,Z733⟩,⟨Z1512,Z5103,Z1512,Z1512⟩,⟨Z2444,(R Z6706 u128 128),Z2444,Z2444⟩,⟨Z3211,(R (R Z7374 u77 77) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z929 82),Z4464,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1631,(R Z5477 u56 56),Z1631,Z1631⟩,⟨Z2649,(R Z6855 u128 128),Z2649,Z2649⟩,⟨Z3515,Z7643,Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7648,(R u1 Z5 1)⟩,⟨(R u82 Z934 82),Z4480,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1644,Z5493,Z1644,Z1644⟩,⟨(R u36 Z2657 36),(R Z6861 u104 104),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3784,(R (R (R Z7753 u44 44) u108 108) u128 128),(R (R Z193 u72 72) u100 100)⟩,⟨(R u21 Z1150 21),Z4726,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z1957 u70 70) u104 104),Z6018,(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2837,Z7140,Z2837,Z2837⟩⟩,⟨⟨Z560,(R (R Z4016 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),Z560⟩,⟨Z1356,(R (R Z4836 u8 8) u72 72),Z1356,Z1356⟩,⟨(R u101 Z2316 101),(R (R Z6544 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7262,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z755,Z4244,Z755,Z755⟩,⟨Z1517,Z5124,Z1517,Z1517⟩,⟨Z2455,(R Z6740 u104 104),Z2455,Z2455⟩,⟨Z3252,(R (R (R Z7379 u44 44) u77 77) u108 108),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3598,(R (R Z7669 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z995,(R Z4540 u56 56),Z995,Z995⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5604 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2697 u100 100),(R Z6883 u128 128),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3830,(R Z7770 u104 104),(R (R Z350 u72 72) u103 103)⟩,⟨Z1194,(R (R Z4759 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z6196,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2907 u128 128),Z7158,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4048 u8 8) u72 72),Z7849,(R Z617 u108 108)⟩,⟨(R u91 Z1393 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2361,Z6586,Z2361,Z2361⟩,⟨(R (R Z3101 u108 108) u128 128),Z7287,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z783,Z4292,Z783,Z783⟩,⟨Z1537,Z5165,Z1537,Z1537⟩,⟨Z2553,(R Z6769 u77 77),Z2553,Z2553⟩,⟨Z3283,(R (R Z7427 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,Z7703,(R u1 Z44 1)⟩,⟨(R u82 Z1031 82),Z4628,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R Z1815 u100 100),(R Z5749 u56 56),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7070,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z482,Z3873,Z7787,Z482⟩,⟨Z1232,(R (R Z4781 u8 8) u72 72),Z1232,Z1232⟩,⟨(R Z2164 u108 108),(R (R (R Z6268 u44 44) u77 77) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2937 121),(R (R Z7187 u77 77) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u6 Z676 6),Z4124,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨(R u91 Z1426 91),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2385,(R Z6616 u104 104),Z2385,Z2385⟩,⟨(R u121 Z3150 121),(R (R (R Z7336 u44 44) u77 77) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z815,Z4358,Z815,Z815⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨Z2581,Z6791,Z2581,Z2581⟩,⟨Z3382,Z7451,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3743,Z7737,(R u65 Z125 65)⟩,⟨(R u21 Z1097 21),Z4684,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1883 37),(R Z5870 u56 56),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2796,Z7118,Z2796,Z2796⟩⟩,⟨⟨Z509,(R (R Z3984 u8 8) u72 72),(R Z7806 u104 104),Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4806 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),Z6458,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2953 57),(R (R Z7241 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,Z4178,Z710,Z710⟩,⟨Z1501,(R Z5084 u56 56),Z1501,Z1501⟩,⟨Z2427,(R (R (R Z6650 u44 44) u108 108) u128 128),Z2427,Z2427⟩,⟨Z3194,(R Z7359 u77 77),Z3194,Z3194⟩⟩,⟨⟨(R u82 Z913 82),Z4420,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1597 91),Z5431,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2626,Z6842,Z2626,Z2626⟩,⟨Z3460,Z7477,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R (R Z7653 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4502,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1654 u128 128),(R Z5505 u56 56),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u36 Z2667 36),(R (R Z6866 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3810,Z7757,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨Z1155,(R (R Z4733 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u37 Z1962 37),Z6134,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2847,(R (R (R Z7145 u44 44) u104 104) u108 108),Z2847,Z2847⟩⟩,⟨⟨Z592,(R (R Z4023 u8 8) u72 72),(R (R (R Z7829 u44 44) u108 108) u128 128),Z592⟩,⟨(R u91 Z1380 91),(R (R Z4843 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2339,Z6556,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7270 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z760,Z4254,Z760,Z760⟩,⟨Z1524,Z5131,Z1524,Z1524⟩,⟨(R (R (R Z2482 u104 104) u108 108) u128 128),Z6746,(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R (R Z2482 u104 104) u108 108) u128 128)⟩,⟨(R Z3260 u128 128),(R Z7383 u77 77),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,Z7673,(R u65 Z29 65)⟩,⟨Z1014,Z4548,Z1014,Z1014⟩,⟨Z1755,Z5656,Z1755,Z1755⟩,⟨(R u37 Z2703 37),(R Z7045 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u1 Z415 1),Z3839,(R Z7774 u104 104),(R u1 Z415 1)⟩,⟨(R Z1198 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2112,(R (R Z6205 u44 44) u108 108),Z2112,Z2112⟩,⟨(R (R Z2911 u104 104) u128 128),Z7164,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z630,Z4060,Z630,Z630⟩,⟨(R u27 Z1398 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,Z6594,Z2367,Z2367⟩,⟨(R u57 Z3106 57),(R Z7297 u77 77),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z793,Z4308,Z793,Z793⟩,⟨Z1541,Z5175,Z1541,Z1541⟩,⟨(R Z2564 u18 18),(R Z6774 u77 77),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3321,Z7434,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,(R (R Z7714 u44 44) u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1035,Z4652,Z1035,Z1035⟩,⟨(R u36 Z1824 36),(R Z5792 u56 56),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7076,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z491,Z3880,(R Z7793 u128 128),Z491⟩,⟨Z1240,(R (R Z4785 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2168,(R (R Z6290 u77 77) u128 128),Z2168,Z2168⟩,⟨(R u121 Z2941 121),(R Z7194 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z681,Z4132,Z681,Z681⟩,⟨(R u91 Z1430 91),Z4912,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,(R Z6624 u104 104),Z2401,Z2401⟩,⟨Z3166,(R Z7343 u77 77),Z3166,Z3166⟩⟩,⟨⟨(R Z824 u72 72),Z4366,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1560 27),Z5372,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u82 Z2585 82),Z6823,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3390,(R (R (R Z7461 u44 44) u104 104) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3750,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u65 Z130 65)⟩,⟨(R u21 Z1104 21),Z4700,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1891 101),Z5970,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,Z7128,Z2801,Z2801⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3991 u8 8) u72 72),(R (R Z7811 u104 104) u128 128),(R u27 Z518 27)⟩,⟨Z1307,(R (R Z4811 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2276,(R (R Z6468 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z7246,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z719 u70 70) u77 77),Z4192,(R (R Z719 u70 70) u77 77),(R (R Z719 u70 70) u77 77)⟩,⟨Z1505,Z5091,Z1505,Z1505⟩,⟨(R Z2433 u103 103),Z6666,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3204,(R (R (R Z7363 u44 44) u77 77) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R u82 Z920 82),Z4436,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1620,Z5443,Z1620,Z1620⟩,⟨Z2639,(R Z6847 u128 128),Z2639,Z2639⟩,⟨Z3470,(R Z7482 u128 128),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z4512,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1658 u128 128),(R Z5538 u56 56),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2678,Z6871,Z2678,Z2678⟩⟩,⟨⟨Z317,Z3816,(R Z7762 u128 128),Z317⟩,⟨(R u21 Z1161 21),(R (R Z4744 u8 8) u72 72),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1972 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2856 u103 103),(R Z7150 u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z603,(R (R Z4032 u8 8) u72 72),Z7834,Z603⟩,⟨(R u91 Z1384 91),(R (R Z4848 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2348,(R Z6566 u128 128),Z2348,Z2348⟩,⟨(R Z3073 u44 44),(R (R Z7274 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z772 u77 77),Z4264,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1528,Z5137,Z1528,Z1528⟩,⟨(R (R (R Z2487 u104 104) u108 108) u128 128),Z6754,(R (R (R Z2487 u104 104) u108 108) u128 128),(R (R (R Z2487 u104 104) u108 108) u128 128)⟩,⟨Z3267,(R (R Z7387 u77 77) u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,Z7688,(R u65 Z33 65)⟩,⟨Z1021,Z4596,Z1021,Z1021⟩,⟨(R Z1762 u100 100),(R Z5704 u56 56),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2732 101),Z7050,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z455 u77 77),Z3858,(R (R Z7778 u44 44) u108 108),(R Z455 u77 77)⟩,⟨Z1202,(R (R Z4769 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2140 u44 44),(R Z6254 u77 77),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2926 57),(R Z7173 u77 77),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4088,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1402 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2374,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R Z7301 u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4322,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1545,(R Z5179 u56 56),Z1545,Z1545⟩,⟨Z2570,(R (R Z6778 u77 77) u128 128),Z2570,Z2570⟩,⟨Z3341,Z7440,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3694,Z7719,(R u1 Z89 1)⟩,⟨(R u21 Z1051 21),Z4662,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u36 Z1831 36),Z5850,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2786,Z7107,Z2786,Z2786⟩⟩,⟨⟨Z498,Z3891,(R (R (R Z7798 u44 44) u104 104) u108 108),Z498⟩,⟨Z1249,(R (R Z4796 u8 8) u72 72),Z1249,Z1249⟩,⟨Z2185,(R Z6318 u104 104),Z2185,Z2185⟩,⟨(R u121 Z2945 121),Z7227,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u6 Z686 6),Z4148,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1470,Z5061,Z1470,Z1470⟩,⟨Z2411,(R (R Z6637 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3175,(R Z7350 u77 77),Z3175,Z3175⟩⟩,⟨⟨(R Z829 u72 72),Z4380,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1580 91),(R Z5404 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2594,Z6830,Z2594,Z2594⟩,⟨Z3433,(R (R Z7468 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3757,(R Z7745 u104 104),(R Z162 u8 8)⟩,⟨(R u6 Z1111 6),(R Z4712 u56 56),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u101 Z1899 101),Z5994,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,Z7132,Z2805,Z2805⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z3996 u8 8) u72 72),(R (R Z7817 u104 104) u128 128),(R u91 Z544 91)⟩,⟨(R u82 Z1344 82),(R (R Z4819 u8 8) u72 72),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2290 37),(R (R Z6507 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2977 121),Z7251,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,Z4210,Z724,Z724⟩,⟨Z1509,Z5099,Z1509,Z1509⟩,⟨Z2438,Z6692,Z2438,Z2438⟩,⟨(R Z3208 u128 128),(R (R Z7371 u77 77) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u82 Z925 82),(R Z4454 u56 56),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1627,Z5462,Z1627,Z1627⟩,⟨Z2645,Z6851,Z2645,Z2645⟩,⟨Z3509,Z7637,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7664 u104 104),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4528,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5591,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2688,(R Z6877 u128 128),Z2688,Z2688⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3822,Z7766,(R (R Z323 u5 5) u8 8)⟩,⟨Z1182,(R (R Z4754 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6156,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2889,(R (R Z7154 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4040 u8 8) u72 72),(R Z7839 u128 128),(R Z613 u108 108)⟩,⟨(R u91 Z1389 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2354 u38 38),(R (R Z6574 u44 44) u108 108),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3077 u44 44),Z7279,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z777,Z4280,Z777,Z777⟩,⟨Z1532,Z5146,Z1532,Z1532⟩,⟨(R u121 Z2529 121),Z6761,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3274,(R (R Z7394 u77 77) u128 128),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,Z7694,(R u1 Z37 1)⟩,⟨(R u82 Z1027 82),Z4612,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1811,Z5737,Z1811,Z1811⟩,⟨(R Z2748 u85 85),(R Z7059 u77 77),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z475,Z3862,Z7782,Z475⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4776 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2160,(R (R Z6264 u77 77) u104 104),Z2160,Z2160⟩,⟨(R u121 Z2932 121),(R (R Z7180 u77 77) u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z672,(R Z4108 u56 56),Z672,Z672⟩,⟨(R u91 Z1422 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2379,(R Z6608 u104 104),Z2379,Z2379⟩,⟨(R u121 Z3142 121),(R Z7332 u77 77),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z807,Z4352,Z807,Z807⟩,⟨Z1549,(R Z5188 u56 56),Z1549,Z1549⟩,⟨(R u82 Z2577 82),Z6787,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3375,Z7447,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z7733 u104 104),(R u65 Z115 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4670,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u36 Z1842 36) u44 44),Z5854,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2792,(R (R Z7111 u44 44) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z504,(R (R Z3976 u8 8) u72 72),(R (R (R (R Z7802 u44 44) u104 104) u108 108) u128 128),Z504⟩,⟨(R Z1253 u72 72),(R (R Z4800 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2207,(R Z6346 u128 128),Z2207,Z2207⟩,⟨(R u57 Z2949 57),(R (R Z7231 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z690,Z4164,Z690,Z690⟩,⟨(R Z1496 u77 77),Z5071,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2418,(R (R Z6642 u44 44) u108 108),Z2418,Z2418⟩,⟨Z3182,(R (R (R Z7355 u44 44) u77 77) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4408 u56 56),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1590 91),(R Z5412 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2618,Z6837,Z2618,Z2618⟩,⟨Z3446,(R (R Z7472 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3776,(R (R Z7749 u44 44) u108 108),(R (R Z189 u72 72) u100 100)⟩,⟨Z1136,(R Z4719 u56 56),Z1136,Z1136⟩,⟨(R (R u101 Z1904 101) u103 103),Z6006,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R Z2828 u56 56),(R Z7136 u128 128),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4004 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),(R u91 Z554 91)⟩,⟨(R u82 Z1350 82),(R (R Z4826 u8 8) u72 72),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u101 Z2304 101),Z6536,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2981 121),Z7255,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z735,Z4228,Z735,Z735⟩,⟨Z1513,Z5109,Z1513,Z1513⟩,⟨Z2445,(R Z6710 u128 128),Z2445,Z2445⟩,⟨Z3219,(R (R Z7375 u77 77) u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u82 Z930 82),Z4468,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1634,Z5479,Z1634,Z1634⟩,⟨(R u36 Z2650 36),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,⟨Z3517,(R Z7644 u104 104),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7649,(R u1 Z6 1)⟩,⟨(R u82 Z935 82),Z4488,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1646,(R Z5499 u56 56),Z1646,Z1646⟩,⟨(R u36 Z2661 36),(R (R Z6863 u44 44) u108 108),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3786,Z7754,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1151 21),Z4728,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1959 37),Z6110,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2839,Z7142,Z2839,Z2839⟩⟩,⟨⟨Z565,(R (R Z4018 u8 8) u72 72),(R (R (R Z7826 u44 44) u108 108) u128 128),Z565⟩,⟨(R u27 Z1377 27),(R (R Z4838 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2325 u77 77),Z6550,(R Z2325 u77 77),(R Z2325 u77 77)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z757,Z4246,Z757,Z757⟩,⟨Z1518,Z5125,Z1518,Z1518⟩,⟨(R Z2456 u44 44),(R (R Z6741 u44 44) u108 108),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3257,(R (R (R Z7380 u44 44) u77 77) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3602,(R (R Z7670 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1008,Z4542,Z1008,Z1008⟩,⟨Z1712,Z5606,Z1712,Z1712⟩,⟨(R Z2698 u100 100),Z7042,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z352 u103 103),Z3833,(R Z7771 u104 104),(R Z352 u103 103)⟩,⟨(R Z1195 u85 85),(R (R Z4761 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u121 Z2102 121),Z6200,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2908 u104 104),Z7159,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z621,Z4051,(R Z7850 u128 128),Z621⟩,⟨Z1394,(R (R Z4876 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2362,Z6588,Z2362,Z2362⟩,⟨(R Z3102 u108 108),Z7288,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z784,Z4296,Z784,Z784⟩,⟨Z1538,Z5171,Z1538,Z1538⟩,⟨Z2558,(R Z6770 u77 77),Z2558,Z2558⟩,⟨(R Z3288 u56 56),Z7428,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R (R (R Z7705 u44 44) u104 104) u108 108),(R u65 Z63 65)⟩,⟨Z1032,(R Z4636 u56 56),Z1032,Z1032⟩,⟨(R u36 Z1819 36),Z5750,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7071,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z485,Z3874,Z7789,Z485⟩,⟨Z1234,(R (R Z4782 u8 8) u72 72),Z1234,Z1234⟩,⟨(R Z2165 u108 108),(R Z6276 u77 77),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2938 121),Z7191,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z678,Z4126,Z678,Z678⟩,⟨(R u91 Z1427 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2388,(R Z6618 u104 104),Z2388,Z2388⟩,⟨Z3155,(R Z7337 u77 77),Z3155,Z3155⟩⟩,⟨⟨Z816,Z4360,Z816,Z816⟩,⟨(R u27 Z1554 27),(R Z5294 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u82 Z2582 82),Z6819,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3384,(R Z7452 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3746,Z7738,(R u65 Z126 65)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4688,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u37 Z1885 37),(R Z5871 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,Z7119,Z2797,Z2797⟩⟩,⟨⟨Z510,(R (R Z3986 u8 8) u72 72),(R (R Z7807 u104 104) u128 128),Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4807 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),(R Z6462 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2954 57),Z7242,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z713,Z4180,Z713,Z713⟩,⟨Z1502,Z5088,Z1502,Z1502⟩,⟨(R Z2429 u103 103),(R (R (R Z6652 u44 44) u108 108) u128 128),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3201,(R Z7360 u77 77),Z3201,Z3201⟩⟩,⟨⟨(R u82 Z914 82),Z4422,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u91 Z1598 91),Z5432,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2627,Z6843,Z2627,Z2627⟩,⟨Z3463,(R Z7478 u128 128),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7654,(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4504,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1655 u128 128),Z5506,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2674,(R (R Z6867 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3811,(R Z7758 u128 128),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1157,(R (R Z4736 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u37 Z1969 37),(R Z6138 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2850,(R Z7146 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z593,(R (R Z4024 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),Z593⟩,⟨(R u91 Z1381 91),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2341,Z6558,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7271 u104 104) u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z768,Z4256,Z768,Z768⟩,⟨Z1525,Z5132,Z1525,Z1525⟩,⟨(R (R Z2483 u104 104) u108 108),Z6749,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨(R Z3262 u128 128),(R Z7384 u77 77),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,Z7674,(R u65 Z30 65)⟩,⟨(R u82 Z1016 82),Z4550,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1759 u100 100),(R Z5659 u56 56),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7046 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u65 Z434 65),Z3840,(R (R Z7775 u104 104) u128 128),(R u65 Z434 65)⟩,⟨Z1199,(R (R Z4766 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2117,(R (R Z6207 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2915 57),Z7165,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,⟨(R u27 Z1399 27),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,Z6596,Z2368,Z2368⟩,⟨(R u57 Z3111 57),(R Z7298 u77 77),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z796,Z4312,Z796,Z796⟩,⟨Z1542,Z5176,Z1542,Z1542⟩,⟨(R Z2565 u18 18),(R Z6775 u77 77),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3326,(R (R Z7437 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R (R Z7715 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1040,Z4656,Z1040,Z1040⟩,⟨(R u36 Z1825 36),(R Z5847 u56 56),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2780,Z7077,Z2780,Z2780⟩⟩,⟨⟨Z492,Z3881,Z7794,Z492⟩,⟨Z1242,(R (R Z4787 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2169 u108 108),Z6304,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2942 121),(R (R Z7195 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u6 Z682 6),Z4140,(R u6 Z682 6),(R u6 Z682 6)⟩,⟨Z1446,Z4914,Z1446,Z1446⟩,⟨Z2404,(R (R Z6626 u104 104) u128 128),Z2404,Z2404⟩,⟨Z3172,(R (R (R Z7346 u44 44) u77 77) u108 108),Z3172,Z3172⟩⟩,⟨⟨(R Z825 u72 72),Z4368,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1565 27),(R Z5399 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u82 Z2586 82),Z6824,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3415,(R Z7462 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z139,Z3752,(R Z7742 u104 104),Z139⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4704,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u101 Z1892 101),Z5982,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,(R Z7129 u104 104),Z2802,Z2802⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3992 u8 8) u72 72),(R Z7812 u104 104),(R u27 Z522 27)⟩,⟨(R Z1329 u18 18),(R (R Z4812 u8 8) u72 72),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2278 37),Z6478,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),Z7248,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z4198,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1506,Z5093,Z1506,Z1506⟩,⟨(R Z2434 u103 103),(R Z6670 u128 128),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨(R Z3205 u128 128),(R Z7366 u77 77),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u82 Z921 82),Z4442,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1621,Z5452,Z1621,Z1621⟩,⟨Z2641,(R Z6848 u104 104),Z2641,Z2641⟩,⟨Z3472,(R Z7485 u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R Z7661 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z973 91),Z4520,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5581 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2680,Z6874,Z2680,Z2680⟩⟩,⟨⟨Z319,Z3817,Z7763,Z319⟩,⟨(R u21 Z1164 21),(R (R Z4751 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1973 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2857 u103 103),(R (R Z7151 u104 104) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z605,(R (R (R Z4034 u8 8) u56 56) u72 72),Z7835,Z605⟩,⟨(R u91 Z1385 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2350 u38 38),(R Z6570 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3074,(R (R Z7275 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R Z773 u77 77),Z4268,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1529,Z5141,Z1529,Z1529⟩,⟨(R u57 Z2490 57),(R Z6756 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3268,(R Z7390 u77 77),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,(R (R Z7690 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1022,Z4600,Z1022,Z1022⟩,⟨Z1763,(R Z5734 u56 56),Z1763,Z1763⟩,⟨(R u101 Z2734 101),(R Z7053 u77 77),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z459,Z3859,(R (R Z7779 u44 44) u108 108),Z459⟩,⟨Z1203,(R (R Z4770 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2148,(R Z6256 u77 77),Z2148,Z2148⟩,⟨(R u57 Z2929 57),(R Z7177 u77 77),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4094,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1403 27),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2376,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2376,Z2376⟩,⟨(R u121 Z3136 121),(R Z7302 u77 77),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4326,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1546,Z5180,Z1546,Z1546⟩,⟨(R u82 Z2571 82),Z6782,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3353,Z7441,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3696,Z7720,(R u1 Z99 1)⟩,⟨(R u21 Z1053 21),Z4664,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u36 Z1834 36),Z5851,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2788,Z7108,Z2788,Z2788⟩⟩,⟨⟨Z499,(R (R Z3895 u8 8) u72 72),(R (R (R Z7799 u44 44) u104 104) u108 108),Z499⟩,⟨(R Z1250 u72 72),(R (R Z4797 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2193 u44 44),(R Z6320 u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2946,Z7228,Z2946,Z2946⟩⟩,⟨⟨Z687,Z4156,Z687,Z687⟩,⟨Z1477,Z5065,Z1477,Z1477⟩,⟨Z2412,(R (R Z6638 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3178,(R Z7351 u77 77),Z3178,Z3178⟩⟩,⟨⟨Z830,Z4388,Z830,Z830⟩,⟨(R u91 Z1584 91),Z5405,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2600,(R (R Z6832 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3437,(R (R Z7469 u44 44) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z175,Z3760,(R Z7746 u104 104),Z175⟩,⟨(R u6 Z1115 6),(R Z4714 u56 56),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u101 Z1901 101),Z5995,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,Z7133,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3998 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),(R u91 Z546 91)⟩,⟨Z1345,(R (R (R Z4822 u8 8) u56 56) u72 72),Z1345,Z1345⟩,⟨(R u37 Z2291 37),(R (R Z6508 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2978 121),Z7252,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,Z4212,Z726,Z726⟩,⟨Z1510,Z5100,Z1510,Z1510⟩,⟨Z2439,(R Z6698 u128 128),Z2439,Z2439⟩,⟨Z3209,(R (R Z7372 u77 77) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u82 Z926 82),(R Z4456 u56 56),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1628,Z5463,Z1628,Z1628⟩,⟨Z2646,Z6853,Z2646,Z2646⟩,⟨Z3510,Z7638,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7665 u104 104),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z4532,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5594 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2691,Z6879,Z2691,Z2691⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3823,(R Z7767 u128 128),(R (R Z324 u5 5) u8 8)⟩,⟨Z1183,(R (R Z4755 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u57 Z2067 57),Z6162,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2892,(R (R Z7155 u44 44) u108 108),Z2892,Z2892⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4042 u8 8) u72 72),Z7840,(R Z614 u108 108)⟩,⟨(R u91 Z1390 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2355 u38 38),(R (R Z6575 u44 44) u108 108),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3093,Z7280,Z3093,Z3093⟩⟩,⟨⟨Z778,Z4284,Z778,Z778⟩,⟨Z1533,Z5159,Z1533,Z1533⟩,⟨Z2537,Z6762,Z2537,Z2537⟩,⟨Z3276,(R Z7395 u77 77),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7695,(R u1 Z39 1)⟩,⟨(R u82 Z1028 82),Z4616,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5740,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2753,(R (R (R Z7061 u44 44) u77 77) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z478,Z3863,Z7783,Z478⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4777 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2161,(R (R (R Z6265 u44 44) u77 77) u108 108),Z2161,Z2161⟩,⟨(R u121 Z2933 121),(R (R (R Z7181 u44 44) u77 77) u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u6 Z673 6),Z4112,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u91 Z1423 91),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2380,(R Z6610 u104 104),Z2380,Z2380⟩,⟨(R u121 Z3143 121),(R Z7333 u77 77),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z809,(R Z4354 u56 56),Z809,Z809⟩,⟨Z1550,(R Z5189 u56 56),Z1550,Z1550⟩,⟨Z2578,Z6788,Z2578,Z2578⟩,⟨Z3376,Z7448,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R (R Z7734 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4672,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1879 37),(R Z5857 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2793,Z7112,Z2793,Z2793⟩⟩,⟨⟨Z506,(R (R Z3978 u8 8) u72 72),(R Z7803 u104 104),Z506⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4801 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,Z6452,Z2211,Z2211⟩,⟨(R u57 Z2950 57),Z7232,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u6 Z691 6),Z4168,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R (R Z1498 u77 77) u85 85),Z5072,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2420,(R (R Z6646 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3184,(R Z7356 u77 77),Z3184,Z3184⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4412,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1591 91),Z5415,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2619,Z6839,Z2619,Z2619⟩,⟨Z3447,Z7474,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3778,(R (R Z7750 u44 44) u108 108),(R (R Z190 u72 72) u100 100)⟩,⟨(R u82 Z1139 82),(R Z4720 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1936 101),Z6012,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2829 u56 56),(R Z7137 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4006 u8 8) u72 72),(R (R (R Z7822 u44 44) u108 108) u128 128),(R u91 Z555 91)⟩,⟨(R u82 Z1351 82),(R (R Z4827 u8 8) u72 72),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u101 Z2307 101),(R Z6538 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2982 121),(R Z7256 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z739,Z4232,Z739,Z739⟩,⟨Z1514,Z5113,Z1514,Z1514⟩,⟨Z2449,Z6733,Z2449,Z2449⟩,⟨Z3233,(R (R (R Z7376 u77 77) u104 104) u128 128),Z3233,Z3233⟩⟩,⟨⟨(R u82 Z931 82),Z4470,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1635,(R Z5484 u56 56),Z1635,Z1635⟩,⟨Z2651,(R Z6858 u104 104),Z2651,Z2651⟩,⟨Z3519,(R (R Z7645 u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,Z7650,(R u1 Z7 1)⟩,⟨Z936,Z4492,Z936,Z936⟩,⟨Z1649,(R Z5503 u56 56),Z1649,Z1649⟩,⟨Z2662,(R (R Z6864 u44 44) u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u6 Z264 6),Z3789,Z7755,(R u6 Z264 6)⟩,⟨(R u21 Z1152 21),Z4730,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1960 37),Z6122,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,Z7143,Z2841,Z2841⟩⟩,⟨⟨Z576,(R (R Z4020 u8 8) u72 72),(R (R Z7827 u44 44) u108 108),Z576⟩,⟨(R u91 Z1378 91),(R (R Z4840 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,Z6552,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7266 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z758,Z4250,Z758,Z758⟩,⟨Z1519,Z5127,Z1519,Z1519⟩,⟨(R Z2458 u44 44),Z6744,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R Z3258 u128 128),(R (R (R Z7381 u44 44) u77 77) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3603,(R (R Z7671 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z1011 u18 18),Z4544,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u36 Z1726 36),Z5636,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2699 u100 100),Z7043,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z406,Z3835,(R Z7772 u104 104),Z406⟩,⟨(R Z1196 u85 85),(R (R Z4762 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2106 121),(R Z6202 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7160,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z622,Z4052,Z622,Z622⟩,⟨(R u27 Z1395 27),(R (R Z4880 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2365,Z6590,Z2365,Z2365⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z7289 u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z787,(R Z4300 u56 56),Z787,Z787⟩,⟨Z1539,Z5172,Z1539,Z1539⟩,⟨Z2562,(R (R (R Z6772 u44 44) u77 77) u108 108),Z2562,Z2562⟩,⟨(R Z3289 u56 56),Z7430,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3666,(R (R Z7712 u44 44) u108 108),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1033,Z4640,Z1033,Z1033⟩,⟨(R u36 Z1821 36),Z5751,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7072,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z488,Z3875,Z7791,Z488⟩,⟨Z1236,(R (R Z4783 u8 8) u72 72),Z1236,Z1236⟩,⟨(R Z2166 u108 108),(R Z6280 u77 77),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2939 121),Z7192,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4130,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1428 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2389,(R Z6620 u104 104),Z2389,Z2389⟩,⟨Z3158,(R Z7338 u77 77),Z3158,Z3158⟩⟩,⟨⟨Z819,Z4362,Z819,Z819⟩,⟨(R u27 Z1558 27),Z5366,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u82 Z2583 82),(R Z6821 u104 104),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3386,(R Z7453 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3747,Z7739,(R u65 Z127 65)⟩,⟨(R u21 Z1099 21),Z4692,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5958,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2799,(R (R Z7121 u44 44) u108 108),Z2799,Z2799⟩⟩,⟨⟨Z511,(R (R Z3988 u8 8) u72 72),(R Z7808 u104 104),Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4809 u8 8) u56 56) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),(R Z6464 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2955 57),Z7244,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z716,Z4182,Z716,Z716⟩,⟨Z1503,Z5089,Z1503,Z1503⟩,⟨(R Z2430 u103 103),Z6658,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3202,(R (R Z7361 u77 77) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u82 Z916 82),Z4424,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1606,(R Z5439 u56 56),Z1606,Z1606⟩,⟨Z2630,Z6845,Z2630,Z2630⟩,⟨Z3465,Z7480,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z7655,(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4506,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1656 u128 128),Z5507,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2675,(R (R (R Z6868 u44 44) u108 108) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z3813,Z7759,(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1158,(R (R Z4737 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R Z6140 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2853 u103 103),(R Z7147 u104 104),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z596,(R (R Z4026 u8 8) u72 72),(R (R (R Z7831 u44 44) u108 108) u128 128),Z596⟩,⟨(R u91 Z1382 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2342,Z6562,Z2342,Z2342⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7272 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z770,Z4258,Z770,Z770⟩,⟨Z1526,Z5135,Z1526,Z1526⟩,⟨(R (R Z2485 u104 104) u128 128),Z6752,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3263,(R Z7385 u77 77),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,Z7678,(R u65 Z31 65)⟩,⟨(R u82 Z1018 82),Z4552,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1760 u100 100),Z5661,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7047,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u65 Z441 65),Z3841,(R (R Z7776 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R Z1200 u85 85),(R (R Z4767 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,Z6224,Z2135,Z2135⟩,⟨(R u57 Z2916 57),(R Z7169 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4078,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1400 27),(R (R Z4886 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2369,(R Z6598 u128 128),Z2369,Z2369⟩,⟨(R u57 Z3112 57),(R (R Z7299 u77 77) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4314,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1543,Z5177,Z1543,Z1543⟩,⟨(R Z2567 u18 18),(R Z6776 u77 77),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3337,Z7438,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3690,(R (R Z7716 u44 44) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1044 21),(R Z4658 u56 56),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u36 Z1828 36),(R Z5848 u56 56),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2781,Z7078,Z2781,Z2781⟩⟩,⟨⟨Z495,Z3882,(R Z7796 u128 128),Z495⟩,⟨Z1245,(R (R Z4794 u8 8) u72 72),Z1245,Z1245⟩,⟨Z2170,Z6310,Z2170,Z2170⟩,⟨(R u121 Z2943 121),Z7196,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z684,Z4142,Z684,Z684⟩,⟨Z1447,(R Z4962 u56 56),Z1447,Z1447⟩,⟨Z2406,(R (R Z6628 u104 104) u128 128),Z2406,Z2406⟩,⟨Z3173,(R Z7347 u77 77),Z3173,Z3173⟩⟩,⟨⟨(R Z827 u72 72),Z4374,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1566 27),Z5401,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u82 Z2587 82),Z6825,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3417,(R Z7463 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3754,(R Z7743 u104 104),Z141⟩,⟨(R u6 Z1109 6),Z4708,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u101 Z1893 101),Z5990,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2803,(R (R Z7130 u44 44) u108 108),Z2803,Z2803⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3994 u8 8) u72 72),(R Z7813 u104 104),(R u27 Z531 27)⟩,⟨Z1330,(R (R Z4814 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u37 Z2285 37),(R (R Z6505 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R Z7249 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z722 u70 70) u77 77),Z4204,(R (R Z722 u70 70) u77 77),(R (R Z722 u70 70) u77 77)⟩,⟨Z1507,Z5095,Z1507,Z1507⟩,⟨Z2435,(R Z6686 u128 128),Z2435,Z2435⟩,⟨(R Z3206 u128 128),(R Z7367 u77 77),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u82 Z922 82),Z4444,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1622,(R Z5460 u56 56),Z1622,Z1622⟩,⟨Z2642,(R (R Z6849 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3475,Z7486,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7662 u104 104),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4524,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5583 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2684,Z6875,Z2684,Z2684⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3818,Z7764,(R (R Z321 u5 5) u8 8)⟩,⟨Z1180,(R (R Z4752 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u37 Z1974 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2858 u103 103),(R (R Z7152 u44 44) u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z608,(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7836 u128 128),Z608⟩,⟨(R u91 Z1387 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2351 u38 38),(R Z6572 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3075 u44 44),(R (R Z7276 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z774 u77 77),Z4270,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1530,(R Z5144 u56 56),Z1530,Z1530⟩,⟨(R u121 Z2516 121),(R (R Z6757 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3270,(R Z7392 u77 77),Z3270,Z3270⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7691,Z35⟩,⟨Z1025,Z4604,Z1025,Z1025⟩,⟨Z1765,Z5735,Z1765,Z1765⟩,⟨(R u101 Z2738 101),(R Z7056 u77 77),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z471,Z3860,(R (R Z7780 u44 44) u108 108),Z471⟩,⟨Z1206,(R (R Z4772 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2150,(R Z6258 u77 77),Z2150,Z2150⟩,⟨(R u121 Z2930 121),(R Z7178 u77 77),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4096,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1404 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2377,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2377,Z2377⟩,⟨(R u121 Z3137 121),(R Z7303 u77 77),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,Z4328,Z804,Z804⟩,⟨Z1547,Z5182,Z1547,Z1547⟩,⟨Z2573,Z6783,Z2573,Z2573⟩,⟨Z3372,(R Z7445 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7721,(R u1 Z100 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4666,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u36 Z1837 36),Z5852,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2790,Z7109,Z2790,Z2790⟩⟩,⟨⟨Z500,Z3903,(R (R (R Z7800 u44 44) u104 104) u108 108),Z500⟩,⟨(R Z1251 u72 72),(R (R Z4798 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2194 u44 44),(R (R Z6322 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2947 57),Z7229,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u6 Z688 6),Z4160,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R (R Z1494 u77 77) u85 85),Z5066,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,⟨Z2414,(R (R Z6639 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3180,(R Z7353 u77 77),Z3180,Z3180⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4396,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1585 91),(R Z5408 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2613,Z6833,Z2613,Z2613⟩,⟨Z3441,(R (R Z7470 u44 44) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z181,Z3763,(R (R Z7747 u104 104) u128 128),Z181⟩,⟨(R u82 Z1132 82),(R Z4716 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u101 Z1902 101),(R Z5998 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2824,Z7134,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4000 u8 8) u72 72),(R (R Z7819 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u82 Z1347 82),(R (R Z4823 u8 8) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2294 37),Z6520,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2979 121),Z7253,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,Z4220,Z728,Z728⟩,⟨Z1511,Z5101,Z1511,Z1511⟩,⟨Z2443,(R Z6700 u128 128),Z2443,Z2443⟩,⟨(R Z3210 u128 128),(R (R Z7373 u77 77) u104 104),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u82 Z927 82),Z4460,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1629,Z5474,Z1629,Z1629⟩,⟨Z2647,Z6854,Z2647,Z2647⟩,⟨Z3512,Z7640,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R (R Z7667 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z985,Z4536,Z985,Z985⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5596,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2695,(R Z6880 u128 128),Z2695,Z2695⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3824,(R Z7768 u128 128),(R (R Z348 u72 72) u103 103)⟩,⟨Z1184,(R (R Z4756 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u121 Z2093 121),(R Z6166 u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2898,(R (R Z7156 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4044 u8 8) u72 72),(R Z7845 u128 128),(R Z615 u108 108)⟩,⟨(R u91 Z1391 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2356,(R (R Z6576 u44 44) u108 108),Z2356,Z2356⟩,⟨(R (R Z3099 u108 108) u128 128),(R Z7282 u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z780,Z4286,Z780,Z780⟩,⟨Z1535,Z5162,Z1535,Z1535⟩,⟨Z2541,(R Z6764 u77 77),Z2541,Z2541⟩,⟨Z3277,Z7423,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3654,(R Z7696 u128 128),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u82 Z1029 82),Z4620,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5747 u56 56),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2762,(R Z7063 u77 77),Z2762,Z2762⟩⟩,⟨⟨Z480,Z3866,Z7784,Z480⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4778 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2162,(R (R (R Z6266 u44 44) u77 77) u108 108),Z2162,Z2162⟩,⟨(R u121 Z2934 121),(R Z7182 u77 77),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,Z4116,Z674,Z674⟩,⟨(R u91 Z1424 91),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2381,(R Z6612 u104 104),Z2381,Z2381⟩,⟨(R u121 Z3144 121),(R Z7334 u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z810,(R Z4355 u56 56),Z810,Z810⟩,⟨Z1551,Z5190,Z1551,Z1551⟩,⟨Z2579,Z6789,Z2579,Z2579⟩,⟨Z3378,Z7449,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7735,(R u65 Z117 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4676,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1880 37),(R Z5863 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2794,Z7113,Z2794,Z2794⟩⟩,⟨⟨Z507,(R (R Z3980 u8 8) u72 72),(R Z7804 u104 104),Z507⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4802 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z6454,Z2214,Z2214⟩,⟨(R u57 Z2951 57),Z7235,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z694,(R Z4174 u56 56),Z694,Z694⟩,⟨(R (R Z1499 u77 77) u85 85),Z5081,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2421,(R (R Z6648 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3192,(R Z7357 u77 77),Z3192,Z3192⟩⟩,⟨⟨(R u82 Z910 82),Z4416,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1592 91),Z5417,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2621,(R Z6840 u104 104),Z2621,Z2621⟩,⟨Z3449,Z7475,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3780,(R (R Z7751 u44 44) u108 108),(R Z191 u100 100)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4722,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1937 101),Z6014,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2830 u56 56),(R (R Z7138 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4008 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),(R u91 Z557 91)⟩,⟨Z1352,(R (R Z4831 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u101 Z2310 101),(R Z6540 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2998,(R (R Z7258 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z747,(R Z4240 u56 56),Z747,Z747⟩,⟨Z1515,Z5115,Z1515,Z1515⟩,⟨Z2450,Z6737,Z2450,Z2450⟩,⟨Z3234,(R (R (R Z7377 u44 44) u77 77) u108 108),Z3234,Z3234⟩⟩,⟨⟨(R u82 Z932 82),Z4472,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1640,(R Z5490 u56 56),Z1640,Z1640⟩,⟨(R u36 Z2655 36),(R Z6859 u104 104),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3524,Z7646,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37686 ok37686)
