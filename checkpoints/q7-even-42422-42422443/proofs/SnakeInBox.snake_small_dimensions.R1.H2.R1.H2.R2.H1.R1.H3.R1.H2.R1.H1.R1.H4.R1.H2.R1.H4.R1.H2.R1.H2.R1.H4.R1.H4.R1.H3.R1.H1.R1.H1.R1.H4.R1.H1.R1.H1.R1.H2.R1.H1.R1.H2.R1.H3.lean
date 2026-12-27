import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s40544 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141303956250849) (lf 8781641058972081029152) (lf 57349)) (node (lf 10625756967207516225560) (lf 963877534184423468) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8389042205) (lf 1080989268317077576) (lf 8389042205) (lf 8389042205)) (node (lf 141302345490653) (lf 6493920521460625080328) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 900812293645844612) (lf 3227941) (lf 140746078945350) (lf 900812293645844612)) (node (lf 15503515811) (lf 1117019164512288870) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504854519879) (lf 16577036300) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 68726792478821) (lf 8707502790911056789516) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7822230218758660702340) (lf 3408215) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61026184060943) (lf 16107765832) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132995624981) (lf 1062937480237834272) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023651) (lf 666610814874189838) (lf 2023651) (lf 2023651))) (node (node (lf 2214830101) (lf 3211649) (lf 2214830101) (lf 2214830101)) (node (lf 1098979476296319140) (lf 1080987066340999196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 130849870561350) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 738671708118220820) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335443) (lf 3358983) (lf 8781442902787499622436) (lf 1335443)) (node (lf 10699552943005363372067) (lf 1135014320561684532) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 8523341855) (lf 1112466082901360648) (lf 8523341855) (lf 8523341855)) (node (lf 15504023779) (lf 738665110377365512) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828892453707908) (lf 3391797) (lf 999920069864292432) (lf 918828892453707908)) (node (lf 97318121824421) (lf 98966515908636) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972554) (lf 16577052686) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139104127590573) (lf 720652911562194956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3490145) (lf 14429708439) (lf 14429708439)) (node (lf 12819226767) (lf 17047617662) (lf 12819226767) (lf 12819226767)) (node (lf 12618104422856248672278) (lf 990890335318802468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564565) (lf 738668409583337486) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682645) (lf 15033171979) (lf 121506840682645) (lf 121506840682645)) (node (lf 1515671) (lf 8265006123018195828766) (lf 1515671) (lf 1515671)) (node (lf 139103322218653) (lf 130853897093200) (lf 139103322218653) (lf 139103322218653)) (node (lf 1153060609606975724) (lf 1062930883168223252) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 10000343173) (lf 3162383) (lf 8781641061171104284708) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 1144021520621748288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362543137) (lf 16577003528) (lf 4362543137) (lf 4362543137)) (node (lf 134156258156770) (lf 990866690986786824) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 10134659219) (lf 3326269) (lf 8781650099156684619868) (lf 10134659219)) (node (lf 102266259734690) (lf 16107503656) (lf 102266259734690) (lf 102266259734690)) (node (lf 1695823) (lf 9932529684) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 8117360102938608271372) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330428900450345582600) (lf 3244397) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97318524526761) (lf 1080969473886257176) (lf 97318524526761) (lf 97318524526761)) (node (lf 15101239449) (lf 135801497763888) (lf 15101239449) (lf 15101239449)) (node (lf 1040503) (lf 1062927584633339918) (lf 1040503) (lf 1040503))) (node (node (lf 10805829783) (lf 1008913529116033048) (lf 10805829783) (lf 10805829783)) (node (lf 4362543129) (lf 8265042159511796252716) (lf 4362543129) (lf 4362543129)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099734106334) (lf 129752305074196) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11208302727) (lf 3424537) (lf 1062946276331094064) (lf 11208302727)) (node (lf 6641602578041397330052) (lf 1144030866671910996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231119008) (lf 1112479277309526028) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 122054918258696) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 3260747) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (node (lf 1513262256791076936) (lf 87965628260384) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363505) (lf 1152998479011381260) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12416393353) (lf 3408249) (lf 12416393353) (lf 12416393353)) (node (lf 434227) (lf 1080959578549895196) (lf 434227) (lf 434227)) (node (lf 6241869907) (lf 1112519961656279088) (lf 6241869907) (lf 6241869907)) (node (lf 2056315) (lf 9445732842930482954254) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 878307491057238046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564859) (lf 1080973874214535226) (lf 1564859) (lf 1564859)) (node (lf 9371950412022486253726) (lf 630578719991365640) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14167680482238421270592) (lf 87966299504672) (lf 14167680482238421270592) (lf 14167680482238421270592))))) (node (node (node (node (lf 90119) (lf 9482770506747171700928) (lf 8781650066171335786528) (lf 90119)) (node (lf 123708011454623) (lf 131954482987054) (lf 123708011454623) (lf 123708011454623)) (node (lf 11658900736126495326236) (lf 9372081006510169096264) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 141302345490593) (lf 81372987424776) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 106507) (lf 3375401) (lf 1071977664975962182) (lf 106507)) (node (lf 8486285992611741450374) (lf 139654084452478) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511622) (lf 1071933685114978316) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1639370194860933164) (lf 6493920523659648335884) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1677910035) (lf 3539287) (lf 1677910035) (lf 1677910035)) (node (lf 11142328850567594819598) (lf 123159530176596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 1071944679626792992) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056371) (lf 81373390077966) (lf 2056371) (lf 2056371))) (node (node (lf 6241394717) (lf 13087506460) (lf 6241394717) (lf 6241394717)) (node (lf 466995) (lf 1080989265364287516) (lf 466995) (lf 466995)) (node (lf 68725987057693) (lf 120958292295760) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067565) (lf 8707601874500905631764) (lf 8658067565) (lf 8658067565)))) (node (node (node (lf 1089541) (lf 3178761) (lf 11006427172) (lf 1089541)) (node (lf 1368227) (lf 1008913531397734458) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 806234502379896840) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 90169080578056) (lf 15504007331) (lf 15504007331))) (node (node (lf 9961593105864873598986) (lf 3359031) (lf 1153042459476590672) (lf 9961593105864873598986)) (node (lf 97318121808009) (lf 116558702215196) (lf 97318121808009) (lf 97318121808009)) (node (lf 1925325) (lf 738671706172063764) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 9445453618654073847820) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (node (lf 131404458745999) (lf 6346382606463792283672) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 11006271524) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 8707601871202370748430) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302559) (lf 1966091) (lf 1302559) (lf 1302559)) (node (lf 1466519) (lf 7379472340983537303592) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344028) (lf 999920075568562268) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1153060609204256988) (lf 9932767252) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 129753378816036) (lf 11074183301)) (node (lf 88255274414894044227608580) (lf 1026930679290298440) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 35737953509409) (lf 1112518859460280328) (lf 35737953509409) (lf 35737953509409)) (node (lf 1099008066820260004) (lf 1071931485487415304) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 14161207443) (lf 3178821) (lf 140752253354076) (lf 14161207443)) (node (lf 128655344124066) (lf 109962706092076) (lf 128655344124066) (lf 128655344124066)) (node (lf 5436465167) (lf 1062930883168067604) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 76971183226892) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88520954929289) (lf 3162479) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849705) (lf 1080989265095852056) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950537) (lf 135801497845808) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 999877188910710798) (lf 2089207) (lf 2089207))) (node (node (lf 88521357582479) (lf 1135014318682636312) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639513) (lf 9371909854331165917228) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424395685918) (lf 15973376110) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9408965512754617893054) (lf 738678305187987488) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1122313) (lf 3359007) (lf 8707854091473201627184) (lf 1122313)) (node (lf 8412526040113556504708) (lf 1135024766928781398) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 98415686500364) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 130851011411976) (lf 7449960547) (lf 7449960547))) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218149) (lf 138550948364346) (lf 15906218149) (lf 15906218149)) (node (lf 184724396580936) (lf 87966299349024) (lf 184724396580936) (lf 184724396580936)) (node (lf 1153054011731837104) (lf 8781641047976964751372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12550643859) (lf 3506553) (lf 12550643859) (lf 12550643859)) (node (lf 1482931) (lf 1080966175619760156) (lf 1482931) (lf 1482931)) (node (lf 12765696389844770185298) (lf 7986610246) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 8389615675) (lf 8781713106670514438158) (lf 8389615675) (lf 8389615675))) (node (node (lf 53328528793629) (lf 878300894658461736) (lf 53328528793629) (lf 53328528793629)) (node (lf 4362559541) (lf 9371846814931498893376) (lf 4362559541) (lf 4362559541)) (node (lf 53332690051105) (lf 8781280757807751200776) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304359002353) (lf 1062937480237989920) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 9518673074317735018500) (lf 9482761497348356702400) (lf 140748226822176) (lf 9518673074317735018500)) (node (lf 864779649745649816) (lf 878307492533633076) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 1144046261109768278) (lf 4362592303) (lf 4362592303)) (node (lf 17248821409) (lf 6051252706886319079432) (lf 17248821409) (lf 17248821409))) (node (node (lf 1206988890263601156) (lf 3440943) (lf 1071978764487606342) (lf 1206988890263601156)) (node (lf 26940786663433) (lf 95667712540696) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120453641) (lf 806241099852414990) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104396091627) (lf 8191020978444014092300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838725143) (lf 3277149) (lf 5838725143) (lf 5838725143)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (node (lf 121510330785941) (lf 1153009474127421472) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 720654010402734094) (lf 2007157) (lf 2007157))) (node (node (lf 6241361933) (lf 13087653934) (lf 6241361933) (lf 6241361933)) (node (lf 417831) (lf 9298275991627431346204) (lf 417831) (lf 417831)) (node (lf 12839492374438441861148) (lf 655411) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768237) (lf 8117360107336654782484) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 73733) (lf 3293449) (lf 999889283538616356) (lf 73733)) (node (lf 29139809902627) (lf 954870336271843392) (lf 29139809902627) (lf 29139809902627)) (node (lf 12819226783) (lf 135798813409288) (lf 12819226783) (lf 12819226783)) (node (lf 6778806309) (lf 792708305905909768) (lf 6778806309) (lf 6778806309))) (node (node (lf 95668115988614) (lf 3506487) (lf 1153043558988234832) (lf 95668115988614)) (node (lf 828759099802173604) (lf 138548935098396) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794243) (lf 98416223371284) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 8117306059743079727116) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188949) (lf 3359079) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255881) (lf 1062939679261089828) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 8191147080333092323342) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165839) (lf 17047249022) (lf 52229017165839) (lf 52229017165839)) (node (lf 1368215) (lf 9150485872852442087464) (lf 1368215) (lf 1368215)) (node (lf 1826911) (lf 16577691740) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 8191345242015231868948) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617319431) (lf 3490067) (lf 96762392526896) (lf 2617319431)) (node (lf 99517413499043) (lf 1135017070347386952) (lf 99517413499043) (lf 99517413499043)) (node (lf 141300197744817) (lf 1153057303420731400) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 9127460872) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 46730922074131) (lf 3293509) (lf 140752387571806) (lf 46730922074131)) (node (lf 59926672416805) (lf 109962840309806) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 1071955127537877012) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 1062926485121712140) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607917) (lf 8264852999531353325596) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227720) (lf 1112511165563125808) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1693423836756623476) (lf 1152999578523009038) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 122608365609119) (lf 900827138327379996) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711622837) (lf 9372080991117006307372) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 17180917879) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023841345) (lf 8707601881097975398432) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9740205143286557491204) (lf 3178785) (lf 129754184122416) (lf 9740205143286557491204)) (node (lf 3154452519) (lf 1135030264486920288) (lf 3154452519) (lf 3154452519)) (node (lf 178127595274312) (lf 135799081926668) (lf 178127595274312) (lf 178127595274312)) (node (lf 16846266603) (lf 5903597691702104670220) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339658901) (lf 3342673) (lf 99516339658901) (lf 99516339658901)) (node (lf 130304007577741) (lf 125357211287616) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 990879885126164512) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8781650055176219508748) (lf 811091) (lf 811091))) (node (node (lf 14698373267) (lf 3416479) (lf 14698373267) (lf 14698373267)) (node (lf 1482805) (lf 1080973872201269276) (lf 1482805) (lf 1482805)) (node (lf 1810651) (lf 135804584968262) (lf 1810651) (lf 1810651)) (node (lf 16980599019) (lf 720657309608706068) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342732825) (lf 131954482937896) (lf 35736342732825) (lf 35736342732825)) (node (lf 8389091357) (lf 9371954901322555981888) (lf 8389091357) (lf 8389091357)) (node (lf 70925010313297) (lf 6493893499862860808200) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969537) (lf 999887084515360800) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8117360116132747804708) (lf 1597573)) (node (lf 1008911880453079192) (lf 1008913530995081268) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4228341791) (lf 1144050660901109880) (lf 4228341791) (lf 4228341791)) (node (lf 7181475939) (lf 87970057289736) (lf 7181475939) (lf 7181475939))) (node (node (lf 94568470126724) (lf 3244337) (lf 17180917830) (lf 94568470126724)) (node (lf 31339370061833) (lf 86871887822876) (lf 31339370061833) (lf 31339370061833)) (node (lf 876623) (lf 135799216144398) (lf 876623) (lf 876623)) (node (lf 139104396091597) (lf 9445399575458545303564) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429659287) (lf 3318163) (lf 14429659287) (lf 14429659287)) (node (lf 131404458762415) (lf 138553766936676) (lf 131404458762415) (lf 131404458762415)) (node (lf 1098999269653364884) (lf 90167940005924) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121131061) (lf 8707583856803861233678) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537312397) (lf 13422362635) (lf 10537312397) (lf 10537312397)) (node (lf 93696104730989123072213014) (lf 6641602572536254922782) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053766813) (lf 129749620490291) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 8781442893991406600212) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483200005) (lf 3244301) (lf 1153011673150914596) (lf 2483200005)) (node (lf 55528357437477) (lf 1035935129564659776) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592305) (lf 990866690986631176) (lf 4362592305) (lf 4362592305)) (node (lf 7852564517) (lf 96766150443016) (lf 7852564517) (lf 7852564517))) (node (node (lf 927837191354310790) (lf 3522875) (lf 1071986461069115472) (lf 927837191354310790)) (node (lf 828759099802157192) (lf 102265856147496) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 15906611405) (lf 990873288056397844) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538450182222) (lf 8781388846397831544844) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330320810210796666888) (lf 3506535) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1369121227842879528) (lf 7379454317788934766616) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430052505) (lf 1071955128611618852) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 78070694854670) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551816850933027094542) (lf 878304192119652376) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4362543157) (lf 7379508371979579588652) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701855) (lf 16577708126) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 122055723565076) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4764852231) (lf 3277077) (lf 1071953475719970864) (lf 4764852231)) (node (lf 125906229469349) (lf 1026937276360065108) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695649) (lf 806225706555179020) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720846502) (lf 8191345235418162102280) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46731190542357) (lf 3227975) (lf 140753327095916) (lf 46731190542357)) (node (lf 3020201997) (lf 109963242962996) (lf 3020201997) (lf 3020201997)) (node (lf 14966972559) (lf 738678307805233184) (lf 14966972559) (lf 14966972559)) (node (lf 9372026984762097385646) (lf 999876089399083020) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12416393365) (lf 3506547) (lf 12416393365) (lf 12416393365)) (node (lf 1080961229026328744) (lf 7822194192156302082076) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1117015867253129368) (lf 16577331248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17249018101) (lf 8781641049076476379150) (lf 17249018101) (lf 17249018101))) (node (node (lf 14966579343) (lf 1008913529384468508) (lf 14966579343) (lf 14966579343)) (node (lf 12416524441) (lf 9371846808334429126708) (lf 12416524441) (lf 12416524441)) (node (lf 8265145767599913156766) (lf 5460866824533992112136) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889590881) (lf 8191147090228696973344) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 110511187370119) (lf 3326241) (lf 122052099571782) (lf 110511187370119)) (node (lf 11745435815) (lf 1117018065000661092) (lf 11745435815) (lf 11745435815)) (node (lf 178127595274244) (lf 1112511163147206668) (lf 178127595274244) (lf 178127595274244)) (node (lf 1958123) (lf 639588118269378572) (lf 1958123) (lf 1958123))) (node (node (lf 117110136348821) (lf 3473749) (lf 117110136348821) (lf 117110136348821)) (node (lf 26941189316623) (lf 139650862661696) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 10737836064) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 140746884644876) (lf 2007267) (lf 2007267))) (node (node (lf 119859250954386) (lf 3441023) (lf 119859250954386) (lf 119859250954386)) (node (lf 101716973625493) (lf 8265105201110486532124) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794259) (lf 2023494) (lf 1794259) (lf 1794259)) (node (lf 17114816731) (lf 8781370836397368541204) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625612834976808796184) (lf 878300894926897196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362444829) (lf 9371900862525073948744) (lf 4362444829) (lf 4362444829)) (node (lf 12987084341976450695200) (lf 78074452492296) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224751809) (lf 1153009474127659040) (lf 141304224751809) (lf 141304224751809)))))) (node (node (node (node (node (lf 90117) (lf 141303956250817) (lf 9445723845626832846880) (lf 90117)) (node (lf 10625756967207516209176) (lf 1008913530458210348) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8388976669) (lf 9371972920119112007752) (lf 8388976669) (lf 8388976669)) (node (lf 123710025212065) (lf 666607517010395144) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 7379454317793297612932) (lf 3260709) (lf 999920069864292422) (lf 7379454317793297612932)) (node (lf 11745419399) (lf 1135033563021803622) (lf 11745419399) (lf 11745419399)) (node (lf 12027664488512367419398) (lf 1112518859728715788) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 59930565189677) (lf 8781289767206029213708) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 7822230220957683957892) (lf 3424599) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61026049777679) (lf 136352864600136) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933397) (lf 1062947929088426016) (lf 5704933397) (lf 5704933397)) (node (lf 2023635) (lf 666610815545278478) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521685) (lf 3277185) (lf 51129505521685) (lf 51129505521685)) (node (lf 1098979476296319124) (lf 9150593952646429409308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 135805658841158) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615725) (lf 8117306064141126238228) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1597587) (lf 3383707) (lf 90165322760228) (lf 1597587)) (node (lf 11208532131) (lf 1144021519816441908) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 806225706286743560) (lf 12953575611) (lf 12953575611)) (node (lf 15772459235) (lf 738665111048454152) (lf 15772459235) (lf 15772459235))) (node (node (lf 1171471) (lf 3424565) (lf 14764703824) (lf 1171471)) (node (lf 92919941079177) (lf 102265050841116) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695949) (lf 1062947927880466446) (lf 1695949) (lf 1695949)) (node (lf 130307497500845) (lf 8191075021639542636556) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429642887) (lf 3514795) (lf 14429642887) (lf 14429642887)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419007622332438) (lf 1112510065246175268) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7852564533) (lf 8117306060842591354894) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 15033983072) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023609) (lf 9371846796239801221150) (lf 2023609) (lf 2023609)) (node (lf 139103053717661) (lf 135805658841168) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975708) (lf 1071938082557181972) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11074084997) (lf 3211535) (lf 122056797306916) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 954873085252239432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362477601) (lf 1062924286098300936) (lf 4362477601) (lf 4362477601)) (node (lf 1099008066820260004) (lf 999873890375745544) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1220755) (lf 3350935) (lf 9445732885811436437596) (lf 1220755)) (node (lf 128654538801314) (lf 138549740404776) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436465223) (lf 12013699092) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 8191147079233580695564) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 88520954929301) (lf 3260781) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783085) (lf 8265042148516679974936) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852233) (lf 96762392371248) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 1071934784022298638) (lf 974951) (lf 974951))) (node (node (lf 10805829775) (lf 1026927927625547800) (lf 10805829775) (lf 10805829775)) (node (lf 8120705081) (lf 8486403088396713525292) (lf 8120705081) (lf 8120705081)) (node (lf 105785658228184424664186958) (lf 15838666860) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881521099734106302) (lf 130851816718356) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 1071953475720052784) (lf 10134610055)) (node (lf 8412526040113757855906) (lf 1008923977362178134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231053472) (lf 792710503654096908) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7449976939) (lf 8707863076682223829000) (lf 7449976939) (lf 7449976939))) (node (node (lf 83418980732527781374738436) (lf 3293515) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879686285) (lf 123157785346106) (lf 11879686285) (lf 11879686285)) (node (lf 1513262256791076936) (lf 98417028677664) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419347121) (lf 8191345237617185357836) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 7084360458003596869660) (lf 483379) (lf 483379)) (node (lf 8255152219) (lf 1153018270220443696) (lf 8255152219) (lf 8255152219)) (node (lf 8523849851) (lf 129751902421006) (lf 8523849851) (lf 8523849851))) (node (node (lf 1318945) (lf 1008913529518686238) (lf 1318945) (lf 1318945)) (node (lf 16845889723) (lf 9371846811632964010042) (lf 16845889723) (lf 16845889723)) (node (lf 1843297) (lf 8117197971152999383048) (lf 1843297) (lf 1843297)) (node (lf 14167680482238152835136) (lf 990879885126320160) (lf 14167680482238152835136) (lf 14167680482238152835136))))) (node (node (node (node (lf 155655) (lf 9482770506747171569856) (lf 9445732852826087604256) (lf 155655)) (node (lf 106113677893785) (lf 1116999921649516590) (lf 106113677893785) (lf 106113677893785)) (node (lf 11658900732827557789724) (lf 9298185950421209350228) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 17248821469) (lf 8707529810309797806088) (lf 17248821469) (lf 17248821469))) (node (node (lf 122891) (lf 3408169) (lf 1153042459476590662) (lf 122891)) (node (lf 1384489) (lf 1144050657881211000) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 1112519959240359948) (lf 1646665) (lf 1646665)) (node (lf 1639378441399517228) (lf 666609715362562060) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 2080579607) (lf 3473755) (lf 2080579607) (lf 2080579607)) (node (lf 11879702695) (lf 16107864148) (lf 11879702695) (lf 11879702695)) (node (lf 12544308438262509879316) (lf 1071955128343183392) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 8707529813608332689422) (lf 1859763) (lf 1859763))) (node (node (lf 1946329101) (lf 13087522846) (lf 1946329101) (lf 1946329101)) (node (lf 516153) (lf 9298185919634883772444) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 135804450734160) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067549) (lf 8781388850795878055956) (lf 8658067549) (lf 8658067549)))) (node (node (node (lf 872488965) (lf 3211529) (lf 1062939679261245476) (lf 872488965)) (node (lf 1859747) (lf 1116999922454822970) (lf 1859747) (lf 1859747)) (node (lf 12819325103) (lf 738665113665699848) (lf 12819325103) (lf 12819325103)) (node (lf 8634112179769926238370) (lf 8707601867903835865096) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044522893318) (lf 3408183) (lf 14898937936) (lf 81605370723245044522893318)) (node (lf 101716168319113) (lf 123155772080156) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695939) (lf 806234503185203220) (lf 1695939) (lf 1695939)) (node (lf 9298240007368015970476) (lf 6493992581253686394892) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13745439023113) (lf 3391845) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781505959783715618958) (lf 6641530511643681980440) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430150857) (lf 12013830180) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 8781388847497343172622) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022421519) (lf 1966275) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564839) (lf 7379508369780556333096) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811278492) (lf 1112511168515915868) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2089087) (lf 1062930883168305172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3326223) (lf 130852890460196) (lf 1105927)) (node (lf 95119098552483) (lf 131954817695755) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862469153) (lf 1071931485487259656) (lf 70922862469153) (lf 70922862469153)) (node (lf 134156258156708) (lf 1152996279988043784) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 1728659) (lf 3195205) (lf 8781713149551467921500) (lf 1728659)) (node (lf 1417261) (lf 123156845821996) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1062947928283119636) (lf 6375989319) (lf 6375989319)) (node (lf 132507191861423) (lf 990868890010042380) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10805780631) (lf 3211631) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607919) (lf 1144046256949018648) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101141145) (lf 990888681219186736) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 9530114062) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326807) (lf 1144021517937393688) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526453) (lf 9371954890327439704108) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 15972884590) (lf 140202833862875) (lf 140202833862875)) (node (lf 2105473) (lf 8117306070738196004896) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666164743) (lf 3440927) (lf 122057602613296) (lf 22541666164743)) (node (lf 8412526040113757855876) (lf 1026943873429831776) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 76973800472588) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 140746616209416) (lf 8255299691) (lf 8255299691))) (node (node (lf 83418980840616371656237060) (lf 3244369) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 15906218125) (lf 139650460008506) (lf 15906218125) (lf 15906218125)) (node (lf 5839167571) (lf 98417028759584) (lf 5839167571) (lf 5839167571)) (node (lf 140753663541424) (lf 9445723834631716569100) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14698373277) (lf 3539321) (lf 14698373277) (lf 14698373277)) (node (lf 1532083) (lf 8265006121918684200988) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 16576544838) (lf 14967087323) (lf 14967087323)) (node (lf 8523833435) (lf 6051252713483388846100) (lf 8523833435) (lf 8523833435))) (node (node (lf 35736342749209) (lf 878307491728326696) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389140539) (lf 1080980471687053376) (lf 8389140539) (lf 8389140539)) (node (lf 70925010329681) (lf 5460875831733246869512) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304359002337) (lf 1071944679626948640) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 8781713116566119088160) (lf 1106053)) (node (lf 1008894837821505688) (lf 900827139937992756) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 1117024664016584800) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 6493974564656153624584) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1206988891270258698) (lf 3522863) (lf 1153043558988234822) (lf 1206988891270258698)) (node (lf 31339370061861) (lf 123155503644696) (lf 31339370061861) (lf 31339370061861)) (node (lf 5436416009) (lf 98415820718094) (lf 5436416009) (lf 5436416009)) (node (lf 139104396091621) (lf 81373255860236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893331) (lf 3293533) (lf 10268893331) (lf 10268893331)) (node (lf 97318524477583) (lf 16107962464) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443482325) (lf 1112485875990003748) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 720654011073822734) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805813397) (lf 13087703092) (lf 10805813397) (lf 10805813397)) (node (lf 417815) (lf 9372062967922403770396) (lf 417815) (lf 417815)) (node (lf 12839492372788973043740) (lf 1466448) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224768221) (lf 8191147083631627206676) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1409392645) (lf 3326217) (lf 11006509092) (lf 1409392645)) (node (lf 55528088969251) (lf 963877535526600768) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325167) (lf 74772159815688) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 792708306576998408) (lf 7852630117) (lf 7852630117))) (node (node (lf 113260302033030) (lf 3522871) (lf 15838576720) (lf 113260302033030)) (node (lf 792726454291169416) (lf 139648446742556) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1925315) (lf 81371846983700) (lf 1925315) (lf 1925315)) (node (lf 61030076833839) (lf 8191093036038052151308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 31337759285257) (lf 3408231) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737416622121) (lf 1080949682676662296) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711950551) (lf 1062947929356861476) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 96766553096206) (lf 16980549813) (lf 16980549813))) (node (node (lf 52231030448159) (lf 878287699444989976) (lf 52231030448159) (lf 52231030448159)) (node (lf 2023591) (lf 9371846801737359360040) (lf 2023591) (lf 2023591)) (node (lf 53332690034719) (lf 1112518865097424988) (lf 53332690034719) (lf 53332690034719)) (node (lf 115457138711704186634616894) (lf 120956211920916) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3522835) (lf 990888681219342384) (lf 4764803079)) (node (lf 125906229436579) (lf 1144024269602144328) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 806222408020246540) (lf 141300197744801) (lf 141300197744801)) (node (lf 13208400242012121219110) (lf 1062924286098538504) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 46731190509587) (lf 3342661) (lf 8781713150650979549278) (lf 46731190509587)) (node (lf 3288702989) (lf 117659421818926) (lf 3288702989) (lf 3288702989)) (node (lf 6375989263) (lf 1153002877057654804) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017710) (lf 1071933684510670860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10805780629) (lf 3359091) (lf 10805780629) (lf 10805780629)) (node (lf 132504104607913) (lf 9297870667660967264284) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008923978503880856) (lf 11811577904) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 13872528070710259515448) (lf 8191345238716696985614) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10671546511) (lf 954870333855924252) (lf 10671546511) (lf 10671546511)) (node (lf 12953526441) (lf 9371846805035894243374) (lf 12953526441) (lf 12953526441)) (node (lf 140202699612319) (lf 17181892736) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808609) (lf 8781388857392947822624) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 9740205152082650513412) (lf 3211553) (lf 130853695766576) (lf 9740205152082650513412)) (node (lf 6912548903) (lf 1144037463741677664) (lf 6912548903) (lf 6912548903)) (node (lf 178126521434116) (lf 1112510063635562508) (lf 178126521434116) (lf 178126521434116)) (node (lf 1941739) (lf 6051171644292049518604) (lf 1941739) (lf 1941739))) (node (node (lf 117108525703317) (lf 3342675) (lf 117108525703317) (lf 117108525703317)) (node (lf 130303739076749) (lf 16107700288) (lf 130303739076749) (lf 130303739076749)) (node (lf 12470404365078758055954) (lf 1112510064977739808) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 111830139851395718072385586) (lf 9445732841830971326476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102265185861778) (lf 3359103) (lf 102265185861778) (lf 102265185861778)) (node (lf 3825639445) (lf 9371846795140289593372) (lf 3825639445) (lf 3825639445)) (node (lf 14967070931) (lf 573491) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 8117288049742616723476) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528777241) (lf 1116999921246863400) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362510381) (lf 1117024661869101120) (lf 4362510381) (lf 4362510381)) (node (lf 53332555735073) (lf 639585918575034376) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358904033) (lf 10738073632) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 8191147092427720228900) (lf 1204359)) (node (lf 1008911880453062808) (lf 1026927929504596020) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8523341883) (lf 1144052859924365436) (lf 8523341883) (lf 8523341883)) (node (lf 6778806307) (lf 8707583853505326350344) (lf 6778806307) (lf 6778806307))) (node (node (lf 112160656171140) (lf 3309873) (lf 1071986461069115462) (lf 112160656171140)) (node (lf 10920724719606218145828) (lf 92369446043676) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 647179) (lf 1112510063769780238) (lf 647179) (lf 647179)) (node (lf 139104396091565) (lf 6051252709085342334988) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 3375457) (lf 10671546515) (lf 10671546515)) (node (lf 131403519221903) (lf 16108011622) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 90165322604580) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 8781370833098833657870) (lf 8389566565) (lf 8389566565))) (node (node (lf 14832345237) (lf 13423370312) (lf 14832345237) (lf 14832345237)) (node (lf 1515699) (lf 7895981169550786134046) (lf 1515699) (lf 1515699)) (node (lf 139103322218709) (lf 129754385449040) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224653533) (lf 81369229738004) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 172037) (lf 3260685) (lf 8191345250811324891172) (lf 172037)) (node (lf 55528894308389) (lf 131954483134528) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356162593) (lf 999873890375589896) (lf 35738356162593) (lf 35738356162593)) (node (lf 13134604257418382426148) (lf 8707655911099364409352) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1204243) (lf 3195197) (lf 1153051255569743952) (lf 1204243)) (node (lf 12550791341) (lf 109962437656616) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 990890334245060628) (lf 14832738445) (lf 14832738445)) (node (lf 13503516619794991923246) (lf 9445471633052583362572) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10330428900450345598996) (lf 3539303) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369129474381430828) (lf 1080958478769815576) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711868569) (lf 1112519960850972708) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 990869989521670158) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613844549654) (lf 878307490654584856) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 3825639449) (lf 8412526040109193527340) (lf 3825639449) (lf 3825639449)) (node (lf 69825364451415) (lf 1112518865231642718) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358756543) (lf 8707863083279293595668) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 79187223900077411688054791) (lf 3326229) (lf 990888681219424304) (lf 79187223900077411688054791)) (node (lf 99517413499013) (lf 1035944475614822484) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 806232303625043980) (lf 141300197630113) (lf 141300197630113)) (node (lf 135255434215590) (lf 120955406614536) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 29138736029701) (lf 3342663) (lf 140753461313646) (lf 29138736029701)) (node (lf 7315234853) (lf 16107601972) (lf 7315234853) (lf 7315234853)) (node (lf 16040714383) (lf 1112479278651703328) (lf 16040714383) (lf 16040714383)) (node (lf 9372022478413690945710) (lf 9395896332) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715631349897) (lf 3539315) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 8264916049926136627228) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1117015867118911640) (lf 1062946276330856496) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16712114361) (lf 122055320911886) (lf 16712114361) (lf 16712114361))) (node (node (lf 14966841503) (lf 1026927927893983260) (lf 14966841503) (lf 14966841503)) (node (lf 16711622825) (lf 1080989266974900276) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194654) (lf 6051162634893771505672) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590849) (lf 96767761055776) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110512261243017) (lf 3391779) (lf 655430) (lf 110512261243017)) (node (lf 11342766215) (lf 1135032463510175844) (lf 11342766215) (lf 11342766215)) (node (lf 43435608825863) (lf 9395658764) (lf 43435608825863) (lf 43435608825863)) (node (lf 1925347) (lf 8117206980551277395980) (lf 1925347) (lf 1925347))) (node (node (lf 6641530511650192507012) (lf 3490133) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 61026184060967) (lf 123158724870216) (lf 61026184060967) (lf 61026184060967)) (node (lf 8043744303020015894674) (lf 12013797408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 8781713105571002810380) (lf 2007251) (lf 2007251))) (node (node (lf 119859250970770) (lf 3473791) (lf 119859250970770) (lf 119859250970770)) (node (lf 134702591025317) (lf 1080981568782778396) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056411) (lf 129754385449030) (lf 2056411) (lf 2056411)) (node (lf 17114816699) (lf 9445453623052120358932) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625756950164884652056) (lf 878307491996762156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8389140525) (lf 9371909869724328706120) (lf 8389140525) (lf 8389140525)) (node (lf 12987084341976450596896) (lf 8707502788712033533960) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224686305) (lf 8191345248612301635616) (lf 141304224686305) (lf 141304224686305)))))) (node (node (node (node (node (lf 155653) (lf 141303419248833) (lf 122056528871456) (lf 155653)) (node (lf 106113677910173) (lf 1026927928967725100) (lf 106113677910173) (lf 106113677910173)) (node (lf 11658630516849915559964) (lf 1135039060915486792) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 17248821471) (lf 8117233999950018412552) (lf 17248821471) (lf 17248821471))) (node (node (lf 900812294652502150) (lf 3309861) (lf 14764703814) (lf 900812294652502150)) (node (lf 15503581351) (lf 136355549569144) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347334) (lf 1071933684510515212) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 68726792478765) (lf 9445372553860781031436) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822230220957885309060) (lf 3473751) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 61027123585039) (lf 138551887888456) (lf 61027123585039) (lf 61027123585039)) (node (lf 7852499029) (lf 1062937480976498720) (lf 7852499029) (lf 7852499029)) (node (lf 2056419) (lf 8117234003248553295886) (lf 2056419) (lf 2056419))) (node (node (lf 2214830093) (lf 3309953) (lf 2214830093) (lf 2214830093)) (node (lf 9002839869819446395028) (lf 9298167905236374257692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 140754065293382) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615709) (lf 8191093040436098662420) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 1597603) (lf 3424519) (lf 990882084149575716) (lf 1597603)) (node (lf 1351843) (lf 878307492936286266) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 720650710592782344) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 8117306057544056471560) (lf 15369789603) (lf 15369789603))) (node (node (lf 9961593097067773902854) (lf 3473717) (lf 1062970465587003472) (lf 9961593097067773902854)) (node (lf 97318121824393) (lf 105563585773596) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 1112518859862933518) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 87970325725196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 3539297) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040452239) (lf 139654620758136) (lf 16040452239) (lf 16040452239)) (node (lf 14967038163) (lf 999889283538378788) (lf 14967038163) (lf 14967038163)) (node (lf 7852433461) (lf 8191093037137563779086) (lf 7852433461) (lf 7852433461))) (node (node (lf 121506572181645) (lf 15302418532) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564851) (lf 1080987066475216926) (lf 1564851) (lf 1564851)) (node (lf 9298167940976811344076) (lf 140746078945331) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 1153060609606910172) (lf 990873288056635412) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 8707863092075386617892) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 963880284506996808) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8657575985) (lf 1062947927477813256) (lf 8657575985) (lf 8657575985)) (node (lf 129757741858980) (lf 9127378952) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 14161191059) (lf 3522881) (lf 129757136912476) (lf 14161191059)) (node (lf 128655344124076) (lf 98967589650476) (lf 128655344124076) (lf 128655344124076)) (node (lf 6376005711) (lf 9933086740) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 96766418878476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84122774184073) (lf 3309933) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849709) (lf 9371846792941266337816) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295834777) (lf 98418102501424) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 1152999578522927118) (lf 974935) (lf 974935))) (node (node (lf 12819112095) (lf 131954482806808) (lf 12819112095) (lf 12819112095)) (node (lf 3825541145) (lf 9371846803936382615596) (lf 3825541145) (lf 3825541145)) (node (lf 105784551419033653416149022) (lf 16577822828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445881521099733975230) (lf 8781713109969049321492) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 8191345257408394657840) (lf 11208351879)) (node (lf 8412490009117514285188) (lf 1026938375871692886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933327044768) (lf 1112485874379390988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315742819) (lf 9445732839631948070920) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980840616371656237074) (lf 3342667) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 15906250925) (lf 16107651130) (lf 15906250925) (lf 15906250925)) (node (lf 184723389923400) (lf 87968916750368) (lf 184723389923400) (lf 184723389923400)) (node (lf 140753663541484) (lf 120955675049996) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10671595667) (lf 3449251) (lf 10671595667) (lf 10671595667)) (node (lf 417827) (lf 7822230220953321111580) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 5369282611) (lf 6376087635) (lf 6376087635)) (node (lf 8389615723) (lf 130851414065166) (lf 8389615723) (lf 8389615723))) (node (node (lf 18144022470681) (lf 1144021518340046878) (lf 18144022470681) (lf 18144022470681)) (node (lf 16845889723) (lf 1080989267377553466) (lf 16845889723) (lf 16845889723)) (node (lf 53332690051153) (lf 76974940848136) (lf 53332690051153) (lf 53332690051153)) (node (lf 14167680481138641207360) (lf 999887084515278880) (lf 14167680481138641207360) (lf 14167680481138641207360))))) (node (node (node (node (lf 286727) (lf 9482770506746634698944) (lf 129753110380576) (lf 286727)) (node (lf 123708011454621) (lf 1135014320159031342) (lf 123708011454621) (lf 123708011454621)) (node (lf 11658900736126092673052) (lf 1144046260975550548) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101304993) (lf 8781316786604770230280) (lf 15101304993) (lf 15101304993))) (node (node (lf 1155085) (lf 3457321) (lf 14898937926) (lf 1155085)) (node (lf 26940786663461) (lf 1144052856904466556) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416071) (lf 1153057303689166860) (lf 5436416071) (lf 5436416071)) (node (lf 13429788191944845590572) (lf 666609716033650700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838675991) (lf 3178845) (lf 5838675991) (lf 5838675991)) (node (lf 12819243183) (lf 138552693194836) (lf 12819243183) (lf 12819243183)) (node (lf 14832804051) (lf 1071944680231256096) (lf 14832804051) (lf 14832804051)) (node (lf 1728691) (lf 8781316789903305113614) (lf 1728691) (lf 1728691))) (node (node (lf 51129237020685) (lf 13087604776) (lf 51129237020685) (lf 51129237020685)) (node (lf 466967) (lf 1117024659453181980) (lf 466967) (lf 466967)) (node (lf 12839492374438441861204) (lf 122057803939920) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389566573) (lf 792714902975676436) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 1071946878650204196) (lf 1409359877)) (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 74771488727048) (lf 12819325087) (lf 12819325087)) (node (lf 1876069) (lf 8781388844198808289288) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3424567) (lf 1062971565098647632) (lf 113810124955783)) (node (lf 101716705222793) (lf 16107405340) (lf 101716705222793) (lf 101716705222793)) (node (lf 1794255) (lf 792714901700608020) (lf 1794255) (lf 1794255)) (node (lf 9298226494919463764140) (lf 738667309400621068) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143619768329) (lf 3457381) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 7084252369413516525592) (lf 1450033) (lf 1450033)) (node (lf 16711868629) (lf 11006828580) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 792711604440793102) (lf 16712114357) (lf 16712114357))) (node (node (lf 52229017165847) (lf 16644595832) (lf 52229017165847) (lf 52229017165847)) (node (lf 1564823) (lf 7822320299542938452008) (lf 1564823) (lf 1564823)) (node (lf 9298154428528259072156) (lf 14764703795) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023726687) (lf 1071938082557263892) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1006706695) (lf 3358995) (lf 140748495257636) (lf 1006706695)) (node (lf 99517145063587) (lf 131954818703432) (lf 99517145063587) (lf 99517145063587)) (node (lf 96718788228421268019740704) (lf 1071955126732570632) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892455) (lf 990866690986868744) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3227973) (lf 129757271130206) (lf 1220629)) (node (lf 3288703013) (lf 125355869110316) (lf 3288703013) (lf 3288703013)) (node (lf 7449731143) (lf 1062930883906732052) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 999876089399001100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893321) (lf 3285391) (lf 10268893321) (lf 10268893321)) (node (lf 106114751766697) (lf 7084261378811794538524) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950489) (lf 990888683031461936) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 1062927584633421838) (lf 2023639) (lf 2023639))) (node (node (lf 105014166282383) (lf 878300893853155356) (lf 105014166282383) (lf 105014166282383)) (node (lf 12416622761) (lf 1080989266438029356) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862871) (lf 16577839214) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841401) (lf 8191093047033168429088) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 40134926082057) (lf 3473695) (lf 8707863098672456384560) (lf 40134926082057)) (node (lf 1368103) (lf 131956429316192) (lf 1368103) (lf 1368103)) (node (lf 6778691657) (lf 135799081844748) (lf 6778691657) (lf 6778691657)) (node (lf 16040960235) (lf 8781713103371979554824) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516071190675) (lf 3260753) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 87968916832288) (lf 6107603027) (lf 6107603027)) (node (lf 140753663525040) (lf 122055186694156) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 12550660243) (lf 3187075) (lf 12550660243) (lf 12550660243)) (node (lf 1466531) (lf 1080969474154692636) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 120958292295750) (lf 14832853203) (lf 14832853203)) (node (lf 8523833403) (lf 6493974571253223391252) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528793625) (lf 954870334661230632) (lf 53328528793625) (lf 53328528793625)) (node (lf 3959857197) (lf 1080981571198697536) (lf 3959857197) (lf 3959857197)) (node (lf 53332689952801) (lf 5903597689503081414664) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304359002305) (lf 1153009474127577120) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 792723699068698660) (lf 1204357)) (node (lf 8265006124671624773784) (lf 954870335466537012) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 1144046261780856928) (lf 8523358271) (lf 8523358271)) (node (lf 1859683) (lf 720650711867850760) (lf 1859683) (lf 1859683))) (node (node (lf 9887652997285959254020) (lf 3178801) (lf 15838576710) (lf 9887652997285959254020)) (node (lf 26940786647049) (lf 16107372568) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646728) (lf 135799216062478) (lf 1646728) (lf 1646728)) (node (lf 132507057823949) (lf 8707529812508821061644) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671562903) (lf 3342685) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221927) (lf 138553498501216) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832803989) (lf 90164651515940) (lf 14832803989) (lf 14832803989)) (node (lf 8121131109) (lf 8117288046444081840142) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813389) (lf 13087752250) (lf 10805813389) (lf 10805813389)) (node (lf 516119) (lf 9372080982320913285148) (lf 516119) (lf 516119)) (node (lf 12839492374438441811996) (lf 974928) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067180253) (lf 96766955749396) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 2483134469) (lf 3178765) (lf 1062939679261327396) (lf 2483134469)) (node (lf 55528357404707) (lf 1008913531800387648) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325151) (lf 74774777298952) (lf 17114325151) (lf 17114325151)) (node (lf 64328745918501) (lf 8117360100739585015816) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 113261375774854) (lf 3391803) (lf 15972810832) (lf 113261375774854)) (node (lf 828755251310133384) (lf 102265185058846) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925339) (lf 81369229582356) (lf 1925339) (lf 1925339)) (node (lf 69826438324271) (lf 90169349013516) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 31338296188937) (lf 3424615) (lf 31338296188937) (lf 31338296188937)) (node (lf 35737416605737) (lf 6346391613663047041048) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255833) (lf 1062939679999754276) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 8707655914397899292686) (lf 16443547861) (lf 16443547861))) (node (node (lf 52228882882575) (lf 878296495538143256) (lf 52228882882575) (lf 52228882882575)) (node (lf 9076653869361316282518) (lf 1080989266169593896) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825498701911) (lf 1071977669606621276) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 8707854076080038838292) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 999895880608301104) (lf 1543626759)) (node (lf 99517413531813) (lf 963886881576763476) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115288670369) (lf 1112467182681440268) (lf 106115288670369) (lf 106115288670369)) (node (lf 13208400238163494748198) (lf 1071931485487497224) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 46732801122323) (lf 3162439) (lf 9445804944504986124382) (lf 46732801122323)) (node (lf 7315267629) (lf 102266661453876) (lf 7315267629) (lf 7315267629)) (node (lf 7449731087) (lf 738678303241830432) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 1152998479011299340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 101715094446217) (lf 3391859) (lf 101715094446217) (lf 101715094446217)) (node (lf 864788446912544936) (lf 9371657643955939688476) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1117015867253227672) (lf 12013928496) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1693419988264583224) (lf 120955809267726) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 14966579351) (lf 963877533110681628) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 1080987067548958766) (lf 12953526425) (lf 12953526425)) (node (lf 140202699579551) (lf 1071986465699643500) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 792721500716531744) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9740205152083657170950) (lf 3244321) (lf 140749300564016) (lf 9740205152083657170950)) (node (lf 6912598055) (lf 1035953271707844708) (lf 6912598055) (lf 6912598055)) (node (lf 178127595175940) (lf 999897532962947084) (lf 178127595175940) (lf 178127595175940)) (node (lf 16040943843) (lf 6493893502061884063756) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190661) (lf 3375445) (lf 99516071190661) (lf 99516071190661)) (node (lf 1062946280693858444) (lf 136352327729216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 999887084515123232) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 129751768203276) (lf 2023669) (lf 2023669))) (node (node (lf 119857371906194) (lf 3383707) (lf 119857371906194) (lf 119857371906194)) (node (lf 3557072917) (lf 9150539909450900865052) (lf 3557072917) (lf 3557072917)) (node (lf 16846151899) (lf 1466438) (lf 16846151899) (lf 16846151899)) (node (lf 16980598971) (lf 87970862596116) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293661) (lf 1135014319756378152) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362510365) (lf 1135039060378615872) (lf 4362510365) (lf 4362510365)) (node (lf 70925010313249) (lf 8117206978352254140424) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358904001) (lf 1062937480238071840) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 96768029491236) (lf 1335431)) (node (lf 1335331) (lf 131954483036212) (lf 1335331) (lf 1335331)) (node (lf 4228243487) (lf 135799081689100) (lf 4228243487) (lf 4228243487)) (node (lf 7181492323) (lf 8781370829800298774536) (lf 7181492323) (lf 7181492323))) (node (node (lf 112161729912964) (lf 3326257) (lf 1153051255569743942) (lf 112161729912964)) (node (lf 10920724715757726105608) (lf 94568469331996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 9529876494) (lf 876635) (lf 876635)) (node (lf 132507057627309) (lf 6493974566855176880140) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429642899) (lf 3440993) (lf 14429642899) (lf 14429642899)) (node (lf 11745419407) (lf 16644964472) (lf 11745419407) (lf 11745419407)) (node (lf 52232641470535) (lf 90167940087844) (lf 52232641470535) (lf 52232641470535)) (node (lf 8389566549) (lf 6493992582353198022670) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345229) (lf 14228676692) (lf 14832345229) (lf 14832345229)) (node (lf 1564857) (lf 8264916051025648255006) (lf 1564857) (lf 1564857)) (node (lf 123709890928797) (lf 129750358917200) (lf 123709890928797) (lf 123709890928797)) (node (lf 139104664527069) (lf 999880487445512212) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 303109) (lf 3293453) (lf 120957285662756) (lf 303109)) (node (lf 55528894341157) (lf 1116999922857476160) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862583857) (lf 9127223304) (lf 70922862583857) (lf 70922862583857)) (node (lf 130307497681061) (lf 8781442887394336833544) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5570207763) (lf 3277117) (lf 1153052355081388112) (lf 5570207763)) (node (lf 12550774947) (lf 123156577386536) (lf 12550774947) (lf 12550774947)) (node (lf 15906480269) (lf 999880487445356564) (lf 15906480269) (lf 15906480269)) (node (lf 13503584176538449985582) (lf 792710504929165324) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10330428896601853558792) (lf 3178861) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1369129474381430824) (lf 1080959578281459736) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101239497) (lf 96761721282608) (lf 15101239497) (lf 15101239497)) (node (lf 2023543) (lf 999877188910628878) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550765582) (lf 900827138058944536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8120639541) (lf 9297969755648862617644) (lf 8120639541) (lf 8120639541)) (node (lf 52232909938719) (lf 1071978765091717214) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578824415) (lf 8781650059574266019860) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 9597689991) (lf 3375385) (lf 999895880608383024) (lf 9597689991)) (node (lf 125906229502117) (lf 131955624009812) (lf 125906229502117) (lf 125906229502117)) (node (lf 869299194036617376) (lf 1112477078286237708) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 135255904018598) (lf 8707854069482969071624) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926403915789) (lf 138550545711156) (lf 59926403915789) (lf 59926403915789)) (node (lf 130856783569038) (lf 792721498770374688) (lf 130856783569038) (lf 130856783569038)) (node (lf 141303419363565) (lf 1062926485121794060) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10805780617) (lf 3252619) (lf 10805780617) (lf 10805780617)) (node (lf 1080969475564880040) (lf 1080958479038251036) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1794139) (lf 1112518862144634928) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 8707863079980758712334) (lf 17249018041) (lf 17249018041))) (node (node (lf 122606218043535) (lf 1116999920441557020) (lf 122606218043535) (lf 122606218043535)) (node (lf 1531963) (lf 1144046258828066868) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161129118) (lf 6493884492663606050824) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889394241) (lf 8707655924293503942688) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 756688309476966532) (lf 3457315) (lf 129749620490310) (lf 756688309476966532)) (node (lf 15503532199) (lf 1144039662764933220) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 12013633548) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056427) (lf 8190993956846249820172) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 3539285) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 34637904994319) (lf 125357748158536) (lf 34637904994319) (lf 34637904994319)) (node (lf 1744981) (lf 10738393120) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 9445804899425009385484) (lf 2007219) (lf 2007219))) (node (node (lf 1286173) (lf 3506559) (lf 1286173) (lf 1286173)) (node (lf 134702322458773) (lf 9371909845535072895004) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 135805524607046) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 6493992585651732906004) (lf 16846119099) (lf 16846119099))) (node (node (lf 87046201075363972919820312) (lf 900814488306286603) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8389140509) (lf 1080987069293789256) (lf 8389140509) (lf 8389140509)) (node (lf 12987084341976316379168) (lf 8781289765007005958152) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224686273) (lf 120957017227296) (lf 141304224686273) (lf 141304224686273)))))) (node (node (node (node (node (lf 286725) (lf 9482770506747171700960) (lf 8707863089876363362336) (lf 286725)) (node (lf 106113677910169) (lf 878307492130979886) (lf 106113677910169) (lf 106113677910169)) (node (lf 11658900736126495391788) (lf 1144046260170244168) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 15101321377) (lf 8191020976244990836744) (lf 15101321377) (lf 15101321377))) (node (node (lf 900812294652502148) (lf 3326245) (lf 1062970465587003462) (lf 900812294652502148)) (node (lf 15503515783) (lf 138554572824700) (lf 15503515783) (lf 15503515783)) (node (lf 12027736550504451858438) (lf 1071955127001006092) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1639378441399517284) (lf 6051198665889813790732) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1237015) (lf 3490135) (lf 1237015) (lf 1237015)) (node (lf 11142328850567662002214) (lf 139651399532616) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241820693) (lf 1112518861070893088) (lf 6241820693) (lf 6241820693)) (node (lf 2056403) (lf 8191020979543525720078) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521677) (lf 13087473688) (lf 51129505521677) (lf 51129505521677)) (node (lf 1098977826827436180) (lf 9371954881531346681884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332555767837) (lf 120952453726259) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492573) (lf 90169885884436) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 873787397950718084) (lf 3490055) (lf 999889283538534436) (lf 873787397950718084)) (node (lf 15235063971) (lf 963877535123947578) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 738665109102297096) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 8191093033839028895752) (lf 15772475619) (lf 15772475619))) (node (node (lf 9961593105863866925062) (lf 3506485) (lf 1071977664975962192) (lf 9961593105863866925062)) (node (lf 101716705222821) (lf 109961632350236) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794253) (lf 720657307662549012) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 8781370831999322030092) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 3342691) (lf 1253401) (lf 1253401)) (node (lf 131403384938639) (lf 139654889193596) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038103) (lf 1112511164757819428) (lf 14967038103) (lf 14967038103)) (node (lf 16980582645) (lf 90169483231246) (lf 16980582645) (lf 16980582645))) (node (node (lf 990879889489035404) (lf 15436636262) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1466535) (lf 9371954882630858309662) (lf 1466535) (lf 1466535)) (node (lf 8265136760400524181660) (lf 140754065293392) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1139548161054703836) (lf 999880487445594132) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11074117765) (lf 3260687) (lf 8781650068370359042084) (lf 11074117765)) (node (lf 88255274414894044026257412) (lf 1008916280780783688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8657575969) (lf 1062924286836965384) (lf 8657575969) (lf 8657575969)) (node (lf 134155788370084) (lf 1062924286098456584) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1237139) (lf 3547567) (lf 130856648556636) (lf 1237139)) (node (lf 128655344107682) (lf 105564659515436) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449747535) (lf 16577101844) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 8707655913298387664908) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268893333) (lf 3342701) (lf 10268893333) (lf 10268893333)) (node (lf 106114751783081) (lf 1080981568514342936) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711852185) (lf 96765009854512) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 990869989521752078) (lf 2040055) (lf 2040055))) (node (node (lf 14966595743) (lf 1116999920173121560) (lf 14966595743) (lf 14966595743)) (node (lf 8120639529) (lf 8265105209906579554348) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664121374) (lf 15972810803) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881518900173848766) (lf 6493992592248802672672) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 747680011046158471) (lf 3522841) (lf 120958090969136) (lf 747680011046158471)) (node (lf 8412526037914533249156) (lf 131955758227542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027619828400288) (lf 76970511982604) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8255283307) (lf 129751499767816) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840614172431630340) (lf 3178833) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11611185293) (lf 136351925076026) (lf 11611185293) (lf 11611185293)) (node (lf 184724396580942) (lf 135800424022048) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507124990128) (lf 8707854071681992327180) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12550660253) (lf 3473785) (lf 12550660253) (lf 12550660253)) (node (lf 417811) (lf 1080962877084827676) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 12013142086) (lf 8255168603) (lf 8255168603)) (node (lf 8389615707) (lf 140747018862606) (lf 8389615707) (lf 8389615707))) (node (node (lf 35736342749213) (lf 878296496611885096) (lf 35736342749213) (lf 35736342749213)) (node (lf 2056379) (lf 1080973874617188416) (lf 2056379) (lf 2056379)) (node (lf 70925010329693) (lf 8707493781512778776584) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002361) (lf 10737991712) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 286739) (lf 9482770504547611443392) (lf 130852622024736) (lf 286739)) (node (lf 123708011454617) (lf 878304193998700596) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9150621006130030886998) (lf 4362592315) (lf 4362592315)) (node (lf 141302345474209) (lf 9445399573259522048008) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1206980094170578948) (lf 3506473) (lf 1062971565098647622) (lf 1206980094170578948)) (node (lf 22542605918217) (lf 94568200896536) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 806234502782550030) (lf 4899528713) (lf 4899528713)) (node (lf 1639378441399468076) (lf 8117234002149041668108) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5838659603) (lf 3195229) (lf 5838659603) (lf 5838659603)) (node (lf 11879702671) (lf 16107880534) (lf 11879702671) (lf 11879702671)) (node (lf 14295916693) (lf 1112519960582537248) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056518695862450) (lf 6051252710184853962766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361941) (lf 13087637548) (lf 6241361941) (lf 6241361941)) (node (lf 516147) (lf 1144046257217454108) (lf 516147) (lf 516147)) (node (lf 12839366271999406669852) (lf 135804584968272) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389501021) (lf 792714903646765076) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 990882084149657636) (lf 2483101701)) (node (lf 24741763391523) (lf 900827140743299136) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325179) (lf 98415418064904) (lf 17114325179) (lf 17114325179)) (node (lf 7315693667) (lf 9445471630853560107016) (lf 7315693667) (lf 7315693667))) (node (node (lf 113811198828687) (lf 3473719) (lf 1071978764487606352) (lf 113811198828687)) (node (lf 6789194545579406164104) (lf 136349911810076) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925327) (lf 81368558493716) (lf 1925327) (lf 1925327)) (node (lf 9298240007367613317292) (lf 738667310071709708) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619751945) (lf 3539301) (lf 18143619751945) (lf 18143619751945)) (node (lf 26941189365801) (lf 7379400274593406222360) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150809) (lf 16577232932) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 8117360104038119899150) (lf 16980549861) (lf 16980549861))) (node (node (lf 34636831121423) (lf 16913031292) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023615) (lf 8265042157312772997160) (lf 2023615) (lf 2023615)) (node (lf 9298167940976408625308) (lf 14765416540) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 69827243663455) (lf 1153002877057892372) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1543577607) (lf 3391763) (lf 8781713118765142343716) (lf 1543577607)) (node (lf 125905424130211) (lf 1117002671837872200) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115691323553) (lf 1071931486091722760) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365639) (lf 999873890375827464) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 15944596496403) (lf 3260741) (lf 130856782774366) (lf 15944596496403)) (node (lf 26941055082509) (lf 16107536428) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302181903) (lf 1112518860265586708) (lf 5302181903) (lf 5302181903)) (node (lf 140203773452463) (lf 9395814412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520954912905) (lf 3309935) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 7895918118056491204636) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711753881) (lf 999895880608145456) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 1071934784022380558) (lf 2039929) (lf 2039929))) (node (node (lf 122606352326799) (lf 878307490923020316) (lf 122606352326799) (lf 122606352326799)) (node (lf 12416622745) (lf 1144046258291195948) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862863) (lf 17180917811) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023841377) (lf 90170691190816) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 9740061028098481635332) (lf 3490079) (lf 8781650074967428808752) (lf 9740061028098481635332)) (node (lf 2751782947) (lf 1117015865977405536) (lf 2751782947) (lf 2751782947)) (node (lf 6778691589) (lf 98415686582284) (lf 6778691589) (lf 6778691589)) (node (lf 15906726115) (lf 9445795890026731372552) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339626131) (lf 3293521) (lf 99516339626131) (lf 99516339626131)) (node (lf 130304007577765) (lf 123158187999296) (lf 130304007577765) (lf 130304007577765)) (node (lf 5704933395) (lf 135800424103968) (lf 5704933395) (lf 5704933395)) (node (lf 974947) (lf 8707863078881247084556) (lf 974947) (lf 974947))) (node (node (lf 14698373279) (lf 3219847) (lf 14698373279) (lf 14698373279)) (node (lf 1466515) (lf 9298023790048298139676) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 122057803939910) (lf 16846135515) (lf 16846135515)) (node (lf 17114833147) (lf 720657308937617428) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293663) (lf 1026927928699289640) (lf 53330676293663) (lf 53330676293663)) (node (lf 8389091381) (lf 1080987068756918336) (lf 8389091381) (lf 8389091381)) (node (lf 70925010329633) (lf 6051171642093026263048) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358969585) (lf 990879885126402080) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 792723699739787300) (lf 1335429)) (node (lf 1008911880453079196) (lf 963877534721294388) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341807) (lf 1135039062794535012) (lf 4228341807) (lf 4228341807)) (node (lf 6913040483) (lf 720650712538939400) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 3211569) (lf 15972810822) (lf 112711552966797)) (node (lf 31338833158153) (lf 138548666662936) (lf 31338833158153) (lf 31338833158153)) (node (lf 745551) (lf 98415820800014) (lf 745551) (lf 745551)) (node (lf 132507057823917) (lf 8781316788803793485836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893319) (lf 3162463) (lf 10268893319) (lf 10268893319)) (node (lf 105015240155279) (lf 16107995236) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443416725) (lf 98417297113124) (lf 16443416725) (lf 16443416725)) (node (lf 8121131093) (lf 87970459942926) (lf 8121131093) (lf 8121131093))) (node (node (lf 14832378013) (lf 13087801408) (lf 14832378013) (lf 14832378013)) (node (lf 319511) (lf 7379454321087469649950) (lf 319511) (lf 319511)) (node (lf 139103322218715) (lf 2023504) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719085) (lf 8707655917696434176020) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 106501) (lf 3195149) (lf 1071946878650286116) (lf 106501)) (node (lf 29140078370853) (lf 1026927930309902400) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 135798813491208) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8191147077034557440008) (lf 7315693605) (lf 7315693605))) (node (node (lf 113261375897743) (lf 3440955) (lf 17180917840) (lf 113261375897743)) (node (lf 828759099802173576) (lf 138549069316126) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1053962173398220994) (lf 81371847065620) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826438291503) (lf 8707601870102859120652) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84626873552489231146975240) (lf 3457383) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11215908654132681343016) (lf 7379409281792660979736) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16711868617) (lf 1112518861339328548) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 8781442890692871716878) (lf 16443547829) (lf 16443547829))) (node (node (lf 52231030431759) (lf 878300893584719896) (lf 52231030431759) (lf 52231030431759)) (node (lf 1515577) (lf 7379481350381815316524) (lf 1515577) (lf 1515577)) (node (lf 53332690001951) (lf 1112519964609069148) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985951) (lf 9445723839029763080212) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2617368583) (lf 3227925) (lf 11811733552) (lf 2617368583)) (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 666609714087493644) (lf 141300197695665) (lf 141300197695665)) (node (lf 135255904018658) (lf 1152996279988125704) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 29139004497941) (lf 3211591) (lf 130857722298476) (lf 29139004497941)) (node (lf 59926672416781) (lf 105565196386356) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040845519) (lf 806234503990509600) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762365821102) (lf 990868890010124300) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268876937) (lf 3473779) (lf 10268876937) (lf 10268876937)) (node (lf 8855301943827497320616) (lf 6641602571436743295004) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117010369560772760) (lf 11812134960) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 1693423836756623416) (lf 8707854072781503954958) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 12819095695) (lf 1008892084880637963) (lf 12819095695) (lf 12819095695)) (node (lf 16711688377) (lf 1080969475765305396) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161194702) (lf 5239505895649074839560) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70927023611969) (lf 8117360113933724549152) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 9740205152083657170948) (lf 3277089) (lf 120952453726278) (lf 9740205152083657170948)) (node (lf 11342766243) (lf 131956697751652) (lf 11342766243) (lf 11342766243)) (node (lf 1459221260487163908) (lf 999876091076919308) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 16846282987) (lf 639588117598289932) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 138551351017536) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1112511164489383968) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 130851279847436) (lf 2056437) (lf 2056437))) (node (node (lf 119859250970780) (lf 3408255) (lf 119859250970780) (lf 119859250970780)) (node (lf 93091568007182266614972436) (lf 9298113862040845713436) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1827035) (lf 974918) (lf 1827035) (lf 1827035)) (node (lf 17114816747) (lf 8707583860102396117012) (lf 17114816747) (lf 17114816747))) (node (node (lf 53330676293657) (lf 1144021519011135528) (lf 53330676293657) (lf 53330676293657)) (node (lf 8389140533) (lf 1144046259633373248) (lf 8389140533) (lf 8389140533)) (node (lf 70925010214945) (lf 8190993954647226564616) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224751857) (lf 1071944679627030560) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8707655926492527198244) (lf 1597575)) (node (lf 6644080675) (lf 1116999922052169780) (lf 6644080675) (lf 6644080675)) (node (lf 8523341871) (lf 806221308240166920) (lf 8523341871) (lf 8523341871)) (node (lf 13060772241828668530722) (lf 6493992579054663139336) (lf 13060772241828668530722) (lf 13060772241828668530722))) (node (node (lf 112161730035853) (lf 3375413) (lf 1153052355081388102) (lf 112161730035853)) (node (lf 10920724719606218145800) (lf 95667980976156) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 745483) (lf 12013649934) (lf 745483) (lf 745483)) (node (lf 139104127590605) (lf 720652910891106316) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 3473761) (lf 10671546503) (lf 10671546503)) (node (lf 16040452263) (lf 16913399932) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 135800692539428) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 738668408912248846) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521223348365) (lf 14362894422) (lf 88521223348365) (lf 88521223348365)) (node (lf 1515687) (lf 9371720695450234617886) (lf 1515687) (lf 1515687)) (node (lf 139103322218701) (lf 135805524607056) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445872513900345131228) (lf 9932685332) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 8707854084876131860516) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1135014321366990912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362543153) (lf 12013600776) (lf 4362543153) (lf 4362543153)) (node (lf 134706081079461) (lf 74772159971336) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 10109185075051545919507) (lf 3309885) (lf 122060555403356) (lf 10109185075051545919507)) (node (lf 12550791331) (lf 125355600674856) (lf 12550791331) (lf 12550791331)) (node (lf 129757137707148) (lf 999897533499818004) (lf 129757137707148) (lf 129757137707148)) (node (lf 13503584176538181550126) (lf 792710505600253964) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10330428900450345598984) (lf 3195245) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1369129474381414440) (lf 8265006119719660945432) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950549) (lf 96765009772592) (lf 16711950549) (lf 16711950549)) (node (lf 991351) (lf 9530032142) (lf 991351) (lf 991351))) (node (node (lf 10551960982613777367054) (lf 954870333587488792) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362543145) (lf 1080969475228434476) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451359) (lf 15838576691) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 9445732846229017837588) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 10134560903) (lf 3408153) (lf 11811815472) (lf 10134560903)) (node (lf 125906229436549) (lf 1135023667417153620) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 806234502648332300) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108016365720846502) (lf 9445723832432693313544) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234829) (lf 105565599039546) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412361) (lf 1112485875721568288) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 1071933684510752780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416458905) (lf 3375481) (lf 12416458905) (lf 12416458905)) (node (lf 1080969475564863656) (lf 9297933718055750565916) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 6376104027) (lf 1071953475719815216) (lf 6376104027) (lf 6376104027)) (node (lf 1153058410315284664) (lf 8781650056275731136526) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122608365592719) (lf 1144021518205829148) (lf 122608365592719) (lf 122608365592719)) (node (lf 1414197357364863026) (lf 1080969476167958586) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 9371954918370892693662) (lf 630578719320277000) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926620958785) (lf 8781442900588476366880) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 900803497552822404) (lf 3195173) (lf 130849266335814) (lf 900803497552822404)) (node (lf 11745419427) (lf 131956831969382) (lf 11745419427) (lf 11745419427)) (node (lf 56630687883271) (lf 9396215820) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 78074720927756) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 3359063) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 61027123601455) (lf 126457259802696) (lf 61027123601455) (lf 61027123601455)) (node (lf 6241820755) (lf 16577200160) (lf 6241820755) (lf 6241820755)) (node (lf 2056439) (lf 6051198666989325418510) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 3178881) (lf 18143888187405) (lf 18143888187405)) (node (lf 828761849185206420) (lf 8412724189696705167388) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057755) (lf 130853897093190) (lf 68725987057755) (lf 68725987057755)) (node (lf 9372081034554964132026) (lf 738671707447132180) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756967207516225564) (lf 900827139401121836) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8389042221) (lf 9371954905720602493000) (lf 8389042221) (lf 8389042221)) (node (lf 15101321437) (lf 6051198663690790535176) (lf 15101321437) (lf 15101321437)) (node (lf 141304224555201) (lf 8707854082677108604960) (lf 141304224555201) (lf 141304224555201)))))))
set_option maxRecDepth 524288 in
private def p40544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1264577868b0f96131426384c90982496c92a8f431e7a1114932925d1e21498e3019262a4cb13242628f3d12862534488893f12de260426084970bee1f843d5926524be3cea932c56b2461497630392631e76196492e52638976068c2b585dd0b4e16ac3de92618e621e8292fc1890b2149762f88b14a4b71264577868b128a246441e84c90936495473b922f0126482c019817d1e763c0492cc0c30f49495624c8aef0d1624fc4b788970982495292bc02b245d495605b82f7249b111419d4aef898e1324260909b1e82111492a8aef0166004c91f90870be24912577c445249a1f2c19684631fd217dc577525589823b4491c896f112e0cec17b80b90036007402e8e470056024441e8919117e494c0be81910f4a421a929c40907ba494633c82c8a473130491c924f80ba02ca926c445098a423c2f192450bfe421a925c18501254916262908f248a05f40c78fa12493030c923c57702e949162648f410982125c2c889131232226c921c33b05ee02da920c4992476423a91fc4bb247b068c04d523b85aa1a2a91cc837127e12643458e471da248de0158090a46b124c14a84e9067e48ce8f988eea46317fc2ee522f8932483a916c74d0e921782915c4df0936178c2d484fd238948a625384a3244f1d343a485d6a44b12a418e82290585488e0ef8433017148861128026a43f0c6c05a521d805601ca90dcfe924163a7a90cc6e10dad485e11282c8a42b073c2ee52138f721772908c22504c9483e8ff8090a41b1314846520b8f1e0b7c0c892098d1643a404952078d16177c489520588a611641da5203894a48061b7836d004d47fe874868aa3fb0a5411f51fb8f1e164a8fcc28b067d47de3c0868aa3eb0c9405a51f39232226a8f8c1cf0bb147be478891509c6125c2c751c5806e47128f6c01523d712f40505115897244528f4c089006605fc04751e7839207341da425784e6095a8f2c5f309d1177e48c89448bb7177c25685da8d8f12bc25a85d88d831b1c36084b6a2d71d24217916a8f8b1d243e251e38eea1e828f0c36901e20f3c1c151df80e22106420896d105147760a9821aa3b7180c2d548e591ca12828ecc8cb11d1475e01b809109c6475641f88c311e1474e214845ea3a30134048883900e646564ae882c92e746544b951cf908647364b7893ea39710a43fa84648ebf25d44b943db8e8e0f6c3af51c9841a118a8e3d1c10121232e4b788caa38b023c8e1c473238320fc46188d2a37f23644ae8844a37b245c4b688e6a3771d0c12b51b982ae01fa451c965114546de82f91b5891a415a8d9c27d0cb546c61d68162a35f1d242e687c5075a14a28d6c7470ebd46ae0ae807ea353057410a51a78a1a1c3a8d2c15301f545863a383db22c1468e21986d4a3430f4c214835308bd467e07b85a6a33b1cfc38b90e30eaa23fe8ca88fe8f3f1e7c13250f585360e6487a8888a26306ec1cc913110d5466e3a4876f0f8146664b888f6a313462409e519786d20f2c3998382a2db1d2c8b648a987321d54454919592ea257a8c3c3c70e7e461a446c9511119464e1e5845ea3231a6c32c496392ca258a8c7d01d05a63ad28c6c72f0f45462e09f9189903a25a21c3c369070d461e14f8755230b22344a88966a3070da41e58382914322844b0518183f645fe41b917d92de21ca3cfc72f0d261904382879e918b1ccc3d1481f903e2312430c96510c145ee066813aa2f3241449bc951126d45de3a3872922da0e7c3af51758e8e1cb41e8875ea2e725c442f495390ba04ea411c82312a61bca8b8d15510b945be450885ea2db188432d48a192e222828b5c77b0f8945a641188a9073124c64ba8930a2cf01b470451658276458e1cc90f510b94586393875e90cb1c241da481d903a21928afc36b0e921dec387438186d20e021c2c369070945760ab8082a2b724c44ba885ca2b308e414d5157926225d4444515592ea23fa8a9c76f0f8545463398858a29f18340a9914d8342086a42cc22505850a2611182888f53253442c47a58ae205d21bfc36906fd19663d486f70f49192e39887a68c8b1d2c14086290cb1119e32286f90c95118e233839d08c5452e1ce83ab056945260e39147818605d28a2c19f2287011404d514188ae11441da513f85e612f4023809ca27b250489dc95d119944e61e982b7226f0eac22f5135897601140d2809aa2670e64448913192ca22b2897c2ed013944b61ec836f0226438215cc27d0cb90ace159839f057144ae01a82cf012244a619c9127906e25bc44b512586221b52891c091224320e440cc819119a11d288fc3cb08c1447641d911b929a244288cc63708e9445e31b803d08e9445633984b6a22719b425b511185d61aa2887c14f01f5443601e8475048e442e468888592322212884c5730e1d441e18090fca20b15dc25b50e7806a439c04851038f1e1a32048c0890121440601e8295091e43fe0298072a1fb022c05350fb861e02d287cc5210de6240487bc97112a923564b688d4a1eb25d445450f385520202878c059014d43be41a90ed92da2102875c149076943a64a289191079439e12190e5907222064ae88809243248c49050e389d61482870c74b04fa0ed286fc4db0171113620981ef08991b3e3a486cf0cbf0a1432f50dd8a5204642ad4c0f8e861d1460742578c2e194a125c24b04ae009a3a8c73f0ea1) (q (ReplayFast.packedGroup 6 0x36a975d2eb0f02036c97692f18996130c85552ef82fa15c42d552ed897615ac93352eb81b6133c2618f4b0996130c85592bf89863b6c26684c309824ae416a84c1257e3fda974c94d105d4b9e93988e8a5cb076492452e3927e25bc474485585ee0cea03bc96f10a901d603b800100e90eb61d6845c905b0cfc416895d11314b8684684d31e7d4b7e01b849b0b5616940be84fd2386025296ec3dd08094b6e41d927904054b6607492d392ba215a968c9631239240e4b28902a58b0894133526d88d619ec25b4f3d8cfa19ec38740db81b63cf4936907d258a1e249689080a4db036c93692d321294b5e1929270a5a71e3c84252438f72490a8edc56b23b549b679e84c501b649b4969908ea5ab017401f8080a5a713143c4909325a312ec3c0819d0ae24b3e30585aaa547080c4788879918621e2936cf3d0976132406d87810ad649b47a0878925463d12936c1d924d94b3625b92cb8cee19d4387526d81b61e0479e84c725961e2484d856b24d94b2e2b592cb24db12ec260832524d94b2e263856b0976427c951c60124cf06742d54f3d81b6126c24c8f3d24ce4a8c84252c9839e484a962d07d0f1e41da933ced10f1e3b2a906c44303fd3cf606d8f3d241a499c83d84c5211e1e24849860f0ae24b12963c2c9003a02e2962c7812455499e3c0856b0c0648ae0cb85aaa41b483479e907b09821324263922b1e82426c0e79244a457132479f80db0f12131c25384c1039e493c0599267003648ac0be8174a4cf3b549098ed2a457130426385b101b61e240e7922b24cd4b0e254826706e210141ee82c8a4572bbc24d8093107e230c47880db0f0248aa960c29100e548ae253849309d2065c91552bf88864ade95b9240a573076492e4f3d9e7a132483d4f3da41a2bbc260849b1e7a4ae47648fe11e72024c22192b6a5733cf495c52bd803a0b2279ecf3d1e22061473b52b99e7e131c57784c11fce110c95c92bb83b2491295cc4c109363b4c04992b7907a246444d92b586760bdc0ec80b6a56706a405c520da41a41ea958d17320fe134483c5173898e131484848f7a2e623da957c1c7248d4ab60d085a681b7036c83d52ab824e03f2954c57702ed4a9e11582c8a427182490952a58f7e1772951d20b21294a863dc86d6a4ff011c93f529f896e4a76235870ea53719e494b52998cf240ac94bc2e710b14a5611282c0a52708941305289832a4a2404d48bb92de22ea948c3d508b94a3e2f38590a51b0de4080528ba40a0862944c4a702e94a1e0a7807ea50b10dc19d5283896a0b22940c04724f70894934525b8aee05ea925c2e705813f960ec92589e7b07640be8f3d1d3e06042bb91471d153cf60be81850322062c7f192591edd30c64a688bc95df0b541698ed0919b230c41f40db89321324263925b15de3f947a0868b0992131479e80db038e3c4206dc945123220f44a1894d122222f449f896f10e613242628f3d0352110c6188f3b0ad6490473b80db02fa060478080c3008a420c0bc8f4507ba17dc203820106e2049c07d40db8992250c4a6891118623cec4a28919107a490473b84c51e7a110c45e894112ba233449f896f10e606a40fc81ff081a137c2fb8f4521063c0406e80db08e5490624d924a9fcb2bbc0e18fe4a10715ac25d81a50c02486a7f2c4c9098e496c26284c124f63f949208443127e25bc44b833b05ee420c721927d80ba02d2841d27b098a3f949208943129a2444618908308861324263925b127e25bc44b833f117a21cc8478aef0352495c14a8ecd204e12ec023927d02fa49fe17380a0a4fb07e42068127025e0dc47ce81a50a2a041293dc1d915dd49e64a68876a4ef225c19d527580ba47d2939c96f121d49c633c86d6a43714542d34e4987ba385633c82c9004a12da6c1c01d24a52bbe2648aef1e7d30c624b927295df1324263925b15de13142608e15249e360c7218e49185e30c472592670c121ee42ee85db0aea02cc05b806500c60ca490292709b07385426384c50982486c6c19091248b0c9405b521b898e1314264925b15de486c19686590dda2c7a49ac93512ca25e26c1c4c70992496c70a84c10c12491405980b700ca018c1928d82a4e31d3410c853b02be202c1da86fd0f4d360e6c18d7f240a065410b5245a12a495c767521b8982486c922927124ba423c92b8ecca4e3427492b8ed4a48b426c92b8ed2a43748fc00980b29c2b1324263925b15de13142608499092e493c90d8e151c8e499c34592711c81486e262908d1fce486c24c84c9098e496c221924524ea1a2a922d0870be6491293ac49712862534488908524e717cc92f52458992131c92d9245210d49c62f9818924df250c916d11b0b21486e7f384430992131c92d8aef2436130424c84bb0ad648b484f909d0d1624fc4b7889706760bdc936c0b9003e49ae33c84b6a45b13042b5922d0886126493287b90f76426c6bf868b127e250c4b7894d112e22f419d833f05ee0a2c14a80b9205a004c00e806500c60ed4934837106f210340c08fa2a4d30b9c13052438c0a177291cc56b0bb9486e260921b088648e44b788972485499e7218e491c9649762b587b924b9486e26284c70982126c24c8fed1fca3fac90d87b91fc649962b5925d8c02177292dd25b05aa3d0292dc2cb059a0b54815909b24ab0c9433c88589c2b3c449278e1495df) (ReplayFast.packedGroup 6 0x2464461889b117e234c19d833f05ee0a2c14a80b9206a004c00e92530f02123c23a92df0c5a4b0a49fc4c3128a130424c9083117b1a2c49f894312de253444b88bd06760bdc6c180b8a107014c26189450982126c3c087891dc200ac049883d106e24644b7848f113622fc41592df224601cc19d91010c5a0a2c17b90390172004c00e92c290af1304366924f01b6130c1bd89450936126442b90831bc239349058e52a107036c366837b09862514260924f10ae368485980db0986495c76d4da1898636843c790b29b43130c8514857888a132c26184c110ae393c92e8e56928b0b5495c4857888a10dc26584c30936251476c90ad2162495c015860f01261e0441c895d10ae065c2b885a90f4a085427e80bb0186049c0718fa6928b111426184c10936180c2b5925d21763b8492b802b01261e0441f88c311a6123c23984fd032e16a21bdc4cd0996130c24d849921723b7c85781cf2416429c1bd817d0316420a1bdc4990986133485c82d51dbe130426590af039e493c72a802b012220f448c89450d1218b441c895d10ae22fc44d92570f1242f424d920b214e49943db87bb0ad6180c2ec87811b46368490d833b067e0bdc1458295017240dc009801d00ca018c13392c3076a0dec2d2926d09ea1c3a90dc4cb099a130c8578603086e0fdc0cb87a5042a420c05d812701c13f962ff921a993349bc3454b6f85ea0c944aac679242d21564aa86f28d9b036c26684cf0996130c2608499092e1b345b78855214242bc8568f491fe21e3c0c482d508861a2c49f894312de253443988bd12221034204859306e213f492281a924964ad47d3485581b6215426190b290ab2dbc36680db099e130c24c849705aa3f942218855035232647a3878f03121a2c49f894312de253443988bd122210342c9837109fa492c78192b581ba07e2925c0450332030c0814c9983b2215622182d5099a133c26184c10932125c95a924b19323d1c7a7878f0d1624fc4a1896f129a225c45e8911081216441ee85e30bea3d443dc85dd096a215436d82c9045608a432d52b582fa06040c49269a4923e92925c4c108860b5426684c30932492c93484c30f1e428a925c4c1249e110c16a8499214e39543c7868b127e250c4b7894d112e22f419d833f08120bdc14a83dd017240dc00e924aa4d31a2c4a1894d117a49a293bc01d04c93f9606d84cf09863c4c0ec8fe4a4d31024922c3dd064a19e49634fe581b6130c26084cf1e2613349228ff696df1b3406d84cb0986126c24c8b6f21423b6490590ac96df1b3406d84cf0986126c24c8b6f1cf23d1c9058f4c96df036c26186cd16de110c26092b703b2036c26184cd0d9a3f94260924490df248c4374fe589361264853920b1dbd2dbe24d84991fea3fbc9058ea08d9b036c26784cb0986130424c86cd0bc62dbc25d8fe524ee42c48568f491fe21e2422282d50d1624fc4a1896f129a21cc44b88bd24d206a40ff817d03023e9c2b880c3008a14540bc85ad02061ccc8f152778bfe1b32920d2591f5d420e92c8fac9fcb182c3664b6f8bc6133c261832d210618042318b6f1cf23d347898f51030a110c55287890b422bda5b7c5e32106180426184c11fca110c93b8edd05a606145b79240a4ef130c26685e3210618047f28443065a13040ec8463016e49dc0be8185030249647465277864a42f4374878916da16845fa5083899e132c26184c11db242b47a48ff105ae061422192ed16df20f441b891912de226c439833b03fe0bdc0d480b68d9b036c26784cb09860cb424c908308c649dc25d86cd1e923d347898f510ad60b5422187890d16250c4a688bd16de05f40c085ab0b4e3c0c39880c30f4238563ba817896df132c26184cf1e9215ac2668f4f192e326425d84c108120f745b746cda4ee12ec26584c309321b3485890ad1fe21e2422282d50d16250c4a688bd1c2a05f40c092ef1f4e15c406185a702f21cc48f14e158996133426190af098210242b883dd097638525b7c19d16de273c0bc85a7096e032c39892caa4d30cec17b80b9003649a40be87a4a4d310341b892688d9b49dc196846309864ad47fa84430d994ae616582cd24aa40d2366c4c3099a42e42b584bb098207642ee80b70d921b3451d84b6a56b15ac93b84c109320b5495c8443257e1a2c49f896f112e4ad295fc4bb25771e0493352b989863fca93bc4cf0986126495c92771cf23d347898f5105ae1e248ff9240a573132c26184991db242c485682d70f1247fc9765277898613047f2844324ee4ade76e82d3256d49de0ec82d50886133426184c1093202dc17b92b90f121a2c49f896f24ed4ae695d90bc9fcb12647fa8ff91d420b543c4868b128a246441e92b902fa062c7f28f70a573126c049508381b6133426784cb0986130484190ad1e9a4ae485c508381b6133426784cb0986130424c82d525d61a2c4a1894d117a4afc25d92f11932325c7a48f4f1e2615ac22190831e06060420483dd033a05e42d5802301961e6496652f1a5e64bc2934c443249e393c19d833f05ee0a2c14a80b92062004c00e9268a5e7126416a868b127e25bc44b92f525e538561928e149c93392420452f58886130495a52f3899a130c26092b91fed4afe24c82d525d61a2c4a28919107a036c26784c325da4afc73c92411e254bb626584c31db249047f852bfa57e))) (q (ReplayFast.packedGroup 6 0x12742c853278326438a990c01705854c2e2bb8948a5e306d445945018a0e11e2279c5010a3a02f42794149829225c296bc04926414ac64298978a54b010c154807ca4cb113c985525d8056023a92bc04d0149484e985807c82a30b5c91b4143828605441da51c58636136c05b5173809a43f287ac4af0585438e06180fca1bb024400090fc930b088443d4983860243c24bac66306021af24b8c2a5055a0ed24b7c04d12db20d487690fc92cb0884457495d805643d233bc6ff0ced256e04491c492b300dc89149578e9a43724a8c4c325e1021e2618086929b0b84993494989ae484a496c4d72549095e3a182568cab1d0c32a46538e86194a1efc36307bd14863a2852092571d1487147578e7e1d5a3a9c73f0ea51d5639f87548a471d1429147b38e821eca3d8c7410f6102a604580a886ef0d841bb40ab811602aa052c08b0149023e044808e81270224049409581120252493c19324ad248e46392b09233136c96b491789b24992463c4c322e5230e26b925c904f231c41348b9918e22e2449c8c71125219e463886690a72594429482592ca209240dc8c31035230646188c0910f230c443485b9186216a425c8c3109522b64b788ac802325bc008487f92de21fa427c923109d20564918814920f248c48348fb924623ea110c9510441242e4a8892c90ab25c442a484d92e22132410c971104123ce4b8892a916b25c445a40bf92ea02fa02dc97500b521a64ba886891c724644c248bf923222fa470c94d1305205e4ae881691b3257446c487d92da21f2409c96d1025237e4b6894891bb25b448b46f392b61bca458c9590de522be4ab86f28c3f249c30f4569921615a2279c8f309e5128647084a0915b237c25048ab91c6128243ec8dd09410e66458839890f722bc1cc4853915a0e62428c8ab0731088643e8220909b21ec11040bf909a02fa427c851017d209e42980be9043213c05f405b9042016a412c82500b52056413805a80232054008481b9036004240bc8170021204e4098010a1e3133c04590f0a3671d2c8d951538e92454a8d0c7f523410ae63a582b88f831d243e047c98e921f223e1c7490f8513ee23484fa8f8f1d243e3438386d20e0a32dc74b0cb5197e3a5865e8caf1d2c32b465d8e961972315c46b0c5514a63a68528a59b136c966515185d24542607c73f181d4c9e18781c3016e12bc42c532589fa169a15ec021057a05e2991c2e110b14c861da815106f203ea98fc8cb10554c761708264a57f098439b91828adf15bc95f531b855a0a940e2931983820ed298bc4a3095a169a98ac7810b514c4e0e187a5042e006c063844f08aa02c4988c3130769253e48c894ea61f1eb435e51f189b215ac30191f0846308c4070521f89b6487a986c15d04354c0625d9300a5f7053c97d530b88aa4bfa984c04904c9029e02c808b1056210c46b807100e602940538483021a107413890f4a60f00dc16e863722454c160d48212a5ff017c97f4319889e0c641ae53038976068c980c2e3013d4bc604492f0a5ff01841da52fba5f603f287ad21d00e20f1487a52fd89ae15ac30185d8a5f7006c03e5157a2ae0a6a97cd13d0d114bde25d81a325eb00fc04d52f389fa146c093860d0aa54bae246803725d61392978c02b25e120ce4618832a5e34bac04352ef8a36049c2a952ed832e1e92975c8e9106e023a043c49109c902160428013010d4ba633c831105854b7e3c78590a1ef014c90e426b87321bcc87b88aa84c709ac00b8262a59b019419380b4a5930f3407d52c383a60ed295fc56d0e1d4ac695884cb099a42ba459c399118e22ca43bc20300ea4ba443b52b985ce4952953c67b254d4ade1da8065063a02e28bec203121f45f448752658aee0764932526f905620de4b78836a4db11a425b5269946a29043e98a3c922324444a688cea4cb05d4931c01b0165495e0e19258a4a71de43e252458f1e1a2a920c5071f81486e893833aa4130c841da50bd80ba010403e4945884e25140f05083864a437a64cc499092e1e3c64c46778e0a19dc32d86da9b4317d42c84d838cf20b0a4a2c3a108b9226e221833a86f719f438740db81b60dec44d494382ba086249fc19f02a6084a44dc4c3099e3d2a42bc2e7107f089416346cda4ba498a1bdc6cd03861304366837b0166004c00d928886f71b340e1837a893719e4162437b81b61b341bd84cb0986126c41f88572142064476c485782fa215c76b818f24923a3242bc17d03160644934483f907e05f442b8ed9031649647d34857927e13042b5925d1136215a49fc17d1dba062c92c8faa9137251426084990f121a2c4a3889b113b230c44e48bd842e084c1ea845e913705f44a2833b05ee02e400d817490af05f4770818b248120fe260924f088a20fc6f08e4f1cae064492e8e4c907f0ff422289450982215c41f889b24ae0644852489b9dc215dc96448579db2495c856483f8982497477092572175126e26086cd249e036c261837b128a132c24d8499107e37847278e5310ae482c72648578982493c24d849924ba395c3c49208907f036c3668857107e130c1bd89450982126c45e8edd012620f448c889b117e0cec17b80b9003a368492948bd81b61b3442b883f09860dec4a284c10932368445e483f8986132c85584c306f62514260849b0c0615ac92e893f1dba00ac049883d107e) (q (ReplayFast.packedGroup 6 0x86aa80c45b06bd53fe9b088e6a9fb212c47854fb90fa239aa7cc8e721da495aa7bc5f309c5221e4438946a9eb20cc47848218022208442854f380a64eae01593aaa9e31e6c2d248d991b223aaa77d1d5011d53b626c85d8a9d71a24a74d0e90121539e8ea8090a9cb073c8e254e380660242a70d0ed1129537e26981b10151537687694c2a9b7006c04154d98aee0782a5bc737296d4f6633c93d882b3056407e54d7801a01caa65c48f0062532aa6ac62d0f021ab29cdc4bd2735442e885824281df009c0778268a9a70a2c1ac54cd85c65332a68d311299f077405954cd861e027405a84a9003a0b0aa65d1010c6e4d32310c6210e1d52362ba948c9157177c45554c9807a18dc23c54c78d0222b2a62c22527d1530e02c84cf014953060188473298201c2a5ec5630ac200c4247848300e20434a5e54c189fa4aaaa5fc48b010952f6239847509061214282861721f152ee8ba85549fcb15ac0d28fe4a9730ec40f054b784ba0e02a5ad24f086249f2a59c4d903be493aa58c301015152be094826aa94f529c23954ad807e5222883c4d5220d52ae25d819d013552a62839393294f24449b954a58f0e17d42ca54a3877a1d4aa50c2e70561527e46788d30f5220cc071d49f01c5525e01d8053091e525aa4fc00b00e1527627e8472885f1dec21787c2a93724844585499809a00eca4bd41b263e4e4aa4ac42d02f14e4e01d9392a9270bc404e5491836217a4a1f44a1a2361282a47d3732866212c48a548d8cfa12daa45c2e30141035606a8246a9130b8c04e54878c6e5092a42c5ff0b49520e25c86a8a903077c05b50fb80ba43eaa3fc161029a0ed294fc79527da4a7aa3ec56b222951ee268887ca62302cc98880b4a8f3446c2c75477879e0e0aa3ad121012951ce42d8914a8e3059c164546f8352482405c53c3844a4f0aa36c15728d701749525209863a4822a34c1dd03be0ed2988c4312621519e021805d21e5519627e93738bd24dcaa31c19b28c3030c0bc545f905620dc92e52b385ee4acc0fc528d824e4a32a2ec253004d22e645c86f2a8b7182c2d242318462204a9d5c17f2756506aa2cc1592519515e242848709961482a2ac329016d514e031806507694b0e0eb92c2a8a3142ca27c8fb1161513627586170a1618eca25c90b11f15126139915704ad240627585210a164664480544791662424290892b0ac2163a14fc889053d51169659104a88705640a383b4a88306a4052543fa86650f60fd943ba4f2211aa1cc15721c54576020915ca86f066c8715435808601faa19c4d303620292a18c0c3285f0104a16c51502ae03f2a15c52509f550a605290ef011d509e17a8acca84b198c344531d844a4c72a11d19704c150863369104a83f0134038541da242023aa0dc12f00e1506633c9104a82f0b0c163941584f210ac1955411897a5042a09c4bd05e6011c050541185d60282a07c4bd05e2027aa06d1c10a01502e3d4883aa8130b3c0485407845618aaa02d3ef21e1500e18582c2a80300749f053ff818603ec1268026a7fb03ec39c80fca7f745a442e813ea7f3073c26c924ea7ef136c96691e7249d4fd602e91f589b647d29f9c51501fd4fc63068212a7df210c41b8090a7db19c49f5c66f0e1d4f5e25c93d6a7d303ec07e873907014f9e39b8386a7cb0b9497453e3a5d208ac32353e184c2099431f8382a7bf121417b864d0da94f7600e807c820b041411f53db8ade1c3c33884b6a7b30c9416453d78d521ab49eac79b0dd54f4e8b686d4a7a315ec1f38178a79f0a2c03953cd85ca1aa29e5c84100dd4f2606284faa78f008413253a7859e0a549d390f6a6134c241c153c5a1da4db487851bf890a46fc878410586e203fe082801501fd4f0e1748264a78319cc17282c2a77f003487353bd82be086a9d6c4b90c7e18f49d653bb8f2a1c3a9dcc5790e1d4ede1929150a76b185c13986530e424ece49988f30c754ec625c86a524db1e743ca856f24da1c3a9d7c1c3266d4eb62b785ab0b4e1e548d353aba4de023a9bdc66d05de4dea9d4c2cf22024e9e9379236a74b0634283895aa747232c8ca936fa6de48da9d0c867125d4e7e17486a8a73b12f401f939b85d602729ccc4db249d4e5e4b8807ca72b1e6c35253938a0e11ca18cc2ef06314e461e6873907054e3e3c086a4a71b43bc04a538b9022203c3b787c8a71310bc3bd87c8a70f215442f53858c76242c4575383894612bc3545381926e21ea9bfc0b300c60ed29bec66d26f71b7c354533d89aa4cf29bcd31f08e54dde021805d05524dd60ae807ca4270c3c8a8431980861b7c154835906320d7c18a90eb24254dce2af858ea1d7056c8755371919a023a9b7c037091e43dc11c8474a6db0bdc8a8536b8e621e8a9b4c04705da02629a1c03b26854d9e3dc85d6a6cb0ed49b1c11b023e009a9b0d0ed01494d7e30685aaa6bb1cd428c535b85c64d5400b8098930b18bc4c253598d02164a9abc01b00fd4d5617192e8a6a70dc4925510589ae44129a8c2f721f94d3e3c3868aa69b4c7c23a46cd89ae1b329a5c4a301354d262478472a68f05740425341808e4d029a2d2ff00f94d0e344913d0a014d061738098a67f0b8c04c533d809a441a99dc45b04314ce642a8932a66f064c8a353358db6176c999c64d2663146c244532f8a7a086a996c18d00660252995c68b2653) (ReplayFast.packedGroup 6 0x2cae1ba8b2a91530a44454561980a641f2b0bc3d508c155de2679576ac2b08e411d840cac27124c271561186ea2a82b07c4c709c946c61ea91b108c122864508376ac1b15c43069566ac170124080802104cd5826267959eac0f132427156058316023ab01c0472c030b9c04e55ff85b20252afec4bb0346027aafdc7170ea557e679386371ec557de11184b10086018401355df85de554a75bd5df1d6d57d62db8900abe7365c2468d78912714a4449534d80624d34af64893892a154208bc8931275044e08b8113004d57c697f8026abdf476427155ed892600c403855eb806e0242af4c4c921f9477e02691df21f9579e2498c3eabcb323c0268c28abc70c7c19183b4abc319041748646abbf0b5cae855dd906e23a427255db8dba554aaecc2951c11575e2468f3eabab0dd412355d38e9a1d1c2aa541d806e507208ec11d004d574616982d9203d3ade16a82cd1d6d573e08d8026ab9b3ad431b8ef4ab9710c42169250ab9316d449555c78ebe246aae2c4c9015102ae02c84cf0155570e26484e4ab83476427255bf807611caadec4e5007655caaddce0909263ea2a51c719294556e601b91c708e556de26184e4ab6b1d2c3a486d0ab5700bcac5c04d00e5560e02480faaaff3b3c8788e7e982f0ceca7090f097cb43b48784bdb982e2f941f78bdaaaf300540098124aaef132c7ae53618cc6131c43e5315a6c220d290cc7b92431275e4eb9032a1c70b5c3454b7f835217624ebd0e31f9e560c98a903d13ae410cad8957893af275c7c39315207a063c4eb8f87262a40f4283855f0bca560c5bf5559831a55eca82d11d0b1d438e87185f3207a4c5625d93151d6a05f4ac1808925d640a2871c9d71f0e560c871903d2052531eac4848d285b23a44659392a1c7560c4eb8f8709763ad4ac791e896ff163c88d88ed09cd275ead8958313ae410cac5817d09ca23a441b957103323ad24ebc9d7207a12e425d931520923ad40d08fcf2afe17b4a8249d7894e34b469495ab2aee157c47488e711d620dc93990ed232a56d47e795b713ae2dfc75a80370122451ca1681c31c5256347934b7f906e56dc4eb88cb24e612f4022904916fe163427e815321c52dfe2c58473000655624ebd273106e55c42c88eb5097a41242338787209a18445bf89d7298d56de0be819f2ae23ad2adac1892b4e164475a84bd0f1e4122ac5d5b12b1556ce2af84c51159562e98a903d2af23f3cad588e911964e4c7c388e721da4b9479395b32b1555e6ad588e721da55dcabc81a9039e3c9c05295b380b240a2ad8c48d205156be8199583898640a298ad033262a124cac18e28a61b116c986531589763ad425c904920660b7c98a558389763ad404490332b0640a4ad6c4c325d516be02c84848b5316a425385aeaaff00dcabf55abaaee138aac2c83721da561404755a9823e045403f55a7806e5462ad2c07f010209e4a3f55a3807e1b12ad0c015013547fe8ff8094ab3f0164241559d85d6566e33982c6ab3324442c9559791822452acac4732b2724442c75397829e0104227845527d24bfc0609396ab2312f48a1558fa3aa139aac6c02b009a45cc052921d00e21074085832f04e22572ac5c0a5286606a49249042ab131234a7b542d82fa030c0208191285a40f2ac3c83d10920244ac2c0010149560e0be818b28623e1a98ac037012220dc47488392276129c23984e909ca13f42f19315245d560601082c6aaf355e481e84bb097240cc75a904909c600dc474957f906e55f616f8090aaf700cc0c6808eaaf3129c99b8f87272644ec47584e3206555de25385e50be6410c7e784e511d2232c9c991491f0d55d60298482aae747642395571806e023aa49c07f010204544b8534b807e4d2c93e46c5897a524a357d17504c11a9e35384a90d5d197e362865eaadf01b48c3492584f20ac23b9c867124909fe013920104fe0ed23b8c7710ee612daab6c41f0f6155ae19481cd016d04a60d6812903f555a624684e2aacf12ec0d185a6aacb124c4ac55638cf24c8aab0c7190ea9557e1068460aabb1d8c3d8555b8fd210cc3649152a37b037409d45c3898a13848de85c2aab311c4340887caaaf126447584e4aaab132427294fd21f9554e33686aaa8931dbc3e2528f8abe4a3a88cc839106e44ec88c944908e955462b584d7096d553e01a954d85ba0242aa5c6df09b61b52aa4c5e509c1551e4748086aa8b2364043554385da0282aa0c18729de53da3e4c4350f9154fe2f884e0a7d713ec9f5553d8c1653c2a9dd3390ca5543e0ca950ea25f011c89755398d8e175c21a87c2a893014c41588d700e201cc24283c5289154de8ca94c0a97b014c2af94bc914b22344525495a92a451a479c29b11e618eaa9ac053275600c441588d711d201c424184e3025a17b40f9808f12b620e4480913b0e4211d2a99c1cf04314e869d0863aa627065c9895531896a1aa2a97c1972a5b15c42d348f391e6222aa95c4b50b4d54a60319140aa4f01140d280a0aa4b05f42c8541b805a506aa91c50d0a264fb2a90c5772a3f06648a3551daa364754a7b551b805654660c3808eaa2f53d427155158346503aa89c57102f154460af814b0769543e0e38212a6cf135c9b3550da6c220a28a4c19322914fae35786a90ee24faaa85c8171071542626c81cf0165541e0e38216aa0b23a4271550388b6)))) (q (q (ReplayFast.packedGroup 6 0xdc045836706ca016426788172a1621140be818b014a33040d49258aeff066ca18522b8ae248aabbec7810b595dee27e97798c1a169a96cc03706ce0d8496c9570aedf5dbc6d65765884a0caaa04d409059e20f44429764aeef19cc35546b58d6a171abbac4fd2ed95d661699758aee7064c0e2971508460852bb8c7370c815dbe6c88d73099200dc045836706ca016424688132a16232447384730b0e138ab47c041250e053c0c9814924ca5a3aa1cc04128715db6020814f264d542e1b38365006e542cab851a3a3461b42b81c0432e055dae0e2844f042d5da630185a6aec700dc1b383612af6141cbb1540d806e5034abd57678be2139abb2c36506c200d41235763831a4b6696c8838a64b59549929570aec31324045836706ca0134249803109ca206c478575f825e0382baec19b24b147f61b2836123f95d6e1b1836103221e3c205575986c60d840c2844308095d5e02995eca85b50b4a7b575589861244b26548785a2521aba9c56b290952a60c194a882935d4c03f814901015d4e030805f21d65d464b88084ae9f17a4ba6c55f2ab14a1e0209286ae97053c95250f3808643ca998c64d26621762895c30122554cb617a82c2a38347049965749ad724754b6b574780ba46aa9a5c05d007e026c9a584a32b495d162469116ae8700fc99f574182ea5cfe25680b2ae7b01c420e827102162572b9dc0ed004d165e2cb84b6ae731314aa454838ce6520ab8fc4c52e3d5cde0269432ae6b157c2c857338336530294ec46925395cc625d9527034a01140618571249603f42d68733079e0b9c1c051ef8332216e06194c081c717cc24980310a0e04bc0c191ef1066216c071572f83324b92b96c02f2e570a54b4d5729ad8243c2a69c2f729a54d462649350ae4f157c265887cae4b17443e251498aee4522b0dc58f098a446cb0d57238ce60b0aa7cc4c929f253daa96c4bb2a59442e8858474ae434e4c09d571f8bda138aacfc48f2b3d5c7626494f6ae37134c0525351a6a20b0aa3dc55f28f55c6602e921eae2f1574935543f836250fa36cc2072c2d1b4e36c84af0da55c560618172ae27149c2ec55638622558ab88c5b7028103de39c80f728ed5c3e38a970d878e1d4ab85c3c92bf55c263898752ae0f0f2cb82c73307015c0e1548264ae0310cc3e356ff8fa25bf63b187b2ad471354b51554d806e55348e094c8a1cb439412356fb8f2a59eab7cc60304291db63b687b2a8bf00ac026945f00e5577e36f95deadef0f3439b825907095bd6316941cade7015402b8852ade3109c23056ef87a20e0ab76c3d10e5a0e029efc4cf27bd5bae04a840b186330c441d56e98e7203e48c156e78ebe2222b72c9a3004d474e1eb87f123a55b8e0e181952512026c00d84a3016546e602091b8a24f0cfc8938092adc31ca41ed56dfacc6239ab6ec0a929c20ceab6dd23306755b66222878b0fc15b5e0c38092adab178c2ee43bf86720efc19d56d3859a226ab68c19d01415b3e169819101255b3601a9408ad970b2c92a56c98be259e2b13c04f2c4d5b1e2f19504ad8b06648a156c3859a597ab60c2f725355afe99e83012d7b538419c56bb8e1e4b2c2359550ad7317cc27356b789661b6ab5ac5f716d55a462229690ad37014c248969b010d5ace1e7837ead6319e436d56a3ad4643f2b57c3e105815ab625482c6a5cf4b9c2c8562da2e609c402680a5005601c4085841d2c595aae2598026a17b055c85e56a9861e02c2a7dd4fb09c14c861719320ad4f01540d580a4ad4b54340385277802649dab51c849129e1af2b50c4cd2c995a7e021931cad3b132402684e52d3753d403956998922021ca7a90f6ad2f017415682a52d2b479c0585693860244a404956918f161022b47c1c504215a3625d819d25e95a2e06381c102e95a261e6837ead0f062490656858aee5a0e26b9242ad030a8c1118260acff4474049567d85520d7ab3dc63f0c7a1c3ab3cd58f2af559de2f29675898a139aa9ac4c32a6954c62539530ace70ef41bb56718f1e198c8ff566f898e4e4c8ec953eacdb0d8c20c88b2acd709ccb34c6170ca9599e0d79256accb131c2735663899e2dfab30c839232a20d446a8053099a01c49778482907f0ba441f54cd8cc619ac9c2497992f21eca9efc05921da23549ef90fca6430c3c990809d0026005c87a80b4a6430c3c25184a926425332b2fc443067d59760c485e90abe4b7ab2dc18501295966018849308e5595e93e95a5a96a5692b2ac03708e5594e30b8667267246ea5bfc8d521da0164acf80a50a362dfab28c04d2b1a08e490e564f862e0c4ca8891e704311a4625c84b50d2216b2b26c0530909592e16b8090a64b05f4992522f85ae48bab24c47312221632b23c0b30432018c0329204ac8b544410c53718b224dc448a54f18ad61804a785505aa0a024ab21c56b2a7b12e4a9e51bd877646f20a0c111125504e60a0838d02715906ae581e0ac7f00acb155639806658e2a96c19d2a5958f61d882b6ac7707640bd5639811e58de26195dcac6b42ccb19c48d212958c61ba82cd16ad58be249804d099220d441c90ed232a43f405280732bda042c20e82712c5b0f148b2562b809a1324a8bd51700e158a6029848f00e1589e0289168ac4b133424156238042005c08056218536587e8c28754ac3b13ac28548a5914a0ddab0dc8ed09c5) (q (ReplayFast.packedGroup 6 0x3b3c84a908d212e017401f934b0bda599403f8b13135205f447388f1024e14d49b0887903f616f458755938c821cdc130556b884e1172a73c05d007e595a487c1890bd25974487920ca9a306140ff54638ae2518aa67c5f528d7111c0ff545d895a128c2d6853d0b55097e12f945ca78f00549e3540986d20db413453cf80964f3c93b53dbaf3a069a9ead11d01294f3603194cea77312544cd535f894e12d4355531180ca4c4296cc317016d1a4625c86a70d221ab28fec1912001470e2839593272547068e18094a0170c5c0e680b09b4b12348424d87a07a141c7c3411f86365e8cab5866d09b61b7c36b811f06b61c2422d87c49ac747049c94d5f806e353ea7384e49a7b19cc9e64d25898e130c7f541dd80c6077429380c1028e0492688c5e50be2402a67acffd031a3dd2678c48d1fcd337625c93da99a7061c9b94cbd89721a9425a85a49973128ca044caf899a55d2654d2592e3d329e1458074993b3944618c48f20f52e66097941b0016038259ad46b02c2136402e94d0912319cc18782c4904b16442ca849708da138a40bc36f06d605e223dc5ed0bee430a1c7c817071e32721c9c48d09c90e3e23d805b059600dc048883d117e0e4c1c7879b0f020d8c1b097590816101c0c584451a22249c669438f872612e41c78824911f1234adb438f832e0e3a23dc05b072611ec172889088f7016c447839300b60b9423d488f85ca350a1c9c39300b60b2c1b18361006e024441e88bf111e2cd46c397632dd6064465a878b080a054c0e181931b4a10dc3088214966b016c1748dad2ec60b2c01b8091106e23a441e8885166a30f424991fd2e7232a48a48d24966b070cbb193f9249e12b49d796771979223e412839287130e24674482580b60b2c01b888e8727354c172805a872306a43d585c680b7016cbc1438f8ae24d7a1c4c0372f4d06fe155807c80b7364465381e3037e18b4bc9881707260e241b38391071e0d941b080370112354c6188493091a0b4c04888351026209402d886b10ba04fc0f181c303722e6459a873702a651da656c57b2771329ebc980371aa60b4c447c091107a22fc4474c31806e11d446988cd164f0b4c048488faeb233e20dfd793037e223c65c81970ae2070c0ba8023097219cc88a86ad09b64f52448c4b9032e15c4bd4818b2ef64b62447c1bf2f2600dc4478d432f4e33a2447d79308f60d8c1b080370ae2223c1698091107a22fcbac8ca703164b6420284fd088a54f4688488faf2611ec01b819b25ca0b4c048883d106e22fc474975919ea1314272848d19c111ee66e818519ba00dc047883711d220546a780892a1615c40ec975d195a5ec427e953d1ac634f42fb963908f655a240ac5ed2ce906febc981bf102a350c6c396eb2ec61e0465a97af275d20560df9793102a36b4bb18cc1275e129c25a86ad0f025baa40ac0371a965ecc0c891492f5a023a26fc8372f5506febc98cf1037e350c67495a718625d620dfd79319e2205c0df8cb92f6e20dc4749677006e02241b28367106a204c41d911b24f220f48f997931abe1e0465788170ce61ab425397b902fa20542c2895b09be5e4240ac39307120e441c784e709d2125c26384c30926163c412881508da22444478b2706120a741698338af73030c972817519ea06a42f99686af6f00dc0488403011d357e66e878b2b4e358c41b86dd11d2357c26396b8af6b11cc8ecd1d909d15ece65697631a955ec66568cdd02fe4b62bd7c4a7096a1ab2657d763194e569c41b88e92b1232babd6c8371a9e5eae474967699735e4c40b95310d4e1e04a418cb919e206fcb758d42997332e4bb197a92dd70d8c1b080372dd55ea69d78cac837f0d8c1b0803719e206fc66e96eb85a60644b754cb986c60d8401b8d4b05a6024441e88bf0816062c9d78cb899e300dc6a58cf12f4f0b4cbac8c31012106fead381870be606fc41d84932a3a446c24b8590837f5d8c1c9838907220e3c04495a7030e17cc41d88372a1649e488d88e90b2256242af882500b621ac42e81bf027a07eabc9d7932f055e96ac7808eaf4713640e780b6af43019405a579f89b202e2bcec0c302f55e6e25184af0d595e661da937f00c603042558026af2f1cdc1c0554b8dee1c14323537fa3ce4dfa08fc31b09b619b4aa5921f0dae0d641ad80b7023e10d41e990e0af2b1d3409083b4af2719cc18782c3003a02d426097931b210ad61ac835b07a60ad29f1d56327c54c3e268930eaf270c3c05881c32f2302246b98cf92f1f0614975578d8f5a2c82bc5c037091a5e2692c95b6af0f11d4bc2d1d92e715e0e40b8c9caeb7569c8ea96b8a21700f4885567185be59c29ffc04927fd437626490dcab13130cac4534d89264d32a9fc4c72a7d482e044920aa3fb00bc8fe56ff85be5d6aacfc4cf2b3d581601d9604acb700acb2d555f8796557aaa5c31b2a9502fe1b380be909f0d9c427482786ce209a110c365044121361b2884c8a0300ec28046d9884e1b62b40c0432d0159ce20a96fe8b5f133c2d7476d88361db238cc7192ce555861de9560aad7136cab5542b8ae650aa7f2c4bb1fc94c2e0e3930aa5f34be423a522389b2488aa93c4bb2a4d20fe339883ea80f19eca0357818e664782a04c4af0d552c9e01b9408964b2c9457c87db164d5dbe92c84e4a6134c241315259a3b211d240bd76f1ae6) (ReplayFast.packedGroup 6 0x21e488b97d100ba49f405884d90352349cb4685ed2d0e348aae7c03f296b0b9c9a0809d094612a4927816710ad50be2378d07075e0e8c22e84430dce2bca560c82312bd1d2e640843a88df136c3a4874b064a5ac221dc43b20be10ec9a5846f158250ba912cff72b9e3f22560d3f524f600fc02e82e7044a027491284a3094a52d4927927d004e046c56052d58446595a93dd0b52b9e40ca560c03f15824b5493d807cafbb5f64bee57d185ee226a0aac1552fa158061118266a85f10ec76d446fa16610ee9a5942f087611baae7c663118d539e46891858bbe1a3a21dc43b230a573a93ad3931ed54616a73927500ba00fc0b0814d06424612a73c43b29ce573e23393f50dce2c5caadc6371f9d539e02e803f00fa0aac151927506422b041738225013a128c25295cf249d4b5613c803f05562b0293dc3cf24f549d693e84af252d480e31b97c6a30b0c74560c3b505ce2b02585c0c7004d231e01e863705a24be221dc43b118e2c2c26184c520a92c2e21d88c7161641962338b0f16232c5c9fa86e6961f18dc80e4b0b95b62c2c474927320d659748334b0b89c25c7c2f9906495b700fcb0048c7918e058426c927d279a355490448c789b249f446384c709860c9482c48c780ba00fc03e84e511d2232c88b88c69583480c04e48c7a03a3554560443b96224614463843b00f6539c58084db0dcd231e2609275118d10ee8c2828b00ba00fc03f806909ca23bc8f992d50946136c04e86e705720b2c54a8b1b06720cfc0fb874304ea112421d844b162614f42a4853116162c74587970b021a257c4b49169103a0d8409e8adb019a52ce12a9688a5ab139447488cb222e23bc8f9828b007e0174a5a924f24fa0bdc19c82cb013a275c01f82cb013a480c25297d9023648828c2cb11007e017403e91850982130c26288c7296a35bc966947ea30b4b5402e803f00fa15142a58b112a5a461426d86e7162617b42f990bea30b4b5402e803f00fa05340b090bd296a49f48c297e096231364a738b1101b6136493e828b05ee00fc02e84e511d223bc46591f3222e0ce4165809d24062b044eb4b1189b249f49e694b3007e017403e90bd02c2152c29c85452ab6461423397e1098642142f997e3162218dc7bf57e38076141cbda57e189ca23a446591172fc23e1a8c2c05d2fba0e9c19386e723095f86a168daf2411556e26c84bb0ad602742d285d701b60b2c3c0955b09ca26ac47484b7239a1984345446fa85e4d2c23757df898e130c84d5399ae3e4332237c46f20e244ec47589a981b61392237c46f201a00fc92784a3013a0b2c02e80b105ee4e6426c84c113520a2c83884e524660ce24d4c6e7007e26a2237c46f2019580625d960088df11bc84a4ac189b252cc9e697d888df4fd483886e7098600fc0348393160223c443c846f13520ae403d8b1b152a1d0c5608467162e36fc82490cd21ae00f431c85ed0ca211cc58985490a622c7458783c90eaa147c4af896922d22074bed813c9583017401f89ab24025dc24d4cb0100ba01f42a58b1308ff17b4866446f89860e4c47791f300ba00fc4d5920111d21364a5993cd24fa0bdc8c2846f0516110c19e446f88ce2c5c4d589a900fa5f7c56081610a721514142827f161e2c2c58d80bb08de11fc824823300214616034822d2fb201f4bee8ac10a96153c1368b13163a17dc1e3829d230a1d5aa73c03f00ba539c4cd9200afbf01f46e0947eafbb01f4a3f836906da1bf4385864104cd05160208145018203f2bedc43b036607fc06c8200a85f50bc77a57d985560a8c1da57d788864ad2203c4450f12101a1f1c3b507c61c3abead16911120a72be9c11507695f461bc9582a56b56fc0c092b50809226e16a889aa85f3b149a5942f1d6a3b3cbe7d117098644ecbe6c8eb07255f2e01380c1241104960a280c1024950bea178ea4af9302d425584af004e0b240b680b0a85f3b3c261839311de50bc16a82f723e6226aa17c05d016231f4a17977185560a8c961542f9d9e130c1c988f110f223a40219771285e17b40ec8eecaee30b2c112885904c2099433d9770a85f06a48e682252f9219841649687241a3b940be818102da50bc74957c98d161e3c9068ee502fa0604a188e92aaaf445c01e863705a244ecaab92f8af8f198c97c57c589fa11c2be1c5d510155e4602182ab2f215f060108260a69757cc9a556398bbe521c9fa8da2a6974d2cb1c8c9caf7f5284247907f290e408a922c2d52489498e26c81d924c605eaa50ce23290e3952a38d033290e42d29a5d6392f7e0174245803f00fe4b541ec8d9329ce4d2c25183b1294202729a5c05d091600fc03f92d507b2539c9a584a3095e027490482e701620ac41149470af7f3b6cb1cc493091a3914bdd848b2f7a539c26c84db2c715ef62468eceaf7712346ba57b98c6e269229ac5e10a6a1772460c8c1128d5ede25d81a524fd5b4625d96d086530ca4193947eaf67112c2f781feaf630dd420657ad8976580abd4d36111cd5b5633188e91296599435e87ab2da95e9e0ce979d8ae216b2bc9c181040551560b0947f25865152bc8c37904c15e0e2ef868ca40f59743c79206acdb59b4379576383065d8abbdc0c3033203f2bb1c50726e55d662b88176a9030ed49049480add715dcbce56758c6e0b44344565782ca009ab1cc6e70916124c2468cf11c8a))) (q (ReplayFast.packedGroup 6 0x3714aab8d2f0252013c6e2803101b6343c272404f825207740278cc92aae34648f2903c9a3323a468c85f3188f49cc8e68c469a33555c81e47e588961e1c3f24a4b892a1b9c5254ccd925645e412b4cc9999247948624cc991de47cc48c90488b931d142e44919852a5b0a1c8c4db064a24641c880b8809f013c4d44c21aa4e3084082c2cb23ed013e094810503ba013c47488cb2cb213f4aab97311f0d013e01888e9119611d431796590e4223c443c88eb232a23bc8f991cd2aae04bca0d85032eae01d4025804f00a2345468c82991992409c2f697db10a2215433387832475332626c844303024acc44d410583ba04a44d4803111d223ac43f88cb232a596427e8cc9199a0a5403a8073024e00347e09527034a0b2c0824ccdae623e22664c8eb232a04bc03a8295209118ae254929683bb07744d44227844e18aa0eec1dd025200c468747af99125a6a1f1c05307c5077609492b92f5a0774b0791e521950776903803111d2232c23a862d2cb213f4478887911d6465447791f3008e07746b087af08860b9c1128c85279e0a2c19e82f7252e12cc25480ef01411ebe1168cc9199a1ebc7d04d61a1a63f1486584430bda06246b041dda40e00c447488cb08ea18b4478887911d6465402384d905ce089464293cf281209a414583cd2d36421c7d085f32d0e0774a37520791d2232c4759195006211d43169133825e392664480749c5f14949b34d618332030c955820298af1e642d24c2b8986014cb26807311f70a4439e41299c3223ec7339557185623a40949273239a37fc89a8e250be6311a615c4e509863882094c03b2aae23a447788f1239a22ec46591f310f211cc9c984fd1c4a04a4716866305aa1a2c3c48e2f0c1654b2184c44b0f5a1f82094c4bb09fa309c61580a30d62136c19282d508860604b2f889b04e2315c71385ed2fb604a41018309026244ca62bc56b18ae39226aec3dd081135462758d23a89e587247dc8fb2572348cb078e689a830b5469dc78f1a4f198c3454d2391de47cc47491cd05aa597c44d828b05ee31943448d138c5a3212687c8e9119611d431688ef23e60b54b2f8c898516321602382e724213196330929698af15ac3c09484988f0b543c78c4383124caa610c4bb034a16b247dd2b91cda131cb0788e918420004001803b1c160b9ca938e5d11f6391c335849d1c160b9ca938e5d0be6583c478887911ce235447791f311d249cc2638c471886120c242864f0d66110cb438189067a04442c782030a0a13ac1e2938702793086b0788ef23e623a4465804708ea18b422182e7044a0994145833d18420bdc70592970952066493f4c21a7265eb472e4c1d81a2204a47dc8ad2b66157473181d92a3d1d2e0cc94608e7b185c9d98652815b10ec9a580ad07460ebc39e87470e92308462e8c8318ca30746368031010e130cb4d88e911de239c4758299119647cc46a91952cb211d4aba97570e42043422e844311362be457a841f115102b60568ec487c7130c01888e911ce23ac46588d5232a596423a964d2aea01cc390827309d6594a056c0ad26963bd4aab8eb485ff24dc4b340ad9d4a4d2c0568ef511f60bdc77b960f11de47cc44d40ad9a1e00c447d8ef52696344c47488ef11ce23ac47891cd1176232c8f988d5232a21e4b2c84750e4218b431782250e96198c05680b7016212b4257801b0026012c0318065279e0b24a0d807305960f74145868b04ce0dc417f8e8b2982110c0be840485ff0dac26384fd2c9a55d417f864d0a360de41be940709f60f8a056c663044a00c423a862d11aa06a462b801b0026012c0318065015a4f3ca0d807305960a2c345826706d2321474594c106f2110c0be948103fe17b47664c85844a00c423a862d00e60a2c1338369098e18bcb2c872111aa593417f8379076a55ac21a844311361adc57c4c578352198c112803108ea18bcb2c8721016a12ac257885905920b2c1ee816d0d16009c02482ff2fae3a2a17fc4c70062014cb4d964d2aea5d5ca0d829905221d0c275812d18ae226c3c182ff04d51d2e11280311a2623a446584750c5a596439088eb232a239c46a8c89190a3b4c26180532d365934aba975728361d2c145829104ae13ac0968e971272594c024890704ca148416592069a27021cb078ed29a1f10ec6f248fb91f63a9266dc8551266095a47dc32508764b3426d86b1269602d405b801b0026007400f804b00c64954ae5925105960dac0b780db076a49ac27284bf11d223ac2be88cb232a23ec3a59659283657b427e928d1d1523ee478887911de47cc47488cb11760f740d48443256a597c6ec828b06f24b140b3862d2f8a040a463c8e91196573423a47af8062583c47488cb08ea11cc39088eb232a239c46a88ef129e131cbab964d2aea193c328863b026a04b42758929125e22cca66915510460bfc35e87af0a411d2e01880872d3623a447388eb0522232c46a919508e611d4b26957528361c848dd961d08df23ec49c443ba69610ec2378c711b3e3524ae78d1f222e58e4468446f88761d243a6934b0e9600fc4638d5d19be3504261846f1ac2198cae78d13222e00f431b913b25f223ac165971f09c202746a885e30946129c2eb48c7807e50bc2378d231a1e198c46394b519b5348ea17846f2b9e348c24c84c7118e34ea691c4e511d223bc47888cb23e6) (q (ReplayFast.packedGroup 6 0x409c8698a4aa04f3b3c27288e911965964475919511ce23540f1957521f2409a8abd15722b7130c7675157815a013c1908ef52aae139447491cd1196596427e91f522ae198c9228ee4a2af232c7748eb927263a5c886c15300924c9a525c03109ca23a446588eb232a239c46a806903c6014cb4d9575090a5d5c14c851f221a198c7728a4b2e4d443601884751dd2442e12b915b2e41434e358803109ca23a4465847511d6465447388d503c6014cb4d9575090a5d5c14c851f04ae24e440e90d2a1f30434484886721a75c847724ccd80a633327efd19522010c86056804f1dea0c8400d8e48999b00c466680728643036c27288ef129e3f7c8fa90d305ee18346408c7d1dee198c9878321063a070c0cb85712d163be4a8892050429434e27288e91196596427e860d0386065c98b80b888df58742378256a06b146c24a8552a04f55d4bab810d12553f7e27288e711aa3f7c7764ccdaaea1214bab810d19993f7e8f8851b2aea3b3a7ecc66929993e863f691529c93070c97640ad815a3792684d5ef27252c4625684a301ee5e042d241bf81ee0e0c39985a8818f010c0ad81be815b02b406395cd08ce2c42063c04f02ba036c63e80c719020174021807d05560a8c8f380b106420894bcc40c7809e057463e8c8100ba010c03e82ab0546479c92780b10956031c2f184e111d2232c77293931d2533b6212845e818f086421283b5018e4882056cef5015a0bd416a84672b9a2b325a1d795166f1d1c2ac40ad815a013a21dc03b1d2502b66408c7d032e02b2204d3f91dd902b6021805d0c1a0574109807d039a0724bec404fa69610ec0278409015921d6018812f06ea060443a910c8813102482f4b2f88ea244e89e868c881310247f940c18182009a439c66328f514ae2228ff888133944295803110e634242048b2f20620b542219135205e59740c4878f1226529c45f84fd26a61032597c409113f06649a048778bd259740c4917c8813394429588731a1240cc43997ad10ee102441592732cba428a204c877088621cc16a8d0900622cbc65a8cb71f4a17a4b2e81890f1e244c48a94a7117e21e4282840d08125a1c1018419035a04d41bb889f2c4e4b048b44b2f90ee52a48514877a14232247d34873806242b44399035052a2cbc7d58045166e42942f484430312529c27e80c3033203f40938876966f2cbc89a8faa965f0a54018812f00ea20ac03b887f059a0dd40c0823f10eb003c07048738062011c5978fab2f6e42942f484430312529c27e80c3033203f4093820310e621d446591952c325302597d4a92f5a4292295c52b1ca242cc597972f1ee12cbe6768ce90b622cbc7f793930a0e234446785df22360b543c7818f0b26165424e85630ac24d3c34685fb0c6618bca4d4b2faf5a00c47e491170c6e0b4414a88d1110a0dd4124452b9ca242cc68484d91c9207642bb972f1f0204bc644902f0bfe0674a9685d90a5614bc59b8b4303d22cba724d72f1ca25eb47244f6f91aa52f443e4e49a14632247d44e138cc6133443e4d0f8cc613344564d098062445c31b82d1052a234c885883329ad339648381409993141427f90f8991300c409793930a0e060ca4f4c2188521f1a587c07100e6049c145960a8fcb143c66441058bea1f92056cedb009f10ec9a580ad009e343c08287af898e41ca082c04f1912343c7098031020a1ebc5878fdf1f8e198c7d047af8f5e3f1cae091168f5f384c3d784e511d2232c88b96592032141cb978f7c8f5f13942b58e1311d223ac8e688cb232a445cb2c902109fa198c6108f7d025e5d5c80a4105809e32246878e13008e1ebc6728fd91fbe198c0828fd70bca138447488eb119656cc8ca9393001247bc7b64105808e139447491cd1196596427e810499cb013c6448d0f0f5e011c709803109ca23a44758ce524e6232c8ca965908ea13f43168d091ede030c0cc80fd024e39227b7cf912cba3e4a672cc89009e343c709804711d24734465965909fa41cc3318105897606742b880a1020a16b23d7d7ad0f5e3f5c27288e911964e4c67247af9c26139401888e9119611d43168d092e5e00c43d78f8c9c27384c71e86631ede38dcb8f88e91196473493990272cba38d2813d1171c3e011c25d8571226a067470080a12b7e0b2c27e977d0d153dbe7b78e350cc6409cbd68e1ea04f00f47d0c63705b64be27b7c4c70be6138447488cb27265cbc7004b0f80622c3c654906a9ac323a48f24d1984ae09cc09a91569a1f322402792b91a1e130c82b4d0f89ca23a44659117203934363c987992d753426071906699cb5cbc7b64c89809e41c2208d4f52c250f8e2d2852d100d04a6128802680a3014c261803111d2239c47588cb11aa4654b2c84752c9a4ed4039404f80a23224aab804f1f9d0146094804f19120144043960f25723faa028c8e9239a232c02892b907c6198c20892451fc510460188d0887c734941f14051806223a446584750c5e18cc316965911d6465447791f3239a036c95c83e30cc634346728ce105aa1a2c1738c850f06549c1458f6f00ea01cc19f83390a0604cc0958051082209aa686c03111d2232c684c4750c5a1eba1f1c03111d2232c23a862f0c66596447388d5239a34346848feb07c65a6caba964d05aa1a2c27582570f064ce2664c0c528553226027900c83bb18b4644404f809e) (ReplayFast.packedGroup 6 0x198c70990e30ece22ba2b2c4cd1f8604bc7fb444988923ea20dcc1b9009e4d3c16b81f906522d220dcd34f009e06e4024856502a60b5c0fc8329193a17223d8c1f906523942190c1530a2a0c822e4d5b90ad313f499341b983f20ca45e68e511f520c949a7804f009608b42b281e30d6207e419480a312aa0f7406d8c9d0112062ca8580372c9620e48ca883511ba20f445f82d712b256e490e8d6300e218bc2818b6f05320a4409580dd04421014205897b10da247c22284390d021e0c3d885fd10f621f42b481b90b91307624790f6979b0c942b284db038602e25b7cc1d00e11596027832903f24d3c16b856516933274445d3a112b115969a7832903f215922d9c04928b1159602780372c9620e48ca883d117e023416b8c9d092a2564adc8ac920f63fcc72884490c5a13f40298fa9161e0dc45b7818508864b72224d07b1fe653cc728432785ea2f320fcc1f906520c9c6cb8d93252d0c9e194934f27ea1b9c02782d703f2057402e803708ce4e845a4927b09164a1c85a94251282251c89d88cd08f2025406c8fa883f30ca40fc8ff285f70da408041f9a6a6013c01b934f2c9620ec93c883d129e177c41a82d7065202240fc8157089206a483d8d971b2636546c88fa9099605fc19390b50cc6509470985670c6618bc2b2885505f50c9e02e84db21be0c9ca2a4449a69e4d4c0fc8157024e013c01b964b107649e419493871f5107e62d8804f006e592c41d9279107a253c8f985df106a0b5c02e83290112439c85a9471124641ec6cb8d931b2a364433194251c26159cb9386330c5e1594851885511165d747d4817f05f607e4145965e85f706cc0d685bf0b661af417d8851089204c4101488b80ba06a444550e7809e017419490e72732420a873c04f006e592c41c913b05ae0174194808d274211d42459033064a19e49d1828b21ce087499653a38cf2020c00b932ca74318dc8195399806e592c41c913b00ba010c9cc8475091601fa9ccc1a900ba365c6c9888baee207e63168043045a00dcb25883b223620e489d883d117e0b5c03480830916595427e81f91f52582c1b881850886597420290a307ba518a0fccd911b2a18bc31980372c9620ec93c883d117e47cc16b817f0a06110c19d844303f204c406e840d0f060cfc42a827111160a729a9c04f269e01a4194935320f642ac26c80b705ee4e6419290b4a73300dcb25883d129e47cc2ef82d70cc61334a4386bd21c60efc19d86bb067259cc32896e705394e1e0bf844303f14d4e19481d921554d3e19490b28acf19ac2b3887ca69715c40bd51b58a4e55e23d7c83711d22052194c329236a1eba92ac7b32b8e17e2194c04f0f5e124c245848d06523914056815d24aa0212894d1292c954956145805d006e425416b964b107a177c8f9833905ee02d426d9029290e425a615c4c724210ca619487af135312342498e448653017402780371352592c41b88e9107a177c3d7848d19e2205484683292052521c84b832503b2437a194c48d006e592c41b88e919e2205484684d91af235d402e883d23e60b5c245804303b202dc17b8c2b0672131c14590970652020a615c8e9091a139cb5c85f71b4a42642b588c32daa425a4d4d6330f5f013c4d4907118560b7c3d78d5e98574c1c92a8c2aa657131c6af405191d223ac9d18050a58b0b7c6af502b89864462615c037012220dc47495b720ad2a561f5833a9353013c54a803713512a560278a95185640ac73350658cfa0b0a615c04f18565f7c01b8b27964e1392615c04f152a399cb6586b1045a00dc04895b9106a20e446a9195227611d43908c2b212940ae82493a921292c6e1e583b4952b2c6c54a902b20c94b0637a87030e8e14642ab502b952a40ac6aa8d59252f057402e80c7008601f415191e7249e02c425582251616482258dd071152b40ac0ae805d009e00dc54a82d7260e592c41e883723e623a4adb84e5098202d417b8339051601f40219028952b2a5402793f52fbe139447488372d9a412254ac04f20564fd4bef815d03c601740348037045a010c03e86e705722a542728b1b11d220dc465808f2caa11d406c87210c2e4e8409c502b809e40ac82b84c301123f6c975817d02fe061c7ca943120cd495616592552039426e3168958a057013c01b902b1353592c41b88e9135140ae027803720564a5c84d92b5964e583a94bc04f006e490eadb8b2791d220dc593502b809e00dc94b8fe9248623a441b96cd01225b2c815524389b65c7c84781d90aee490c84e92b38bee13a2955c36b06da494294bc4db009e0c9405b8037252e0764ae88091106e23a49cc900ca52f013c01b925505964a2eb1b8090a2fb17b48eb40ad80865d1a027c04f015a45f4945528d8bbe5092945c04f2dc602b293ec8c9293948ee0cf80faa44313640e780b8815b02b476d52118cc61aea056c04f23ee02b2903c19f268147deb71917d802600540e181952e81456e059801b01f60f2c10851578c224a2a87cc467162d434e3a687490bb5409e16a878f0d1d3a2e19297a2815b5ef40568ec4949717c42744321834203f2056d15b22ae012c009801b015a013c1908ef50062139447488eb24e6232c8ca965900e657b427e8299024e409c5258ecb0bca157c9c98e8b01fa1e3ca924a4b809e02b41908ef522ae012c27288eb232a57b401880730532))))) (q (q (q (ReplayFast.packedGroup 6 0x426258bc6370d1121ce8a6868e8d071e1c693415b90e6558c34193a105be056c85b914d26a51a0e16f8683091619fc246849308ce4ce4722815d159a02141a78b1690e75164341848b179a21cc728887318621a0a439c683091a425c16f803710e618b4341849328b20b7c0ad80371b9e39ac048883d0bbe51be3c48d26a8b3056c33f9459209618dc37290f8a30b461441e545985be00dca2c863710e551668e88682a51b4a3441e53a3803a005c03f534f8e6e51da8e8d5b12065373e154969e8d070b7c6e7868302b600dcab1934f23a249ec85b93a321694d3e7b38f0927463d9287bd0f71e9d474693d8fa892bb25740474dd1988230fc1da4dcf8d06056c16f94592ac62564116832d006e18b48e890db1b9e37448918e6b05524d3cba551d18c5a1e24024822505c200dc1329703051651bc8e88e68a8df00dc93d8d27128e233491b8e50a8b31a0ca2c9461aac63d92a2cc049006e346c9cc8f54a8af499495254558cc61a1aa28c1a10371513e0c88fb2a3f7062c7d44dc7809a5a92341d1fb0d06371aa18c1911cb51a0e01b808909924c1c4eb927b2b8623a447388371196023c23a847302fa1a0c27e887d0aba160cbbc903ca85f5ea4b0754099196239c475847521da4654b2853ff9056210cac653f7831606447db53bf85c20d629dac789163d4ece17082c6a23300dc88c53a38cc64e8a97dc1a125f54e8e3c4818b23fd4e660618320a70f18dc9a9c7890d1d4d3e1709276a65b11d4316931ca233133c88c52a7a46e49bca0f512392ba48da4bdc62d2245056e16f815b12f64a9c245845b006e18440ae821b267602140be828b05520a941568095107a20d441c85df110a43b489d81a9091600dc99c847909fa154c99690331b26090cbca821d2b96509485a532d891a4cb481453398c6e56c49d0532d89924efc05252a782b6575c7a54ce989162f36154934691171d1c3a4880e82b7222c370815b179a0b7c01b929727424be433190b4979b056c95380370cfe33a40adc88b0dc225ec5e682df006e49ec0ad90b4a1d7428c6b18fa882b700dc33192f90c5a49ec6c98d9708b6346c851860f02b52f3616f888b0dc200dc7b28d1b08b625ec7aa860f006e5f1c3168ca1193e056a445cbcd21d60b7c94b888aa1d72f3487592a785ba3c9a875cbcd006e19fc674d5f908ea234c466809512f6116c0c8818b1eaa3c243078d22979b25ec22d8ce882b70aa40218d23032e086cbb5815b21d606fcb00497b979a25ec64e8dc7a60e40ca4bdcdc7179a25ec64e86e1045a0cb401b8d911ca2365485a957d12bb13540268835107243b48ca80a521fa2574038497b9b8e2f344bd514d806e53a24bdc2df193a25ea6e5d17309aa42d24bdc45b006e394491b804d106a20e4876919500e60a2cab190b509aa25ec87e4dc79e962f3622d914d1b8e4a9c16e8e290926372c3708bcca54f45344d49297806e49ee0489225906e469e47495c29b8f0b7c6e34dcb806e1324ae1976111d223bc47388eb1196253c876919508ea563434186b91b95371e8a69563045a00dc19689a9012220e48ca883521da132442f8dc71cd2372c0269173014a5cf4039514da34e45348fdd3071e4d469eab182df21ed45362498df8a1ef00dc6fc8f650926217a873ccad02f5437e3b59338a05713f46d0d57309c9348e0a7914c9a370644b384ce985c259f25e6c2cb006e2d2417b835705165a725a4c04d2aa92576085841d060625724bdc2f712f52c3e01b902a92f70b841ab49658c6e1a324aac83711964c9248fc513234d23e63c38da0915f00dc2d285ab09fa05f48e046b98e821d0c35c437b85924a9c1bd48738cc653aa436c4c72b81217e2638d4e909f17a4b9a47b180ba031c9fb45c983364b922b2c0ed27fd0e26145837104c50ca647c8135111a0a6a027c329009e417a110c1972eb107e6283855f23f506e630685150b51013e194907b0f6207e40f1804f006e4d3cb258839232a20d416b8089091e014c60e89592b7201c414c82910c6618bc0dc80cd01b62354b26957509d6043409d885d10be24c48aa91990ca624ac439850a83734d3c02782d70f62123c4ac862f0c6600dcb258839232a307414895b9299620d419481b90442592c41c919500a601c441a88d5107a177c04486631c26438cb508caf09da1d9c3a1810d07122dbc4098cb5082f213c458438986ca2592110c04f091e56e401b805300e2235419480891f5a2dbc281812b0442213448289330ca6515a135c1a10b5107e60278037269e592c41c913b232a20d446a883d0bbe06e416b81f90652022413594a12f7e48944ac95b9260e18cc31790231a36347481b8053195e198c2668e1321c64eac2758f6f0ece5142135c1f9009e4d3c19481b91ca241ec11680372c9620e48ca883511aa20f445f91f305ae123c0298c1d12b256e40388299052218b4319862f09fa15940668b0f01b60e241b8964d2aea1d0c275810d0b920614221889b081a10143c1841704d5172641e85df106a02247fb813b0cc6384c871885d0ece208a2b2c2d7091e25643178633006e592c41c9195183a0a4402980712b7244ec41a88d5107a177c04485652c9a55d43a184eb0b923eb465a86631c26438c7b787671a451726b25883511aa55d4275964d0e8620e48ca805300e220f42ef8089025e2dbc6748ff70442) (q (ReplayFast.packedGroup 6 0x41ec02c90f10b5e5824a1986b31992158c43e5531806e49ec6cb8d93029e5dd423988d3119a02540be8dcb04365db429e968e99cb09ac02d8ce5252e3942672c05b1a4609ac066838f252e00dc0488839232a56e441a90ed11aa4a9c83d80372b160f1402684cf2b3e5934a6190f10e8a0434139841d15f20e64a198ce495f30f140269173014a09c457c550da83a20dc31688e92a6634f2a2bc2e50d5509ae02d80371e96024441b88e904d63c5ca2b91e51ea9515e02d8037012220dc4748d232a6620e489d84750c5a55e2135cd231e96016c01b8091106e23a41358f552e7245247ad426bab7213f425c860d28ae09ac7ad879b098a3d9ca69c5eb23ad515e2b581a12ed14f5601b819127aa4b5aa18c5f10f1620929cbd61d021a23da97dc86702754b5e3c5928e992b17dc8eb4c9399263254387516588b60b941af4d2380b62cd4691929721650d3e1a783490585372e0a79457272d348e59a8f628c37010497d426f84de186c4794af9821610748b2495d8a1623de47b813a80b7257402d8af91b965804165803702fa100c0c283f90322012415494a122a2373c69182f70c5a18fc31e8475119244ec87688eb21e24b5c67f8ffd2aca3fca96bc049055252846bc8b1a9b970b2c02d804915f20aa4a50895d006e32848a882251b9e0c34bc8862d25fe11d4ba588d31e2e2334620c185011d2be657c805b12ba372c0c28c409b9700dca0e808f0c5a20d4876804922a24c7417b828b21e2517c7224c4195f2016c4ae82cb006e100c1fc81912a1a31047f98e191ffa132425c94d32ba131060be8037107e4544ab1836b05ee4b5c316863f0c7a11d4464913b21da23ac6208dcb1ca131060be84c922e63104ab29430a5af4544186830b107e0dac69e95310972030cb458db125ad54360248d23a2a20d241a5931d0d262bda57ccdf91e96016cab18f6512ba454411280490596131c57c8f17030a5474a0e8f550c5a12e413283491a792be64ae805b22a20c341858ca1193e01240a18af90ad2256a57ccca1193e05f40c88f55018615c4b4592d680b7257416c8f2700b638a457c8d2320652be616c818515f23f3a691c0372b992be616c8d2b1a5e05f420183f903224e5c81e8d2315ee166cbb6405b85b240cc16c867313ae34b4165805b006e13249ff88371196497423a818507f206443168fcf207a1ab49be946322925d742b8879b264a412c9c49043209a08243d68af8963701040a795c692bb0b6459a8037065a36fc6e18f632092558c02493a121ae399c26a804d12ba4ffc0c888cb218a5d7458d81a92a19582e3c58594ac035bd46e7539980924e62af8c4d31b8d57be06195d7832603eaae8c4752b9f18b469e53ebaa624faaae6d225011d47668ec8474ab8f01f4932835eab1b5074047945f106e08e49ff41f383d207cc6e354d39192234c876883329a555e625c8d3caacb19cc25c856f0d561e54387929d0a2244542d384c10bc6138aa99c6df2c1e3d92a69d58b29a645caa92d0ed22e5529e3f2870ea77f18b46e753a185c20aa402194a11b9e089413097910e6e1904380846b0c460b0c061830d2be1426e87693be966b03bc0ad803705be2cd49d08ff2966b03bc84d971905be00dca5393070122217c6e68dc9209620dc474971f166a433a84dc2df01de00dca53909b2743061404a8839227611d43168dcf2741426e16f8037260e02444ac95b910be20d441b90ed11aa23a484d8f272c0e542c81454a785be426c16f94a6aa1716bcb0494c321e209d48dd91792e2153ae170830d06b153a621486d6a137426c077532d91964cb2a6bcc8f21e2345a17dc36f05f5426e84d8dcea98315748a354a782b6556c4ac54a186d20db413053cf89b2076405953bfaeba4cae0d494c2a24b19e489251d5ae3a448e8ea95a6a2330c3c9df50f7a43a0a2c98e4b49aac6403a58dc0c32e652c3e08689008acb0da458d438986224942077cb0f1ca22c3c0ad80371fe64c1c81982df12b202443168839232a4b4c5a48f4b05c20c3c9e79323096603bc7d4817f025e529a03ac38900e903be11282e1009203bc98e82690aca009a5a4c03701224c1c6c88d95065a448c88c907a961f2c3c5a482df006e217cab18e6896932c3c9838e28961f2d2416f8b0f006e024441b88e910724654ab2862d2656056cab1900f2e3e530486790f703b252825a4c2df161e4cac17b8b492ac60c3c87b4b0f806e0244196932b161e4c1c81454cd8dc2532e3dc9270a983024441b88e9106a43b426492a7296b495c0f69606a4e30c4493854a780ea0e245cc54a1a64612bc170830f279e02e2a42c4c911d2239c475883721da465492e925703ca507a8e2c7890e07111c2064559822a058a0e4c4d523bd056e0ad91c509165214a50805d250e402c05881c9293605749a389710e9a1bd438187470aae15643068518a9434714a4fc9a91939526ebdd8d92a5f3070c05852c586aa116c37251c582b64b140e191c4a58b4be485a815b290a5e8c49192c4a5f30b7c0ad894d006e198ca4d92f8a93b0dac1b682c8a93700dc42f93a0a90b0c3c0ad4c01892a3002a3bd7a3062e181c0e790d32a12019426c9476a9030f1cb105477aa224dfc22a9532985730ac4a788ef2c1d51c623a913d28a92cbe31b8b2ea8b30c3c9915353861e5e8a99cc5eb09c145367358c31891e) (ReplayFast.packedGroup 6 0xc3c9e0434180865282060d0fb01820d0415282ad04d6568c02e8349016231f464092c281830d0415480c105964e0c65c872f0c8e18945e14341861e09acad184d92e32030416583590dc60d5421b834124263ad21a0cbb71db600f426084e111d223bc46588e308ea3a9477b8eed1df218b42f687ad2f361e043f040c1a1f6191402e90bd054a0d0418b80c08683191485e82ad02ae51b4257804100ba02c417293c1004234da060c0410956480415482ad06820d240604ea3a27611e2322c6452b463a1e1358bb7af7a3b6a322d0fb0c8a568c13584d91dda3a4c77294a91d49224674d8e871d6252a47594645861e5c649e08645176e017405882e5112210b400b90fb2b4609ac0b381d328ba3a8c3cd83550db201f2751cc7d190225c2270c4e11d465c7c2fb8ef29d473aa499c8ea2a1eb5acc042422f831608ba135c2b904d533c60ae86112675331e3068c148d2300dc41b88cb011e11d4239817d0d210306255938319721cbc32387010c4a03041da480d8c161e6c4064b43a246562223fc5152a7909ae1358b43166a017487d830f095e02c4991847f05962f0c0108017045233c4156807b198e34de162816727d1331e02e8b43166a0c3c87d84af016211fc1658bc3002e08a467882ad293a4c8c69b8cc705b23f3a663d2ad198e4b0a69bc2d9206533c616582c5085a5274991835906aa01f41ea8115076a1b6437182d91a6d11fe87d84af061e017405884c1168611fc15682a5061e527401b8d4f1b2e4b0a23fd0bd061e43ec257949d00ba02c426c84c116862cd423f82e511224f042168017045201f4a3f8cff198e4ab46cb4bc3a1f60c3c87a426b84d60ae602e830f25f109ae187805d16862cd4b8c91b904d645f415682b919e22f0a956c4c12bba47a2678c2cb00ba02d426c84af28ce5c64448949d19e24e2437a87010e8e0e143238ad115fe2c1c5818ad915fa09d435b8715047a1cf25e1d71922fa0ae41358b43176f017405a84d9095e5c641728891293a33c45db8bc327122f1435b8dcca2fb09ac02e8081002e4f02135c05d237202d426c84af098202c45a18b3508fe0b2c162816704d62a9a23fd17d201a00dc0bf8095106e23a485992ad08fe55a28becfab1eee45f47dd52ada0fa5c7c8474cf180ba02c417288912e4610b495f4b43861e122c02e91b9168602d405884d9293657cc0d492ad091a33c47cf908d02fe47a42f6883b24f207ec09381d703a65d42956c05d091646e49568fa8a57f005ca4952ad96863fcc0bf805d0916519c81995f3293602c401b82d906ea025441e8839110a4b4c0eb81d312e2021409380eb01c211b4007824688f717cc23d50a18bea4282953c1871f49219637f8864a3f7563c048500b8ae216925a1c05d2016122ca4d815d268e0ab415291fb0c1a4a9c0588b432d2d4a9e1a382191686593a8fdd347054a0ab40ae805d250e402cb5491e72f2a4b02288c511018a03f28efc4b925593ed6026941a99cb53640bc47038552010c11292bf1b9d09ae0c581851eed04ce15382a10769034e18696ae819f06147fa405b80b6034c13580cf0266358c94b90a282674a5c7d440cf84d61c0c06980cf00b604cc67293a5214533967d48133966a0cb467293a50266396c9d282d90316580481e4133831604ca672c38f19ca477ca27941d05b218b46e789d699cb33142648e09289e3392135c0d300b609aa381c05b01a6033c36f86e31f6a1c0cae188e9106e581401b8837289e023a7dacf091eaa3d2c7b2966f1ecd1c0e85193a51f5109ae78493a51ea9034e13580d3019e016c38191fb2af218b4a0e897b831606147ba4703a3f612e4371897b1f6a3fcc85b817f23d2507441e862d117e4a9c33982e51b9e1ab481987810e054a9e16c92a6a3f725ec25c803723f60244adc8839227611d40ae862d0ce60b946e786ad151e1e7406e8387158947ee4bd8fb523f6507416c862d254f373c8194fb5ab863ed447451df85960b647c386730552010cb3e822528461aaa4bdc0371f5249ecae188e9119611d431682d91b9e3e1a135c05b019e034c59a832d12f639447d4826b23f604ca4bdc4c9071e00dc93d95c311d225ec7dac8372c0925ee7048cc512f51a4631684fd0d21034e7a5805b1e12033c25c960503165432067c05b166a3d8c59a90b3166a3f0419680cf1cce4a5c59a818b05b250749df9048819f3f049d290c50992370c6df8037252e25ec09982cb2c26033c2f1857101a5348e0c28f6a9033130cab4470386ea1c0a13fc27f05060ed2135c037012256e441c826b103101ae11f800b00d60382135c721012220e48ca8835011209aa099c0370265339601b958c92f700dca0488e89037130c01b808911d2239c4758837119646549b7805108ea11cc7b7826f8e4213fc7ec426ba54e0134ac583c516de08cc137422f83223ed2099d41d12b6023c41c9195106a1c84044804d28be507c5b782390265034e0698472819f013401b808911a6232c41993ff283e562c11780cf1035034e026817d006e022427e80d901a6169ca0f91df095220ac17b8011043a0b0a099c13304dd016e01b805b1a4609ac672897b2a6155962fb9098aa6354c4a99c2e5159d54c6020838f006e022436f927b216a365426a95311fe60244adc8835107213f487688d52276373cb538475206618c40ab94372146))) (q (ReplayFast.packedGroup 6 0x60c016812f1732213c1fb820298470304a548c22a54735549188daf189a5ce447480c106da4a8c95884e118894afe02286c4a56349ccb2e52ad8636136c33686df0da94a8e6aa92311b5e3134262951d2e7223a4465836d06d60da4b2c84fd249631a405f929f190d313624980c106da0dac61780bf189a4a7e18d9250a51b47a4a8d8c22a4c70e9c1d2839b07523742918c0c106d60dbca318571216205ec0ce81a918fa330c0be85ed074e0e941cd83a90066023c41d927903f604bc6e8521da546584a901c19d216147162bb9262a2fb129c0bd50b18ae2205a619c449186642c476750f785ba4a34aa750b1818226a459a4f6f80124d8264ec493166916560c485949883061492e4c33889241ea47ad0a90bd242c2470c1a92461231e8a0938a88934c8405f80c11c3202fc22488c7082e0b7c16c900d24263f3a463c0bf1fe5112605f8ea4882f00ac61940bfa64202fa10fc6632415043e22387e0817f02fc060810f099a3794044978e821f02fc0608de1193a1122077c4d91edd033e25685ac817f4c84018848f019e105c067848f099a570408780cf043e03bc05f848f099a0304b2c84fd1dca53dc47388eb11aa465465797570a36049c27096232dda12542ab40bf891e13340608eb52b8215f4018848f00a60334266965908ea1c8427288e711d623548ca8caf2eae01cc275961d025a08cc11c88f5019a02fc409849505ca27f2077c031091e03bc20bcb432a6a20dc62040ef8062123c266832d01de45f446394f681df03342be8ef5091e1914077432991c223b210fc0490062123cb07969b11d20a2c99640ef8062123cb07969b11d2239c47588cb11aa4654b2c84752eaa0ca465740cf8062123c02984cd01820cb4067821f01de06144ad9571283a20d441c872111aa4654b26921d00e219443278135082e23ca067d213021e0124247805301823b6c07780cf2ae2507441c862d232a43da8beceb10c8a3b9a10fc21f1d5d448e2c08d26a1cb512cb0e4f6f8ad617fc913856b097214543f297530f3a4a7a751c031091e024441b9534910f221c1234e1bab6623a4b9c44498182105c711410fa642043c2248eda837f0f3c0df4c9d993a2cd49098e528893043c0608c9d0891366625785ff0a4a54e2691cea31071043e060810f1bca123426680531d4a3a4ca0d91952f990ca6bab87210ca20ca4b0e486d8aee0764a76410f891a043c0608d9910da36642468d2291831b8c4604d9d8dc608d26ccc48d018203bc6cc861f24263f026ccc48d099a3dd465e84e49a47030407792131c3532f647488eb106e232c8ca925d2cb20364bab486dab6e23a441b91e91c11043e060810f10da3e047e48e230c3e3aba436ceb501823f3c7148b43091a187ca9a88371a464972087c417021e32f46cc848d10d93666060848d099a37947498053285a506c772882b232a12e446588eb2cb22244b8f84fd1df253c47764cbd821e3a9211ac60b0f3612e465e95230d49043e6cc810f018202242668e0902fe4baa087cb430112123401e805329e654d441b88cb01224dbcb2c84751052465431c823511aa23ac4098caf2e3e043c4804d9981823864060803d092a0b6424684cd2b7202448eb84fd0bc6598261ad53f25c61a0a619c491099a353a460c79b0d4d209e0c0837505b61e24460482389b251f23c1c5712a79187e24794f2882f4c8410fc21f0f06208c30f8edb019a209c7f9838f0112014c24780cd007a1334851951b030e20d441c941d12b623548ca913b0c7218c427f964d00e201cc3a18416904f0224029848f007a13347fa8d991b3a4294a8d8187283a256c41a88390c7218c427f9195227601c403984179ede04b4119866b082e204a411c7830c3e3fcc2be80cd1db6014c247803d011206144ad9571283a20d441c88d5232a18e4657807100e613acb0e812d046623f441388128f07187c24780c10f06112475047839db6123ca798fa88c3f0304728450b83b25baa10fd17d2246439499080c10a1618dc01e80cd0cc630d46f08c3301120b74048883d106a20e42ef8e1322761a34a648581043d142e2478b351db5087e16e80890c6e00f43318185012a20f441a8839119a177c709913b0d1a53243c1878d09da142c47a88230c9e087c30f5123a24643960608e17091e2cd4872517da64245f42478b351d6945f60608e28a24703048918e23091e2cd49908eaea2474c84060917d2246123c0299117263e506a8bece8d1c06123c07751239bc2327407748c1a38a23043474b2996525acc5ab50fb878e0a6a2cac78f0b2943969908ea090eb445c46787a90c6e0b6c43a50bd8e660e1a220c441256131860e180b3095a05ea4fcc0352bfd22462fb84e68c4b27e411d8a0484d700e40c0837501c1074e0c5837521ca0252060c0c128da074a0ebd2e32849074e99081d281831894060848b28ce4742060d32101824ddc0e9c62521790306990830f00ba030487d80b50956480426c80b10c4a09ac0eb81d311220aa46308970912312bc89193231121448e040807d0a8a152c255931724023ad464092d52fb943ee3128043217b09ac75a4ccf895e4c8a312d3210c49332e6678ccb07693a1e24690969a6f446cb2e4bc389b24f32312d71904d6189477b486d9dea191643691168c4b3a1c060826b1dea0b6c15cc03d2405030615c80c089c3) (q (ReplayFast.packedGroup 6 0x122c26b95af2066139447390290bfe2dfa9dfd0e9207a4e14245832d09ae275c6978d2b259a013c157801f00324ee405993bf28fe17fca34898700fa268c1e981f7132d4e16874903d0ad6135c4eb926b23a2266a8c7d0332b5e474427250e9a1d23ad481985f3065a56bc8c7958f2dad43a681995af13ae1d9482482eb013a311e00c94188ecb17ccb5c8c4711d11a0687496d68c33186434087652709512e0439028a84700ac04a462980ba5e7a140c2810c52196a994c093107a20ec2ef911b0d1b4ca43465409844a5f2a9ffc0c100b54fce40191aca7b30eec06e837699b71d0c30b8cda971b2e3c5c687d317014f363e68af689d3441ca7e84e8a77f02d421880b299eb4efc67a8ea4a77f4efc772817f1f654efe0c181871d25173e2e785cb096d4e2e0218265079a5f6497f8b0aa6ef12e43cd95daa6df067c97a533b8922130ca8e532d808e550a992c19d26014c5e026971aa5ab5514baa52c38852108c3bf52c185ee4aae1b6836b05c20b0291dc1a102a64fca6eac0411ba9443e022819f1b8142c61b5836f0386064c0b94dd586d20dbc0a795d69b830da41b791a499f7010488740ff9b8232ec07f4af18aee0dac1b78cfa81ff0dac6e08af1107e03fa157c66d2aa103fe93182af00a2054c6588c7d00a2054c249836919c656e427e819301fd0abe931849307360e9c1578cc31aaa34ac24a829506d20dd45d54cb186d20dbc022923a98eb12f48a24c698926583ca7e933c95e33704634801300522bc464f8c75293632c2699c197216132c62648ce31a9d324e33684b92aa131d66998c7c95e32bc40284c699b8231a468b83a707360ac464f805100ba4dd2634cdc11a6631a4028814f05f613f41b7836901f605f4a4d895b18f931a66e0836b107e13240518dc11a66324c63a82cb05ee4aac01e8dd5091a31a4658809106ea062c41a883921da4b4c87e800d0016074c23680e8a55732ac62f94d721bb43bcb024dd5a52e31f26dac0c1009d35fe16c80909a2f0dac41f4d0b9976370267dc1c702f501ae006806a98eb19cca4e4c6185ee4aaa578c36b06de31820fac5e52e990146028832d1a2e013c0fa43a986da0dac9ec41f595e201441b6836b03ea0bdc1d48c530602494464343a9993e07d417b8d1700a20db41b5830118ea0b5c928949d1a16198425484b519f6024400083a899f71324044883d106e177c474868b2d72139c3c08db50bc616ac0be92eb1afd31d61b6836b24a2375262dc8e911ce20dc87690dc83eb33ec028832d165a0b2c62d8c9f099207d486e80a9107a20dc8f988e9067607bc27341f590862124876883723e6239c049833b03ea139a62dc051065a2cb41658af118b6314c2648c752563110cb6e4d7b8cb61b6a68bcd170986014467d844306da19cc1b582c905ee338cb6d83929a2f014467d844306da19cc1b582c905ee338c5788c69030a340e90d809299c70b2c6494ca38be600eca168507092e5652649c36d06d6566a578cd3300a20cb438587090dfa1c340278af11946324c59f848d2aae323a66bc48d2aad2bc638586fd00a2335c671822d0c920cb41d2839b08ba2bc424695571b812bc66bd863708862bc2671c32d009e338c59f8d1699c70cb4027848d00b22cfc1b6836b2aaa0bdc18092511a71335e028832d009e338c6818b2d091a0b9caab8cd6a507130ca63525b8886265a912c4932aad2dae22189fa967f0b9c5964857813a12a442b4b2d874e0e941b6836b05820b1c33c832a95bf2b7c0f681e516d52b7e59f81e916592b5e56b8adf07de2bda6d4d4e1113534ce1b6836b2b39332e24e859286831c2c37e836d06d20bb4023864104d101466aa805119f636a41a08c9e988b43bcab84c2f91d256144734341985e496c1a08059075125b6246805a875313241d4817d012620d441b90ed11d20294a1981a925065ae46654341a4b6016461784c906da0dac16581f305be31141d4834102fa34cc160803505ee25b404741f3899200ac2489485244a138c0f9925ca5070dac1b7934aa4b730bc6bd9201a9362cd2617c70b0dfa31f492d8c2f007e4a7c941804b00b248046bd8d170c925ee2941c4c921da02940d49282a53f0bb41a0528386d60dbc0bd84a7295930be92d84c9250601640268c2ea50743b41b6836b06de029487e81a905ee4a0c0bd525ba53e239c92d8daea54700e4aea529fa40631f2946c4bb2959496e26496b8a46343b447396b887130db41b583889b5332ec6aa4c7583520dac1b78c53036205ec2bb8c7487530e941d4836b06de05cca6c88169adf0bbc1a04d6da9ba20d2665c36b06de496c6d44cbf8cfe1c2c37e8369045a0dd416d86370c922eea65dc36d06d60b94acd4c5985ee4942626c49300b5308e0bd81730ae2069a1a0c2a9068101460288cfa973320dc465883326dd01466118b991aaa030462695e71976014460f8b3518b2311265dc36b06de31a46588d6f274a35b42b5963a80a331f41d383a507360ea459a94f3168632fc6658cbb097215ac0284c4d984635541b5946318990146249857d017e130ca9a88371196014499285e32ad131661b684e0989b31f406083a7074a0e6c1d48dd106da0dac2498daf16865474263929f1afd308e9908d54973317b46aa80c1246236bc626973911d223ac478883724e601dc8ca887925464a34611932118b2) (ReplayFast.packedGroup 6 0x4d5e3199652a67f1ddc25b532b886e0cf25eacbd52e0230528bfd17f2ae148c6261923113054c5e2bb81d92d054bd602e81c32e7e4eba967c56b2acd4b3687688d52a154ac606181990aee06a40ba528b89920134a7f9612a4bb067c022933ea37f01643dc84d70dae1b4417b864d237d48f6269808b10f9487e0428d8727d2095407d521988b24ef28fcc4d72431076e0ed83e12dd547d619281d90c5147162469296a31f00dc246928aa30300bc14a8072a2b70bac3564ea3a6763a8a095c41d078a09c40959130a29f12ec0d1927ea28b0a54ad550e389ca53d4a0f504d833e4da2825cc9d009d412690f92cd2a51410e24982b8a07b130c2489516a0670bcc35450298cc6438a80ec55d2d8d3f3e25786a49f0f10dc8fc4f27832a503a75ac4d5296138a6247812f26f2507a6c3c01526ad34be93282189a5b1b2421987c29a57005400d80809a53007400b80809a47141c5544d0d88625e52620c34707a633b25b7c0371a4602524ebd6bd21f9214625e884e8013002481947af830652420a1c0b3016e004c141814322b64dfa26fc5710336169a0dcc17f230247a2071c79b259d00260718eb5001238a4b4681b881c7038c82184df1f9e06143d7957089bf002471481b90ae2275c30681970b4e13f428a8f8709be20e489d95b12b7d137e30689d70ae2065c2d385151f0e4bdcb028eb48373002471480e3208656bc81e85e50372214475a803709be3f3cbb684fd20524744ab9956889bf214475a803701c6410c81e84df2a3121464eb80091c5206e40618157008240f40719043109e06647e780fd09fa0624426c5e50abe21420dcc0e3208640f42f2855f001238a40dc8eb51b0e2134428c58f223623b4b3b484f832a4bd2426c9d702fa4bd20dccf8701c6410c81e8d8703e904ee8a781a124765c1c0dc400982763f3c0049049289623ac8ca88e9119620dc6208eb5092600c423984fd109a40f4b988f8728360134427484da4e6038cb2e904282770024824944b11d6465447390ed11d2232c939883701c6410cad78d291a5a078c6868f27009a4c5c87e81b5036e310475a8d2b203a0be4026808b092600c423a84732bda562c31783c522d2214442e884d16de04ea695c0e32086275c8a293251f0e40f40fcc18f03f134368fb8eb5188300acabe484f9e4e1866990804e8013512c474883700123ad492e8619032240f230cc6191f9e512c47480091d6a275c30685710926255230cd44b11d220dc0048c411d690026a2588eb232a23a4465927301c6410c6948d2d092600c423a84730e4234342be84ff1b0e011463a8fcf0312213c30c95b3001247ba686c4930062512c47488cb08e613f40719043207a06746868fcf0c1a16a43cd904d0bd657f434d8b129a1b512c474903d092600c4465847309fa23c443c80e3208617b42b897312a7a3e1c826812f0302111c1014c47805a2dba4a5c4d70db61b543dc86ec922f4f6c95446cdaa961a922e4c577038e06540ba801528210abe876910681c7245c81e90332b62038c75a86cd055e412cad791490b925d747e78f2703520614617960e922f40ccad880e31d6a00dc36695af229255047e746cd81c63ad47c390332c0a20dc47482af20964744b0740e381c6275cb6240e38d9a038c793891700264f3a48bc9d7013a1b340718f2709b207648e28339857602da071d03d055e412c4eb80e3239a232c48b809d05c60bac80e8d412091038e157904b1086311c4a588972b5e275c6948d2d01c643f402b804d00aa38a401f94ad013a407416582eb209225d41df833908425f52071c2af209640f47c389d70602407417194ad013e38a40ca8fcf01c640ca623d5af13ae02a40528301009a4074a568e28922f00fc7148d8727091b36157904b13ae15ac3668fcf2956067448b8015013e3c9c0ba81a9059656bc171901d06024ac25bfd0ed11ce583a366c9d7247a005447042af93ae0abc0be86cd207a47d475a809b228600547c381811f9e23860e392ec8d9b0abc3668eb5030e311c7e746cd82fa275c8a1818f1f0d0abe81991f51d6a2dfc80e84d713ae34bc69586cd209219b436282f10dbe00649be82af2aa50f8e300856b26ce1ee42928d0d07c51b365bf901d09ae1b34a66904c8d9b19fc26b87cb0d9a40f43c393bf0cb226ba366d0290cfe47d475a84d70ad61e248c788ef11ce23c447190ed10f21b347e784470bee1f840ff87ab11c11b365bf901d29ca1b349958f26a77f56bc4eb87870be2139c47492732e2e16428fad1f5277e41229f1c1d90bb94efe5bf901d23a22cd28facb7f203a19b44eb86df28ae2dfc80e82e523ea2dfc80e866d09ae275c6978d2b26fa263c157c72f096e0abc3b886210f4547d65bf901d0dbe275c165937d2aa61cbc9f150e989ae532a623c18d22923e1a5bfd0e9188e3ad45bf8fcf229240f47c391d12749311e8fa89d7188e026a9c2d659206547d62bb91f48c4315cc2ba84b509ae1ee436e95db0d521b443cb8620a3eb135c5bf8fcf21d240f40be91f513ae49aa8fac01f096240a4a848f2723a247d43039662a3eb275c41a88c92ae24e4c75a91451f0d43a65bf8fcf09ae275c2b5860324d6007c00c902923ea3c9c91e8eb521d205f4ab8883523a2598a874c9d70046180c2b58d2f1a56476c2d3873127a24a725bfd3bf1e4e43a481e856b270a)))) (q (q (ReplayFast.packedGroup 6 0x7cc8a384ad24e20a1c96d8ff3201e105c7f342879cfe3a9477681b1050d21c69e084a9097e0b8c161470180ca07848a346fb8df6055ca4f815302ae224c30587008fff2cd473347018bc6002470c8e5b1cce062416d878f165d175621181712d66054cb0b83cf07021bd42b280f125ca15dc8a381a92d6603c4b8380f70c0a16a40ab81270012175472d8f55210a00bc267848f1b8d17560d486052d66054c0ab8229061603c407a97072dda03dc38088070baa15440ab84948e034f041a88099050e22f4584878f0b1242cc84a89511ccd0a1e6f28e7f1d4a3b6c5db94f883e7428c7728e5b1ffa3d540f9908483fb428c772896d210905c61e7842302e2117411282e103fa2194185906483fb0f3c211817108ba0894170950b06fa2d4c143961701ee0da40fe82590ffe1c04402887122320782438c42302e2585c3ff86050e011ffe1e7842302e2117411282e12a160df45a9828706d2159494e830b29fe4c8c33d94a68e03108c0b883cf08ba2d4c143816f07660894170950b0e0213840f09227095609ec0ab80668e0303dc2118171079e11745a9828706d20894170950b06fa07f4170950b0e020df432041fd88ba0b84ab1961726120d4c1a3813326d2454499187470e9219840fe880729261e9a0fec1a92c2e10dc09385e30ffe182c302857903c22d540fe8b9b19e507f65aa80890af207f44388b791b7636ccb938d7c96f315e46198b791b6d2d566418c3319152d4e1e791e101e21cdc3becdcf02c50a1e3be83cf084605c422e822505c20a1ca85477d879e108c0b8845d2c2e089409385650dea0e0c8f0975d228e0b8407a84b1094e12d42bb885904f64cb41a5830f068e012c98e862d0af21df42f187ff26be2d545be8c5d18e6315464181b10f1e2d4a5becb7d19e650fc64d4b7d96fa50fc5cdcb791a0d2df66528b7985be1e3c5af4b558af231e46d58dbb16a30b7c3c793288efb4cb42bc87490e9a2d3c6dc45798af231740c48c728af306440c28cf282e3054c0b8428787660df41b4914709621df42bc8b5104f61c3c12e8287280d2d4625884b504f60a0c42c4b4f969e2d445bc85c1170d2d462dc85b716f92d3e5a88b4f0b6a2d525adc065062602c2584cb1315562c243fe858b117b2ac4586858716291b1e0198d1a8393006c1438175095a15dc36a938882e303dc1e783830dea1bec211817105c20aec12a85650e5a1be40ae8423041e081c10588bd0392195c985889283930a2400d81750aee224a0b8c20b08460f3c1c193410dea159439b872d0df6465c10781bf040e089407b83692a1a22f40e4801b00464f1c8968171271609e442c91510cf21b1c3738ace8d8f12bc10380b10416083c0f18b9b16b61b1c2ee85390fea303ea4f8b00973716c42948551181e122c5cd41c9840e082c1e783830e6e108c37a85652a1a4d0439686fb232e083c0df81e3044a03dc093836902ea129c25a95f70aee1ab442c8d8305ee09e41429209063e099401485290aa2122c0e48c0f16b62e6e5cd8d2305aa3b047448d5b8f1e063c2838b769a473b9c74a818f1a452e6e16982df045e3cd471d90691ab652725adcb5b05a60b7c8364b5b9d860b5477741c9973607245ad8191031e3a425adcb5b16be16145ac41c9a18239640e48f52aa1b0a8418593c710b212d40ba550b879e0e0c0b187372e0553fe2118225040e07840b6845d00ca0304013804902c5360e21183cb06d21d249c485650452578c6c154f384be5e5a13dc0f52e7509de13d8276a93b00c4269945f274a023c41c9195106a43b4b1652c98abe1794a4e521f810a361c964921ea9e35e149c954ed836257c2a72d0ef28654fbe01b93ef2865538633982e9107e1aa4355863f0c7a1dd494e870f0af212da890c031224248da96dd51b030e4b6a9aac01726a9537601f809ca9b306c475a54d78992232489d90ed11aa23aca6196090b6e138aa66d16b0da5532e188849aa98f01ec1ec8349056d09de13b8026a9771c543a9485785ce215aa58c7770f81528625c856b0f36590c2d584fd02fa256a8acc63722b152762839558a92b09e419552658e7209a28dac48d1669444e26d9112854b05749a382ad054a46d40e881cb2f2a2cdc4b851b5a68e0574869821924ca113c03f91b512e1524e254952a849319cc1624241805e01ba003c249000e0902a48c00920ce0a5472d468da4e64734346522daab64032597d117165e233c24e922c965f00f4597514ba2960d72a42c23b001151f6261946d81124baaa33d4c329fa2062a2ec1cb03a25f62a25c8cb2a6d493e0e1924ea7e701649e74145a47614540d0860d028a144429494baa7e3109c22f41d783ae599281ec05320794f660ae93f0a1ef18dc87b515985ba2dba686c5132ea52f2e042808100c251fa06ac00f01a92f26138832f22b12f1e1e69704973f09e46864b9d86d20f341da4b9b97362f1c5ce85c117952e6e5e48b9b0b6a2e7a5e4c5b70b722f229e7d71f29fa50ca9dfd43329fa205287fc02f052a43fa9dec29500114ece31b8008a433184490c40bf83c602fa102c2052ad534462f98d1089e7157c279497589aa25d2967c603259d4e161eb93f2a6ff030ca4a4341a27e0d02392c72527b14d9e11293b2824b017c0924ceb80a233aa6cdc0ff1b35029e26780a691531cfc4544231807208c299ac4d72669) (q (ReplayFast.packedGroup 6 0x5dc55c42078ec616e4210925482ef0f3c03c816507561174107806515c6019403c83cf02ca0eac22f845d03c6081c2c58ab50f9616244b489210bf216e41e7807902ca0eac22f806515d61fd457241738e020fc41e7807902ca0eac22e820f162a0f3c03c8165075611741038ab70e02224c1b18419158601e41e78165075611740a9806500f20f3c0b283ab08ba081c105820f01ee16a40f1845f04da0e0c38887370b0e1f2c0b98177002a006c25684a70166026c58c8b232e1e1cfc45e83c712be45a40da857b1cf5224e07b8b0d0e02019407b8892953316e421096fc91270fc45704701879e01e40b283ab08ba082c07b8aa9079e01e40b283ab08ba082c10788931532117c10380650e021fd455648bd8ea2201e96885f88e032aac55787810e02201a449ca9900f2059403283cf07561174103845f0416083c07b8ab10fda2aac45e889295330f3c03c8165075611744e8c72d161125ce25596b6917b2aa438b8aae90af01740584807900e215c55148939546201c557885795661f263e987c88e031c5c38e8b908aa30cbc2a84589878e57ea126c7d90f9e2e4a0f9c24d04aa0b020b2c165084e01e403280f703e612a425a817702f6082cbc091e101e2005423187372d66516c2c4885719091bee01082c883e707cc032870101e21bea42bc2550139201e5558a990b722aca3e4c7510efb25cc3b6470183e601940b284272e2a1bee90b96b28bb312f435240cf8946033a2eac04710ad15ee0c58f0486fb128c25385dc82cb01e41e7816483e701e41e7842502cb11742b286f51611058e21282830ac904ce3e98b9482532e0c5c287cd170d03d618582292d560b22076c4bb225d01e60f9806500f203b403d80f523c203c439b96b305da44bc38093c722f903d637d9369094e1d2cb5940ed80f201941e780ed0df6129c3a58177040e058a076c3cf0ba901e60f9806500f203b4078857a80f307cc24580f7079e5acc8cb813302c6152c29c804300f203d40d38b110ae2169425282870bb205940948700850f06fc9ff822f9d4a3b6c77693f31d9d06fe06093ff1cfd03d61e7813303e6058c03d80f707061cdc39696b301ea01940df8701050d06fe116832d06860df2099c3cf07061cdc39686f70dea5acc07a81f3091601941b4820f089e081c105845b044204cc95487c5050e14e41658351169e2e348618ef31ac63efa07ac1f300ca0f3c1b4817d045e03d43be96b307061c040df8cf50dea1cdc2278133050d1df60be81f300ca03b42bdd715040e224c060849481eb08bc0be80f4837f152c0df4287ae2a05cc9e396b281eb4da404c80f52d6508be03281f309160d0c1a8822f089e081c22d82cb02fa08840bb9715255212b425384b524a65acc05b86fb0dae0bbc02d8287031e3ba4771978d1dd50a1e74782871d3108be0be81f300ca03dc11784a702f203b4b59919726d20bbc2a585a9097d08be2bd822e8df74da48a196b2845f05f407b979d02fa08bcb59936919e908be0be8065079e0da407691430df615e4117457b82fa01941e787332e0a465c17780ed28c605e42bd87a68aa309c4a40437d95362aa454f8aaf04e243ec1e383138e2e587a111cea708923a7a0f9c3cf044601940f9835106964a541c0422383e61bd411180f101da01941e783690df608be2b2971502f2081c45e889284470d2c1a88065252a5aca0fec5c1028107ce0fe96b302a6088c0fe96b301e203b42a8872d0e661bdc37a806506d208bc22888072e2a07cc28590490f9108be37d9616844707f410785512d6603c407686f500ca088c2128565062607ca111c20f00ca03b407886fb0aca05e40f984ad2f4107f62a88737079e0df45aa85510dea1ccc396873706fa0da41e7806516a64da45bc80f70dee1df4227820708b604cc0fe93c71a560bbc95487c5044627441178ef493a3056c7728d5b1d25088e5b88b8d16fa56ea0fec369079e03dc03285510dea1ccc39b837d16f21df4103844f0aca2d6c0998b53165e0c2c879822326d20d6412d8027293e07f44e881c914a12cbe1e780650aa21bd439b837d0efa113c2b28283165d2df686c8d5b21912de603283cf06d22d4c0df8b55841e1df25a9c20b02c60aa40218bcb1a5643cc213927705da105a2a8c3cf0aa22c260a983828aa315441e7806507022c243059617084a2cbe1709294961303dc8f08551079e01941c0949326cd25466f284931db521de3a38749100d15462a883cf10ee585ca75838090ef585c2128065079e0e041a692948aa311441e7838323c20e0407b843712a236c40ab8cff0e8e0ecc3a681271ba215442f186051b7221dc96d8dc5282632024a8c3cf06d24504228838301da4784032817903e622f625693109127109c0f948718d261902380c3cf07061bd41b486d9040e4504111950a8df7109cb8a45d5841603c40b1458981e2069a20bd34b034d0a1e0c78e971d1a30d474a41f399ca05ca0b8c0250591019621181712d660f3c032815308b907262c5858914ad019621183cf02e20e0437a856504520c2c9e096b301ea5c1cb7680f702a6585c2ea86fb00ca07840e44065845201920e4c30b0452108c0a9828705860d440ab80f101ea049c8a3975d096209ec0e488070bc607ca143c0f1096612d4380827a83e708a41858871291610dc16581f300cb0194be441f383c2) (ReplayFast.packedGroup 6 0x1cac5fc872d17b21b645d1872718121d642a68bff0b0a14ec5fd871108ca57d406f8b732e22241c3a28361020e082c5e9841d06e60ffc1cc8bc504e22b8c5d94d618e4e302439683f717b11b663ac872d17b21c9c60486d90dfb0fdc5f44465821604445a2853b17f5041e8ba8bd90e8e10941eb8b150dfa1cac3948bf91ac22ecc1a3827908ca0ed4158951103c6041c1168725168935866018bd9051608ec0048263068633b26afc5a10ff646426adc5a30c953556020921e9a8b0f4c1a6845e9a73082c9484d2b87a60d3422e4d23abba024a690c72b1629342ea2980b89a0f037c06c89b699ff1d0c13a89d0980b00f46d0422f976e08ba142c6d1050a1b5a5f0cbe7180a0fac5f04cfb806a35fa679c2810cb611ac0134ce58bea582a671c443030a449a668d3b315992cde3a68b369987558c9db804e997f1e04bbb4b0984f22c2265dc0372c9532ae26491fa994b563cb664c9fab1e592a321c4fd0c85326e331887c9923592c8779106991f1b7caa9451187420e740f042fb85f615bc25c8511277616b2645c3cb07a6099a643c4b3004a108c21282c898f31e443cb929c8d0f233c88d88d10bbe063c3c78593093a1a1a18ec229063a5c8a162c2eb0ce6136c1929723058a007401280b902de2df2639c2eb097a19cc356804728260894642826903320f34630c7330705210614a802f1081317e261849129ed316e3b8926098b30eac1ce82b681e303c4b594119823214a262ace490386006c0584c53888a0b3419d4c3f89920294a7e971c986b44ec47595c29853157c91e4c1f8bca157ca7d4c0b89fa4b3a152c60705492f6e2f2855f2c3505ce15481731a520214130873723c12f2616b9425127a251c87688cd220e0004b254ba9906e35825cdc19b0ae25d749bf81e097270c349e04b8d852a5afa5c3c4c9092657025c2c0c303320114a254b83833256425bec673097a12da3f8c7f10f852de624688c92276598c47585e310312d5608e81248c031804a504b5389a60c043d686be969f0bac5d44b3f85d65c8a597c2f32a4d15fe2bf902890830134ac58841220d2cb6180893d128e177c3b588df113a23bc4ba833b0fae599258cc2dd246d23fe26b86dd2541167e0249408840f1f3c10345978b3e165a3d0c4330ede51248a987a319261e820fec71703fa23fc3a94b1587ae46b2588c71709d62152586c43126c92c2621897d28e4b1c948b791bc95d715d42eb4ae9821a04fa4bec5c1084207f4b7e890712f92b9e3f6845e826f01b409b4ae58202012432343858e5a5bba091c72d07a20e1208ec1230239044e089806495c70d342314add821607b48de4523821a13ac06e852322e204f2452c7230476229414e4aa9a962466c355470b802a05d2384c4c9098e3a0a321c62d08f10ea6247964c87130bc49c1436d8916016a160c2c11a1635521a0c66309aa2392160cd931aaa01440ad82c10c8601446aa8341221e0e241718d39197e3342160cd5505824c846aa805102b62b8460f836d18be2b74821436d9aaa0ea4160cd5500a2056c57082c118a6307c02684930c8a55549608c5e8583014433f8ae11aaa1c2c38486fd06da0dac1a082e30c920b04afe82f70f4e2b8c2498aa909261912571c3a706d60da4614863717b52b866aa836d06d62b8c1718ae095c7355465d8d9b240231f2557c78f26e11c362a1853d1021190e1c48c8687530c3c95543a78c860e9c1d482cb155e1b9a321cce3074d0ea665d83a9074e2b8c6c986fd0e16190c6cd82cb0e121c3402895fd2766443c28c87a705b632ac690878f0a0e302a571c3a900120e9c6cd82dd18f92b86b5694ac95bb0b7c16d8c5e875332ec1d382cb0e161bf41b6836b06d219041d48262874f0e9c6c9496f92de48da1d4c34905810e9e1d383a901fe2b7457083412bce0ae40044add95ba2b861d480ff00a2056c63e4add87520e9c94f805125ee03fc331910f001236bc661863726850e9e1d38dc8956b00ac55a809093af0c0426a89d6956b49bc60e497989265a723b5c4c70cc624f446f86b9128e2274876830112ea441c054833b077e10547b785bf2de61dac4bc42af80b20aba559d0ed26792aae1b4836f19f50ea61d38d9301fe19fc37343a787120e9c55a8d551b260dac2ea8c3f15560024017969b1ae90e9e1d38ab31b6a35d41d4838919210ea61b5836d099e316487890ed11ce0e4c1c48d44874f2ad41d483a70916318456e80591ae90e9e051832d074e0e6c5708b3f05612b860428d9302ba014256ed5551b252b0e4d88ab98faa26b21d4c3a9193d2ad61d48c9f1b2631f455a949b2b852ad61b6836b18b2316a559c67f0dbe03fc6a24aaf87522cb2555d3bd24c52aa6af29555191d2a8e56e83e915d12a6e2498031009a1324272955503e65a744738271078a43b45e480a51112274620e810b22d1248624981f2917b01349a647578fb21d5a23cc037238e11e2449c77f25390a2697f82888ef310a43e247018ef244222d4c03f0131162640286ec8af70b3c0044419884e109442b420f891e2cd20b9c2a902e507ce26490e282ef12c40134173808649dc0404165a54e3dc203cc4931abd01960328079079e05941d5845d02e609e40a981f32d6505ce1e7807902ca0eac22e817302a6465a0b9c3cf00f205941d5845d13a20194449817315d20194573870100ca))) (q (ReplayFast.packedGroup 6 0x1649f74825a3661b521a2d099216e0d141658825116241d42d9896d1df120962d9851f1d52222494b8f16868b147c808851f216e2c6c0c2834508c6496c83a4345859603041a28093107244ec01b914d08ea2cd44124345803e12ac1a280b4904b18b4049883711d220ec88d84b3094a2dfc2f98b43104a4e3c84e4b7f8a3e01445ec8ea318a22dfa5ecc4b308d612ac6c2909d2762422a5bfc4b308d612ac73793b11cbd2c6e2d98ef895cb210ca25884493ef2844467c3ef144916ce46785b292ab0b0c4a8c2f72aa9233e28f90111163147c196846324b5222628f848d1fd921b6018969d0f6f0a4414c8031170e11cc23a80590992021cbb092d52aaa239c475874304ae0bf487688d5232a333449d92f124ad0a6e4e8888905351e46007823e8ee7133ca3645e18c5a5dba2d9d075094a0064a4445258a0e56f228fc019003e147c2b491ab0032007c9ba806903c601ec2a485310a7a261c4d6899f133a5c2c1e4810d2315147e28f85250ad3527c9dc4525894a213c77c451f8a3e01a461893b88a3f0064011801f004a5b9401b80890962129485b8e6b21324dd4261848d133601ec4c3839325d63684474817d0b0e036427e895501fa3eda27ac03705a64c5404843f1939e28941f88a3e84b701040cc809884a3094412d802689d304341e491890ea5105e83a82cd1d750f960c589f886df4ef4b4d42fb85d25eba157c773027105de0e392a8815702ac1f3883e8157320463e967b0c5a05dc74980ab1dca1404467911b119243b4157915105ee0bec776818f0a0e3b6c1b78ef90c121494436957e86df17c4b0542fb8a02233c88d818f0a0e157c2c785e51db502ae15781771d2618b4055884311960bea055c197190218f431f8c7d0ade20fc8a883e705ee032c0ba8e49035239fc0558ece85f700ec5db8474855f0abc0bb8e931d4a0604316878100763b6c17d8ee50f363be42fb8bb723b10bee28382fb092e2eca157c1771d263a940c0863d0c7e18b476d836f055e3b9428385010be60bec467849728f10abe76d8bb71d4a3a4c01d8c8118fa32a477685ff09b215bc25c85a5055e16aa1b7cedb02ee3a4c01d862d1cfe13245db976e85f73b6c5db942c855f21b41bb81d909ea457c66e8023082d08bea1d920c8343169407c85aa82ef320463e862d02ee379401881a11d4a08bc76d8475195244ec77688eb06de4794772422f82ee25420d0c1771bca00c4316822f03423be436e8edb12a23bdc263976e834318fc31e8c81009206840a981770ad237940188951055d08be31f863d190201240d08ee502ee254411742af9dca1e2c5ec91491dd906860a9851503420bea117c22f1df205dc6f280310c5a3b6c2f891d8845f05dc6f28049190231f4316822f1dda0f94b3d80c506420abc77243e5845e3bb40bb8de50f225144772862d055f3b6c144c03109265e1a117c61102ee37940188c8118fa18f431f862d0fca59ec2ba87910f6e578465c8edb12a2485423a8b871cfd05de6408c7d0c7e055c0bb87e506de4fb4b3d8ecf1dca15d45db822f0c0e4fe476d8e7f09860a242f88ef907ca3b1415791bf1dee132e5bf8982855f130c36e84e51dee0abc47343e585de0aa43718b1a85134fe473f8059190231f414484d71dee519c27481a91d8a34bcba54289a7f239fcb6f9606845f31f4640817706de3b945db87e52cf63b6c767862d045e39fc75281570092320463e971d0be623a44739467119643b446a81a908e243c4b0485af01865bac27e82f70a36193408085b307ca049412c8289076908be75285750ec23b3c2d88c7f18f6030426c8ec51db617cc261958911d2239c47888cb11aa21e423a84710002120c242851b2d0e06a408885e119921ef43278ef682ef18b4776977f1dca2edc117817709fa11c489d88eb09963a9476d84c529ed132e7768c8118fa1ec476d89232a9105de1178eed2efe3b945db863d0c7e5db40608ec500ba055c0348ea51db63b3c3168ca9000600042f4855f009203346408c7f18f631f4265958911d2239c4789273119656cc46a887908e2120c242850509fe146c28f861d15ca0964129818908865a1c2c88203035217043c280c321ce22c40bb8027103a13ec09e915f078a27da572c0c315c908be73f8eed045e3b6c0ab80490c5a2edc76794d70ad211c21b7c51509721f94b7d975281970dbc065967a87070e7c1c1968097c72f8c0c58fb297c70634a274bd98abe179cb244bd3898a4ce25e2c28522da1b425d9d5990a012e8e2ba967a96e70b4c83a4b4580b63cca36bcbf317de1f4c5fb465d8cba010c24a465d80861a4c60746278cb6197431387bf09ae1b5a37dc6fb02f12c2e1878c5496130b5c4eb8301000244a2571d4e523d1283634d87f70cb10f661ec8b08872b16d43af91552dfa0e54ae44a0b8b464daa453c3d306a6472a3b5c76b1a4d22963ba87a68eb71ca43204759941a1f6c50547258556010c0428d29079e0982391c05f16150e5e1e491890df90dde2bb84d927c504de1dd872304760ddc45288a7072e207409b46fd8e2e1d5236cc10b082645a2232c7f91629041e0839385180d0dce08691bc820f1ca4601872d17b21cac5fc872718121d643ad8107168a35845f483ff07de10045e28be316e6108c0b384611a8a2e8c0f18bb308ca08ec39241078e5a2f643938c090dfa) (q (ReplayFast.packedGroup 6 0x29041a2846b08d245d451e87130fb228d4105831322be0fc2189c75b01ea45d451e8713068a1f6451a820b139e072452084b1094a1bdc39c87371afe28c42d68a3713c2162c23685b30a62184c51985b10a96044448080d91375082e3ad8a3d068a0724520820b14620d342d9853114660c4c37b87371afe28dc4f081110a9626ec1e486fd233a257c2d889311a0e1f02189c5b308d211ac8af8a2506c61d241b4929d0ec214c45198417147a1cfc5f484951472152c03489bb07920c4c51b86170dfa2c444b043138792552c116825913e6197c189829c869b1d6c1058a31147a0d1420b81c9148211ac2368a370e6e191c116825d04b227ec4f985510cbe281ca4086c9065a1baa105c46901f2167454642098d2e28dc2a38a3108da153c5174137942228ec00c8023137604dc51881010b0a03747d941378d2e28dc234872b0a8614641ed8a2f019a27ac036813681eb03d40b8c75b132d03d607a820d041103d62fa81c901ea0e942148423040a28b439683ef144503d607a85f507ae117a07ac20b03920d2c544844f0bea0f5c00c801f004605c43f887c7069a03d4432434d896212ac0e5971282e312cc62a834302e2082e1a281c906962a2425880250032007c011916b085e0c4447081c725d24f040ba834d041601f438d849514991c6e3c587891cba123c84345f58eb6265c1a289ad0fb2009400c801f00465b941a287d90bea05f4104c4b1004608240ba45f58bea08344c445f5804a006400f80232dc9148e211919287ff1cd435641c9839226bc1a287cd13590eee1e5842308c1081625984b1075e108c44941c98f560d1451f81c9040a0eec29f83690e350eee1a281c9040a14fc52e8a1d0a6615242a68a67149a271453b83bb2dc245dc4f88a7f00da11f42914205950e1f3c53641c98f560d1425884a5003212ac01181c9040a153c2a48543139214dc538917514be169453485d7144204042da810d01ba0eec4958fb1121217d497d42058d2e07244fa8a5083931a5c1d38a3f0f560d143e781c914d614fc38d854d0d2e286c2a4853f0032008c080853f14b2270c06e8a490a6629941028a7508fa3e7a102c019003e0a2c041916683930d143e78a3f07ae1eac25884a5003212ac01183ff0a9e15242a189c10a6e45d452b85a514c6175c50c810101ba3ee47d987ad0b8207243c392411f86278c4ec86df04090ffe1a287cf147e0ffc3bf88fd1a42295a47ec3a7147e1eac29f871b0a9a14fc2998a550032008c080869708d623f44f683532366296c23e8f9f137e47244e948fd942a009400c828b14f51dfe523853f14850ffe1a287cf147e11b41ff8a468e371d1c25984b10032008c2a6872d253a1dfc211955f19990ffe236871b068a15348ba8533137a284c52280dd07fe23f43c5961c87ff11b443383ff06e627fc0f18c50947f1eac3ad8345147e360e29f8a3b14621a5c2a48a3708da28ba683c4170d621b243618759147209d48dd4a8380d2527a32fc41704e609c451c865f0eb11d6e3ad89ae94f7099ca4249f5a2ea29ec012801908da297c39583db04ce27d2529ca5314fa11b4530475b9b061d6c68346978d2e2a0a683c3450fba45d41fb8a188eb7360c2a4853f1336341cb70899d08da269234bc6970eb5341e2a48019003e341ca4f4cff878211ac36c8cff04e2269c8d9898c9b070d143ed89ac94570fac5154d7f886a5c92683c54d010529de53b846d14b92a3639c8518937f341c50a80d7137d28fe5468a41147e1f3c51a4d7d8e662dca537ca6f24d135d63a4876f074e4a726b0c3a7147534be53080df14451d6e235875a95171f7c5424a6f951629cc3ea8a6e95171f7c3eb8a8a9a5310cc364949499bb564c13246498e6e1922666c0fd0709323625984ab18fb1094a744c55804a4ba2628c35108c5150600c802301f61504081434b86a212cc012834b05852fa62358be893eb27d453d9485144130c600c801f26ea15a232fc46b0cbd189631282370472286a604c273230d2a366048a8d0fae29c2604c7dd0fa229ca601c9f107a628ea541d6e115052ffe3ba88c497f3321c22f4be98d86195a5ecc39f226d29d62358a75236627ba5b9c7490ede4a724b9cc41234225ca5b5c6c922a11d663ac8a0693e727cc4fa4b1b892a152c03e4a8388d6009400c86af0e52191a540c54f00f928e651c8a8293e727ac3ed89f294732a043ed8a388b6728bc52787db14a1147e25984b107ae4b0c2304417950e2a143ed8a3a868b16cc77c83450a3e2dcc8084345865a0b045b58b1b2132105c1a2851f0966129423584ab216e40447358dd321b24cec355926d21912dae20b914d1636426428f90d900b61b7c22490da9637105c5b58b1b229a2cd25bfc1b128512dae2d98ef920ea0b5c1a2898e882f42642d9851f094a12ac85b805117d22f646468b7f018236d45b5841719861baca704b7fa16e16cc5ec8be9068a12cc0128e8500b22dfc7758bf92b112dfe2d98bd916fe5dfc74c4b7f8b662f6485b8e85091a2fa402c93cf1de6147c26184b109562dfc77585ff17f7598c473839297f3239c876935096e72dcc5b54bd997d206145ec4be98b66147c7548be903163dec0c8977f20052fa62d9851f1d522f6604495ad216d2dae83a83450a3e118c5b54b7f9d524a0c77048b18032007c25595a48a6b12c425585349113) (ReplayFast.packedGroup 6 0x2042a2899c840b01ec00c801f0ad201f40408545133a26bc03d8019003e15a403e814d040a01941de858504a90ef603d85690032007c03e80810a96268a12ac07b0ad2006400f807d0102041c0ae854509621294a2d82371ffa496c8334205935e01ec00c801f0ad201f4040816102ba153c2a281070a9626ac1d382370e760954102845c84db01ec136425588d611a4405915f04a90dfe247837e876f18dc83842b18b6216d4059899e84bb0974158437f891a38ca1a7c03728e90d262dc898a850b12cc00c801f0956008c1428cf30da10ac6235864884ab15b44fb407b935601ec4d74171874258f207ac3bd1142528a059c469024214a203fc71f0e26287a03dc0f50f96009400c801f004602cc3d5817100fe01ec0f186111016150c29b96e5133a267c2da8585072a246c2fc407b80fe01ec0b880b30f5603d425884a5004a006400f84ab0046095440596e5016a150c29b85a5133a267c2eb85850b6a3fea12ac0b302e2265c20a807f00f6261c24a806901ea1f2c11b84b3094a2004298853d135a267c4ce87132e1613a44af80cd01ba1d7c4c9955d29665bdc35886ad0dcd01fe059846b23660e9c03f41f7885620fa03fc7ab0966006400f84ab134e266c2b4807f03ee09541ec86db13221adc18c4255934e1eac234898b0a6a04644cf847d0b8242320fbc74d133e11f46bc417181661d8c3d580f50f9611ac8d983a70962009400c801f0956008c1e98803100a07dc2b4807f134e26b4b7287130ea2257c3af86fd02e2262c4c88b9f07b2267c2eb85b51b7107de07a880510060f4c05987630f9611ac8d983a7046e009400c801f0046125403d8069134e26b4b72898707921d5c4af89690ebe207437e8171131626442138b9f133e2ba40f1845c82e31adcab640f184f25d92059c0f5069e03d411b80b313621fcc05a807b132e266c22191b6816b009400c801f004607da03dc07b092902ce05989b101ea1fbc3f980b5092a01ec03480250032007c01189ad132e5b944c383c30eae0fec1fb8969131e264c40e8255079a0dfc0668138816b0d2411b8019003e15a403f899b132e26448db833107fa0fdc4c789891326095407840b3816626c4255801f016a0e9c3a488b10ad102ce11b86570956007c05a8279016603d401280190046189424a806913621fbc3f986c902e2155437383ff107e0ac41db872b0e6a07de4cb96e503ee261a39ac73514660fac513473595d226ec1f589b88e5703d43e5886712d65c245158a3c87ff12cc252846b08d2457c15d83fe8caf03d41a7c7f5136105c60b88469024214a430297c2846f08dc4d58343896600941a74237846e09b61a189ac846f26bc11b80f5131a0cb43a7871308ae2024367826c88af2634196846b0dc2195c2b489a700d2302211bc343046e26b21a1c019003e15a45408080846f03d422b87cb131a0cb4389970d12ce223411b8343132209c4136d18700d215a211bc98d004a00644c78237001243ec132826d04e645b44d34237845a08dc11c89932f2e2692367c46b04e209cc4c886cf134d15b61fb83eb141d15462b6855083a700e40e947299556372a102c42904091c6e0189628872b1f3c1ca47178e2e5872383c3c72e111c063a487008e0700dc23a46fd8f9e2a6232fc3c90df9189613c94c68c430114bbd44658e4e11922fac4291f4103d63c080f486930d246944497892e52f22e8c48f1035029e01580a68b9b00c4b1745b3853222a22cec4cf237d01ae000806a8b17198c9ab4567894e18822a8c7071b31074e16c81d28a3f19fc82544618306328a20bc02d2ebd0fc626388908777078c619434d85c21c0a1a5c4d10acd0c6674390b486270624a6742679baa5a3a0e4cd6f063104de6999312820f26bc07ac345020e03d40128019003e008c4d687d92dc903d6133854b04ce26ac09b80f50032007c0e488a7062507260e489b084cf041c1338a85026e07241338a89085203d43ad8713149a0d2c196846108d60f5460189c52ade09c41398a090d9e29fa133c267069704dc07a846284cf0d2c09b4107820e14fc09b83d70e8e03d40e4851f08c20e94214929d0e521524529420b8c4a27bc4f4823d13cd08264d2899b08da2672083c0f5026e0f5c0e4810704162a22083c13701ea07241a284b1094a006425580230412099c1b8834d14e6041c2a78543139614dc2d28a61020203742eb85851ee617bc7d8434d914e266c00c801f0a9e0c4e03e849484cf04dc1eb8267039245d45114209826e0f5c245820904ce1a5c1d38747026e03d40e484b30962294c511872b0776224a133c13701ea082a104c48b026e0f5c07a86970392082427e8a53041710a42304209826e03d40e48b1506e2122c34b83d7004a00643958a532396229c1a8826713da18948e8413783921d6c23584691482082c508831314761a5c51b813708da28c4395915f119d04de3ad8313068a0d3451a8a3b041226ec1058a110962129400c8023145e150c51885a50202161406e81370bee3e921a6c3130eb6360a189c75b041628440e48a41062645ac46743138eb60d1451e87d9146a082c50883bd06c2072452085b10b9a174451989e1119e04443ad8a3d0e7e0d1420b81c9148211ac234877b22be10bc69686b10d861d6451c841d04ea21ec1cc8937120e46ec4958a370e6a28c2105c1c90eb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c43a68747133e07f44d6409d80fe019425884a51312169c39880b3068a03dc04dc06500fe1e4c3cc846b08d20da438783a318c2026c28a95d2813712c42529781233d01fe0328019094a01fc04e809b00f612c40128469003e12ac01189972dca26ac34d8a0d232226b43e587e90e7e02d44c9810706c2528c3ba81670576257c6ad898b0bba26448aa899d2e2233fc4cf89870a72255a05ac07f135601942528019013602748c887e9136201ec4cb8a0d135a1f2c34d80250046007cb7287332f0203e43d38987133a1d8407a970a80ff019403f80b50e4e02cc1a287f7135502d601280230032007cb72807b132e0cb4032846b135a1f7c1a280b513260da43998b73101e1b8c32089a506861c5422b40b580f6265c4d683c30fbe528c4b5881f089a0fa44c5899502ce0fd44c4407f935602d41a2807f01ae01943fb87e9075e053411e807b00ca12c423484ab020e059c10c85dd01e604644d689b11316267411b899e820f009400c801f00465b944d689b1132a041c4c9877d294508f603d80652f022f1c10c825902ce009400c801f00465b944d689b1132a041c4d287150f9108de1e181fc829b30c403f40f981f208da07ac41512be1d7c08387b2816b01ec05a8997029a268a05ac0650e4e02ca03fc0f500fe02ce14e89a280ff0d1403f806513561fdc4d6407f81ea035c03d80650e9e08f41a280b519d62dcc40781a706a201fc0668a03146a29cc34d83c3082a22943d382f514521d8411683df116e228c4b187192976286412e8a6a80ff03d411e8345016a33ac0328351131e035c0d380f5047a0d1405a8ceb00f61d3c0328b73101e01fc258869b114a1e9c9ed8761016622d44ca840f07bd02ce1e1897712c257ec1a98a2d082a1ecc2d885b50166289a1a9c97707d20d4c083876c86a7288c07c8a6080ff01945b9834500f612c4520835113f61a6c45287a727b628943b0841b07be22d44bb876d0b6202cc03f435186a2337c74e8c7905be3f721a8c2d318ba31e41a4c2d5201908f63a7807b00ca29bc1a88b730fbe358205ac06501ae01ec05a97811346265c0f789931316059c1f4899481eb019439380f5135a268c1a2807b0fbe265a07ac0d701ea0194105c733132503d603281a70e4e26b406680650f2e1f2c397871100f603d411682f5041628141f98a36841708f44c740d780f6019400c802301ae02d410d83490f96082c38887310e5e1c9c39993fd0f2e33d44d989d313b627744e680dd1eee18dc07a420b80f6035c05a821b19d6019425884ab16e6268c4d8820b020e489c67b420b88d611a4105870e8693268c1a2807b01ae086c05a80650032008c1d787df077a03f413687d719d601941a48b73070a277c5308d2f06a50ef61a280650e620a721d7c07b132d0d4e2c38f7286a301ec0328a6f16e60e9c536434980f601945458d7514dd0a7603d899700ca1f5c4d582859aea26c20a6c7df1359035e03d84b10046205c9e889971312035c07bc3f51325035e01280230032007cb728065096211ac23484ab01ee1ccc4ce8b730e1e161c4d89227020e36aa03fca330b6a290203dc0d700ca01ec1e58c87029a117a03dc07b00ca01fc4ce8731050a035c00c8025003e008c1a4859b2dca0a741a8839d17f10a7601280230032007c032807f133a0a14398807b0692166cb72857d1326078c3e587ed1362041c403829c86a3019403f899d0e62035c1a2845f07360f5c5b989ad0fa626c21a4c01908d2008c8d2851880f7019403f899d0e620a1406b846b08d2082c17f870f073601ea17fc3a3075e117206bc065029a035a105c4b10046385206bc32d00ca0b041a4873116e626c41de84ab13560d4c1a8832d058201941a4873116e60bfc1a28019050a11ac012846900461f4c4d687470d2e151c29686af0e1e2bacb83820b01f6261c08389931312035c7c243bd93460bfe17f828500ca009400c846906a20d4c1a4859b0e6214642a0879f2e0d0bfe03f806508d2007c52e859b0e62146429e91b9293e2932079c0f305fd0e563fe8c50869301fc4ce42ff8e6208da142c28513550ac62478e4e853b01941a294a30ff226b2142c06500fe1ff44ce8a0b2dd2168c3ba8993232226541f6898e846f11a42d18518840b4554495407f80fe019410285f5046e26aa136c727135908de35880650ede1d242358469074e1b0c38789a70e5e1c9c39989a5135a264c12b82ff2ac108164d889ab00ca11ac102872f10e1081627e8205046e268c03f828b0032007c58d820884ab1a5c2a48208846f0d1403287d308ca26b2102c065029b1ff44d5410785620d2203fc98d00fe26ac03283530ffa1baa03fc98d00ca11ac03f91b30ffa25ca03fc98d050a323403f83d315ce019203fc4b308d612ac1a98347104901ee1d2845c80cb01ec4c6807b0ad2006400f808100fa15144ce807b0ad2006400f807d0102152c2a7810700ca202c102862d0a8a12c4252945b135e1f2c24580690e3a09b41e383bd0ea616144b3888d0d9e0a748519085007a5e22032c07b0032007c2b4807d010214e40a6816102ba153c2a589af020e1f2c4d582370fea019403f825504da0f1c3a9895f07fe0f2450b839514450ffe5318a7312fa55ac4f143c988020fbc1e48a2713aa108c69c43c9a2aa5c441ca89e5145a059c4ef425580f6006400f856900fa) (q (ReplayFast.packedGroup 6 0x3c5a274c0e90016441a265c8e911ce232c876898327263de2242cd25090a3f8a258c66d096112ce1b58fe31e2a3ffc24680592aae5554b608fca89631b742ce44ab803245441129791063e578c5868b54894b350416a8b2c892f3c6c8098059091a555c4479555092e23a417b8c651159125e2658fd2890b3c54800898329fa0e4a23ec55f0bca16421b5c07104af4e746da40719c323f9c261849106d600bc03882571d4a0b746a74457ae724012200c02f00a6239c1a2836791ce100446a87432ea901c6806825706d63f9c0388ea50922115c78b407180e20d9c807846ba55a0a04270446991ae2e6446d4457a34e113641b8cfa87e3135c2b585ff2cc5095e1b58fe707e2130c248825709c90fc61f88f16873300bc47488e711d6232c8ca847508e601cc1198c4684af022c01780530986124447488e711d6232c87688d5068a465487894c32eaa55d40398275083a04443a18297073222cc483893b04ae1acc43e84f10b7a148212bc25708e9109e2db95748837022c01784c30922239c87688d521e2530cbaa95752d360c0c359830502220a5ca3d9130882b022c26188e911ce23ac46590ed11aa46548789755092e1acc43e440f86ce403a200c08b005e014c261849111d2239c47590ed11aa465487894c32eaa55d40398275083a044414b8853116621ac49d86530c3a56cc0dd43ff90ba5c821fac9d110b90fc6990807085374b5413a84912d3607cc1e2829a87870f0c0dd436b86d601c47f380091d4a0fb64b6836716910fa63dc8bc487c751a468543c98ad60f8c26b922686d70dac7f343c7896a5a0a1b5c00900620daa1e1c86b120614821ded4d720090ee626184912ede368444792d52d36185c39088eb04e6465447983c50e3501c67ed8fe700e20ef4b9683b8877b12440189243010e013cb4d88e71ce243b44c187b687730ee4027888f11ce43b44c18f168773130c24880312ede5a6c316828b190a0ef2038c0711fb50e961a58d5080e301c4b968fe687370bac9bb40719fb63f9c1d280710012011c17996d082a35dbc6d087210e7901c67f3839b00e23f6c806808711d220dc0a88ea480e33f9c1cd8070875f40346a0900e80e3130c2488071005e5cb47ee86372edd01c60388fda86d7130c248836b2d3501c61d783b900621ac402984c309225a6c04392d5053223a447388eb119623548ca957500e204341e0d10b2edd0ef6248804f0f6e3c3a1dcc03109225a6c043828b11d2239c46590ed07723214316847487733f4c02789831e1d0ebe26184911ffe3f5c01892252d365dbc0ee8fca87373f6c7f3839b074b00c42618491164e3a921cdcfe707360e94261802f0922223cb4d8c0511d60a5427e8507232a3db438d83ad824e18821d2c02f2e563f5a1cdc67f1fce3ff41bfc03109861244447969b2ede368496a88e711d61c84283861711aa465431d95750e3624bc08683c525f508162618491111e5dbc6d092d511ce23ac390861704e623548ca863b0e7a32bc38d8929021a08121b9c19125bd0dae1458d132edd0d9e2248fe686a7064cb8a43518ce60b221a2c36506ce204a1a1c27d22d90c1e16995ea83cf2b7c0f781eb03ce2cc2158c1a52a4e15c40bac019018601140ba937f03c20af49b140eb8fa21f5459140e586fe41442498e30800b03ac00280e4853b53f4a6c4285a9de0fc208bc117060d09b65ec976484bb0064219827e84b30064929933f0f8909561e086d912a508f624890fe846f02242bf936084470ba4356420b860236a44c142098cc62cb434441fd89862fea0a6c18716fd04662f29466820f130c40c88d9090903e684a900d1ec643349f990b281ef00c449040f580623682079c2790da9037e1d083ac81bb0e941cd82c1065a117206bc2231dbe02fc76440b5821a0e5a059c0b3091a124c72140b3856241e204ed08d219e43348358f5b1dda0b5c04dc30100ff00dca02407b80b2019616b93ee804b3f9c2468ff28047008c247848d1ca5008e723849320f9007ea64913d2ce900664d58023003e009400c899d13560e9c032873116e60ebc0118ac30689009629f8254803313f400c801f004a153403d8208804b006400f80250a6601fc03d84fd075e008c1a289a514a611b43ea8a4e80ff008c00f806508d21dbc8d7407b875e008c1a28ab9135601943978284804b006427e89ab0046007c12a855680330ebc00f85490a62152c00c83c10786271a00cc0650032009439789a4804b0ebc4d58023068a019423580250faa21c453c402593560e9c0328b7300f629f200cc3af1356007c032807f0032037c06e89b31abe0fcc4da401980fe033431689ab003e019401280190136287c4e3873301b227746af8c61070e0f34132409b875e008c1a287d5013a008c1a283af0faa026a04ec9ab074e01944db8d7d1395026e011801f00ca03644d8898913261dbc2d088c480ff26ac1d3806500fe26b404d820b16e5026e0118345075e1f544d8407f935a1c841d789ab00460d1400f80650eaa25844b49199103a0fcc22383f500fe27546af8a0080ff26ac01180650e2e0dcc2be9191136901ee4d5806508d621c2011c01f00ca1fec4d5401f80f6265c0128019003e008cb72807f00ca0a743ef826c80ff01fc032809d0b4626742358469068a1e643c9809b13260ee41f4899506d6059c8af870f1316) (ReplayFast.packedGroup 6 0x379401780530922317c475919500e60a3c47388d52eaa193487685f3207a04b409a8c7b18fe130c39687551dee46ec956893b1cfe599c459475598f631fc22484151cfd1cb62469589007a496211dc00900e217cc028848d2506562401e849511d2239c47588cb232a11d423984fd0476155e5c18e08847718b446a84bd05e2130c029903d00e655d40938239047608cc28d89fd1772204c2ab872d01761d1c8ba86e327d51d4e07e87532b463b923a9c0fd0ea63b92315c4d70c5619823a9c071091a4c847aa80091cb61d4602c874fa79e1d36447873b8062014c24684c311d2239c47588cb11aa4654b2c84752aea5d5ca0d8639161d1c7e25e86732221198626b95b5221209621c8cc5f29ea08f20a0c2cd06ea1e2c20640fd898601c424686610d621c7c004803d273a3b1477292830be6562474988e911ce055c46588dd08ea11cc0a08e7f00ba03f48fa83911dd903f627e92731d26010477286dd1df247d477680c301fa05f496b471f891a1c7c76280091bca0acc24a829515751c7e0388b8300121c7c94195891c123e547ef88ea8e3f002401e8e5b29225a6a1e7c62124960f3cb8246618cc200f400446618cc201c438f9283273a3a4c330939d1d8a19840ab804100e2002438f848d2b1223a4465847508e64e7427f84fd0c6218e4478887911de47cc45d85f318fe31ec061810101fa0dc40be82cd08865a1cb6196d3081a1014101810b052609c43c2966c8e6b4e7477b4141ab12239c46a90ed091a01649e78c3f21e216bc0a096088e3f19849ce8ee48de70b34221818106ea5b0cb69920d080a080c206829304e210743b494ae8cc31984018803d007637fc5c18dda8cc301c438f848d2b1223a4465847308ea4a0c00487351c1213fc2828de50c625624478887911de253c8f988e911764a0c2618e390e760bac02284bd0c5a17cc8f5817d059a110cb6196872c2a080c149823b02161e043c2813d080a1ab443383630cc21ae4379473b8be6313c625818908865b0cb69968704060a4c14689d10216217409e4735891a01c4ac488e9119611d447591952d364404762848d00e208e431685f3097a19cc17586a90d5a1bac3fd8495178116463c285908e573f644564723859a110c0c097b08e3f1c7c44788eb232a1c8c47791f311d222ec24687350e561cec71a8e0508865b4c0c0837505ee10141ee82eb04911cee029910128363e4239ac88f11d646545c187228e5738947c1812f0e351c8e7608eb12202378a38fc2cb111e23ac8ca848d09865dbc3918e250e3e014ca0d8f828e4708e4b4d82cd1c691c7e75880a1897a01140cc80a08e3b0894ad495cb2fb22f2a38cc4d70bf101c60388fe68723157c1c843c7878e47e238bcab1217a2a821e1c66300b2022c261960f2aaa307c47488e7060a343c87688d50ac2530c2418111078509460d482f72669006600c82508e27006439146fd8032316a2cbc0190b2d1b6600c936284ff006413f41138032044a08ec01902391b3e00c87a08d8b00645be4277803209da13dc01904f51b0e00c94f28d83006488946978032508232bc0191045173e00c85ce8b3f00642cf425f8032097a324c01924d5190600c94188c5700643b84625803255422fcc0192919174e00c9444896f0064882443580324452192c0190d81096600c84b68497006412540278032009a0b7c0190cda017426d9113064a420c0b7925105021b5436d86dd086a174c12c45f5869a0d522ebcd1120050fb61f682cb231d0fb6348834991d2223a038c07106920fb42eb45dd91961c0a2ebc037091a130c5938fda8b83006402e822505d24544bc8859e8ad35a2487a40718ad20d2424693ff00e116e600c8c928b3b4f7c2f888e7103115b624693fe86930d247524569869215a47e3854f1d3515a62b4918f1d4915a616c82cd1d39153e169918e8a5b0b8c12d4471ab3211c21ded7d926890d261a4968d00e10d267f380710a5a0d242a7856d091a15a41719563295a096c25184a70b3a16e41de97448b7312347b594f11f991676246853316f249d22b4c48d007e1b142b4459b8dc243a22b6c03f0d8a3ffc29995631f95153e03883490a5a3f9c01f86c50a9e00fc362856d091a016426482e3295a096c254859d0b362544991459d894e128c24697450c8a535c5bc90088b3714947b5457f85da096a2b6c48d0ad30b8cba194ad04b605f425184a71eee141c9c98bdb16f2401a2a7c05920023ffc24686452aaa3f2c259c2f706d718aca5643499fce3f6c1b5854f0a5a01c41a484b286d7153c1b58fda8a9f4e74038454d8a0e36822a5c3012aa9151e2f58c532466139a29fd29b05ee14fc8784545a78a239a2a0c9830a7f53f44474533891a5f3a265c03d2edd05060a082f922f246ea24bc50724e6232c45685930a021984a6a4349891a0d22242c8e721da5ca21a4c4c90d62139447390ed21e20bdc94d84c909ca239c87694c311aa582408885af0e8643c417c841d11d2232c8e69273069212143c792450d1e12743328667237624cc49c886f0376179428e858d0e422154ba28cd4890b3f449c98c050a663dda1b5c36b090a14fc24b8ce11fd612947f4449786d614fc0458d25091a223c47384cb21da0664a618983092e06a4a60453f9a4a3c4478d8f19072614e69718d408a6b51cc074453389fa055c310452d86d6))) (q (ReplayFast.packedGroup 6 0x3f426180710ac219843ad8ef7077607923adc0fd0ac23b92330c0fd0d1a01c407e85611dca0144330873ba50632046f286f38b823a4a346c5b1045a08122b0c5610c3319fc30c45e18cfe1cb486345618b6208b41028503a27e19821c9c4db0c9103f603880fd0bc2043c39d839287930cb43aa439380a23bd400484b90726178c2fb85ed1df23bb436e83c8872712e4358875b0ee239fa087c5e1021e12341c9864500110e4e2998eb8821f0e4c2f080fd021e01c2237d75d1d2d043e77a8059091a4f3c77684b9091a016426180510ad6002477b8541099618b46408ec50bfe367477c85f72566041c60288ef11ce13f447190ed0b4a43c43c086b7021d0e4e2f08e7f01fa17840048799072611bc0608ec488df00f42f080fd0afa01c423784491d8637742f6868d0ac10e4e246807101fa17843cc800909861e7c1c988e911de23c460284cb117647cc43c87210c6231fc63d8eed0bda5dfc74985030de51e862fb85ed1de51e7e261839311d646548808de488df37a477885ed08dd1e6673f86571de91dfe3968efa8bc303f41cd85e08cbf19b49ca439b8e7601c41cd865e8efb0604bd9439b8d620e6c3be874f0eb51df602c848d279e41142b584d70e4717fc0fe439b80b212349e786b10b7200243ad85f70736434232fc0710012197c3bf87230976568c3be477f8efe1e4e0278f628eff12ecb46877d9bf21dc62b886c08edb19e4312465f8afa1ac432f846e840b00c4102969a8ebf150433184c3091a583c477894f0d72191401897610ea51d4616d837503022d5a2f0c5e10e7714cc00445e181fa1cec2f0807121ae12ec3af876d295a15f43a8848d00b24f3c73185ff091a130c602876f89fa54b23b6c5e121ae15048384751891a1d423afc541091a01649e784bb208a407c7f28f890ebe52b4715475f807615041dc474f891a130c602888f09964b34473473b81fa17843a7807100120164261848d279e1cecad18c051cc219ae27e866a8e7712340388059279e0024261873b0a82301427e866b0e9a38da39dc2eb0e7639a23adc48d00b24f3c01e94671032041c0d588e911ce232c87688d508e611d487896090c621d5e13a892b22f2194a3a7c5e100e2002424880590afa1d3a11ac79b10ee08d2396c449009d17862f087228cc336d433047238c323d8a330c757009d132e261848d099518d6221844720e9178600482eb0ce612ec261848d007a18d43cd85e10d5918d601e80710c6a1cb433085f70bda4e747324661807a123417595270ce612ec40c88e911de23c445d88cb23e6238c43c847308ea18b431c86310d5a1e043a686610e461d6c9908df88eb741d471b87ad021d1c8e3ad83090e46383a3adce071cca111c1ba8181059a1032330cdfd264219823a6c2eb0e7712eca6e46619c7a383428186608e5b1234261902b0cd717fca96463585d6549c3968635264219ac990803d207a04bc784472d8afa16c43a646f1883234aa346c069091a182c2618819207a23a4473812711962354b2c957509fa40d2335c5f70bda3d82330cc4f18961bca31ac57d0c6a158432fc4c30bda1cec1c94561805e1244261903d103204bc47488ef11ce23ac39d88cb11c623548ca8ca92cb255d411e86392c3a41d48cc84470f5a25842b0463588de17dc2f690d488df00bc0298491098640f40838819025e23a447388eb0e76232c46a919519525964aba80730c7211ba2fcc79d1a19127e0298491098600c440c8107207a23a4473812f11962354b2c847509061c84a2640fd80e203f424f85f884731e1c11c945483cb1d9476240fd81fa079477245f981fa079477a45618cbe1f8a24fc4c30ac107960f2849f098601c42b0c00905b61e3c2f996b911d249cc8e68c4283cb079424f80710ac2130cb5c88e721da5a9c87888d500b24efc04585f3091a1cb401e81072f6a582431883450e8609d44958cc9120a158c49b866b29f5158602c85f3091a4a0ca3393cf03521d7a0f2c1e51b6a3d8a278cdb51ed1127e004853321890e4626b85f90cc10dbe00792a283cb01c4004836f0722079424f8e66872301c400484c30722399c6fc93210eca38e224fd3b30e590e46038849100a6317c1c8802f11d2239c47591cd11aa4654baa807309e21d6c93985f305b61e3c0c486f10d1a127c2b185610c6a0d1466d44f19ec64c84838436f801201c48628e5b06de3d54278808686df396c004802f06de4c848334763a766119c24a8afc8ec3137412c41e598be239c87690f111aa5d5413a87430922130caba88eb232a23a493994f9035606bc02c93cf011617cc017958b283e0d1414b81e5288d1d7e7c4952120891d6e16d8d3a8de31e3c92f44818e861d1424044f1892201649e7802f0116130c47388eb21da23541a2919521e25a9cb3397552aea562c3a18275052e22cc49d89090a421bc42788e130ca51d6609794ec8eaf11247364755891a014c018903d2eaa01cc68c84748ea70164b0788e72aaa43b414d94c28cd719ac3294591acb211d411e92cd10510a1e027848d1c4a40644368f22826b013c7ab8cd71e5d03f607e8753026a568c00480c11cfe016463d8c7f00e217cc261848d25065624396803d28ce0a1c9e78e9311d2239c31881a9035649cc46588d50aee11cc2419147199205f42b1859084770054a6d413580e21d4c07e823b0012) (q (ReplayFast.packedGroup 6 0x696108836b034a100483381e300b2022c1e1802f20e6583c47392d5068a0a1a1e1c3c320411006108836b20ce1ac40f1808b00121004525973920ea4c2c835436b842206943aa819502320dac3c7874f06ea063c38b436b82323df470f939329e2213c80d84a3094e2de2108c00919ae06960d2821106d6406408c868d1f210dae261858700621532108c1a50b2a078c05181190eb60dac82782111f891d6e0d281950eb516560d285950d6207923add411002e2cfc17b90f1108a46543ad4595834a1ac40f184c30f3241a42ca84e48f33069435884bd0d2e419c0f185952e7241aa108c059011608420d2c1a5097a046426184e511d2232c7e0939321890696261884f034a00ec6d085071cb512160f184848ee3013c79a4211873208423b1c5f300e11d6e8a280088eab14cc80c474f8a663df239dce0119ae37fa395d27726e91a3604580530b530e644474589892a2aea2c3c1191f2906967048119823212ec0d28587008a48fc08c4587a4fe1212281c03100a6130c043969b1b425dbc47388eb05321c8446a91952aea4e5caf644e3a5ee121604680fc882b065495743ad80625a6c14a837e853723249c942878e86106a108c5911031046604680450232122c07c819f293e053c6aa80988233084408c808d075a03e2108c2870422046404680f9218a419c0cf8cd70b520b9c0044211842204641438db5011a03e47b1819f05365d0c799429b99ae0a6a1d6c19f2e85084608c8287011a03e40cf821105374d040044211a6de12a4251814f033e0a6c10885e30be2086c394845b1ba508460a784c309c6519c47481a911960844ba28dc50e510a6e39d854119ae435c3a7819f0986138ca3388e703524f7c49f858904210a1e08c84bd26de023407c4119811a03e408c868d218a0a1c8268762850f046434690c51cb6078c066804f20ce12147aa8287218d04663468045053641343b180c323ee45249448f63219a06a408c429b83c61a34027829b1bf23ccc28183ac8537067c0f1868d092a130c045872b00620a6c3738b71111e5a7496a97612ede36842c182730e8613fc2c394fb0b1610542ca429b83c61d54004875b1aae354c14d475b8d62078c1d647558d62022c20088190b221cee29990708b2300c45c385908e57016471c8e670a82335caaa8e692d8200221f4c4d707d11a360468c7501f118660cf935a8b2b022c200837e8aff3cd46fd823d1e5115860278df08783335c6f743ad8986139447388d52aea4b54475919511d2232c01897572d36043414c83c085371ac4116829a850f1ac433f8cd7075a0a1a2abc57504b114fe4c1849f893e210a14dc03100a6124426184e52aaa5dbc6d0829b11ce4b34a3345038922583c475919511d2232c029808d01f2067c022885a896714e4b07449fa39a3502242c4910986583c47388d52aea23ac8ca88e911961d7c797803108e611d4bab969b0e425874086829911ed0dae248960f11ce23ac8769195130608f41bf8f5683cb00c496a969b052a178207cc07106d603f40f280f9176e562447390ed198639fc02c93cf21e23bb417b915102c50dae07e81e501f23b920b1c4bf0c8103e61b5807101f21214ac440f9aac603e202fc01d00be058c13040f980e20dac07c84c30eca4ae4799436b8a7e0daa1d6c0592d8255521b5d2b91ea903e6038836b075a17cc051913f091a4a0c07c946725623f021d6d0c5097a016424693cf0d2e42fa1b5d2b900e201441b580470d6208b47b18ca105e64a0c1d68f090956155a1d6d58911d6465447388d511d2232c24685f300a61d5401896592eaa11d4039850511f50dae7aa90c5097a0bcca6e822d097a1b041798e5b1b62127c2fb85ed2192159c85f41e581fa01c40f2850306d619fc73f8ee51dee0eb4941875f1d264e846f243ad8be6599447390ed09865a9c33188ef129e1ae404588e91a1e158c46a927300b24efc9188c63091a041cb04864f199216521b5c071075a022c25985f30ac248c4b3288e911ce343c876855d21e2530c17b81a90afe547c1b592831f2915fe2f9966511ce43b4a6181a9011623a4687855d2a3e4a0c3af8e088ac317cc02c8619091a4a0ca3393cf1f8606a492490ce89670164863848d0a821d7c8338e5b096655521d6c4c31eaa4a0cac48f0911d223ac4659195075a37e42bf87651e650eb602996592bda13f41d6450381fa0794281822d00e201442b080ab1dca3bdc5db8e7f24624fcc76282051b9e37922b0c22d1df6320c7738e81246201649418ec7277e3a5477782050092379c06182e1044a076cbc892ff004d140e281913f091a03e2281c0710d1a140c39590d70ac23d8c94192311f8215fc838472b80e2504c30c85572b46504c941872b246206647ca472ba8260664784455780e24a0c2ab4619a50606647e145618be637eca3392830352548470545038d1a3d5486290c71cb6568c2a0906683cb03f403881e50a0615842f986191dee599447492732cba3bb230cc0710ac203f428180510efe1cec07e850300e2158411684c300d2124462f88e911ce232c46a95750e8a3bdc102855f0a3a31ec24a86612cb22664390872a8ac303f477285038c32140a1e4c3c9009d140e2b080710a0644fc3964661806232a2281c50318be239c46a9755045a1786018849109865a6c13981508ac3178489f90c483cb) (ReplayFast.packedGroup 6 0x3a0a083c4b90cda1b7c18882e51a7a5c8c64793770e5e0a04115810683cb142c15f8628839712e428a84de82771844a81410d8c224c32083c311299618aca6640fd8dbe0c4417292e929960d6c140844f08b6449436984d70ef61f12068c1e50d1a03f4086800901a204ec0148ee518f6124419682c103c6130ca3b8e7f020e0d9c272410780520cb416094771cfe3b9463d8c7f0922078c10840d1821a0024017805309221a3407e81e303ca00a477680d11cfe04ec77297390bca157c47488eb020e232c8ca864d222e01cc77a81cb255a3bda09dc10d00d21254248868d01fa00a4004899900a604ec2d48e9283970a2c8e6802919020cb4160830f03963bd417284e1063a0d5400e84552d29072ea1781cb1342184477c40d1811600bc02984910986535c23a80d121da23541a2823921e2530cb269575103206dc0da874304ea16f447488eb115a4654359807323760a5c9c040d1892200bca6b84752cb21c8404580531052239cbab80732e720a5c11983490022042406884ef12b908e687688d5084e530a0e5c2390d050436004868d01fa0794014848d1bca06fc21f8eed0a663bd438b8ee5021a3bdc36f866d0962135c2ce8ef8821b00a46f287171dca181c0ae85331dea078c08681cb1df217c458941cb99020cb41608cf1039607444b89164821b130c014848d1bca06fc02c8c7b18fe1b8c4478c051df223bc47385070be2238c87688d528ce041c54990f12c121944086839704aa1adc3f14717805214cc77a8603097212342618c0509fa54ba21fc1e5005212340df803d0d1a03f4a6b911708e63bd427e843f09721834a9746c5a2923a4a346c00919f620dc1a446538e8a12222e8d3310da915ee270830f003a4be2265c37503160012234d0ed15f1079601481e51d8a002426586c508d1132e26581e50d1911a632984cb071e123498381e50986355c5a28e3908d255d428d857b20ce4e947ca85d12e724524835457b8af647c483546538ca61b1616c91c48ca7132c0f286530d1b01c45a19067091a130c1f6879b20ea0b6464a4653899607942468b4527f241ac2bd9067274a5ce47ca88e911965dd4b2a457b891a130c1f6879b20ea0b64a6944cb891a4c1c83881e583ca002221fcee527261b120f2c68d091a555c2bd802903ca3794166888f11ce235487688ef23e6123401e84cb0c621a3438b808b00b243c4a6185af2c120d1417c82fd0e86194c088893b087e22ca38bc68d0af600a477b93f51cfd1a36014857b2e5a3794014857b091a130c01e8da109fa03f43468ee50a0e1b16bb68e928d1b00a42bd848d2aae150434684c3007a368427e86b101fa39fc9fc8eed0d8a3be437585eb0c1a2c4a362c4b90f36183c805468d809e3a020a8c48d0986223c47390ed11aa43c42d782f902a1174e1678d4e8af7130c24680370af6353a2d3d5b32f55052e0af814b256d16562f981872f490ff61fe833a8b231e3c665920a8b0f00a477b457f839a215a2a6d1cd24e61e3c922818f1995149641a850389ae016487688d521fa530c17b81a90daa4ccc97e443f852610fc19f44e38bee32aa242d54f1076446c1b9441b83224b5a200c66d11fd0f0616780350be232aa1cdc03504a30b3c655423d80b243b446a90fd04a2530a09ac02b0922130cb4c80871a9e239c1978be4821f00a46f240f585ae353a014c135097600a4897810f01e904669aa948a821f04d404681a301f903d60149301026900a6246802900e210042424029847a00a48fb8f32805304d40ce80f525ee00a425d927f011a043a07ac135033a12ec93f8029011a03d4087813523ee106a07ac029011a03d48fb810e805304d40ce84bb24fe04d401492f7073500a609a802923ee0e6a014c0f5026a12ec2b8819d011a03f430685a709fa04d40ce84c3282200a46d040f5847a04d40ce85710976046404684e301ea13f42d3860d01f903d607a857f00764de207ac4c301ea0f02271cdeb2e5a3bfa20dc19d0ae20bac36291ed11c2137211ec23d026a10460ce84bb05d6027a11ec135033a12ec93f813509c604d425d819d24fe08f2200d7ad026908f602c808b0232100411e8411203e16a471d4411811a03f420885411cda312409a9203033a15c425d860d0b4e13f428685132b7e174ca6b8e628823023407e8135033a15c425d860d0b4e13f45c395be847b130c7c48e0b1f2e08f442085910821100604680fd03c6100409a819d0ae2130c27288e91196023407e84bb0c1a169c27e95be880304d42be81190e76140c3a743c3809e3d5a0b4c22522a220fc0b483e1004e0184195436b832a4da209ac08d01f204d4143c195268104d62468134834b157c2f292e72ced04d61b58287034a023407c91f7032a04d4a078f570c8a4d6c7ac4135811a03e48fb836b050e06941e18df510a204d21e1c1a5011a03e48fb82871e5e5cb41b5c287034a023479191f701f10a1e1b58287034a023407c81952e860654a0791f7023214cc6fd8f0b2726234c89d883311d65d5c40c9739024e178c2f882130436071c22d8f6086d7069408c808d098603e48fb85251dfd0a1e0d2808d01f247dc004828710a23d8c04680f923ee335c79942878012023407c91f7034a04647998f091bf24e4c98f823c834b02340d280f88423106cb0741a5834a01640ca82e3013e0264254801712a9)))) (q (q (ReplayFast.packedGroup 6 0x130c1bf87ff006e12ac1d2437f891a00b4068837f2426016a1bfc02d06fe043c2048df10876062c0c28e01124e01c21bfc37f09de10fc278802d014625b424880d1045a35346a591c5014e2a6c2ee44f1826a00b2277c37f014600b421f848d00b600b401b810f01a2130c71a80f51cba13868a882f705a6501221fc37f005a06443b9437f86fe00b42468b35087e43141bf848d005a016c90980d087b3085c1ec821a887f00b40c8843a86ff00b4261848d006e10ec21f837f01ea147c0c88f2e86ff10fc21d802d040a06441e14205805a0e3c102802d01a208b45a1837e887f10fc21d44ab81ea158221fc02d021e06442a78e34874b013c6fd420580a600b401b848d0112034411684c309ca3684bc592d511ce32f439087430bc2185c46a8205074a5892087c02d021e46d421f84ab021e19fc26fc04f1e6512ae016810f05ae463a23fc4b5047910fe087802d05be47120fec4c3091a07f21f6c2d71a4507f633f8037009e03d45a2410f805a15b4014c029021e41c42a087928053123421f848d01a200a408786b1005a583c47488cb05d219cc9eb862d0e0500a6246843b005a00dc0fe810f0d6203fc06880430052130c6a78da12f160b2c27e862d044a454441f83ed282a09921f6c05d008608942e0826904f64c9c2bc41fd83fa0fb221fd3ff00590fb621f810f0d6200b424683ed0f361bac0168037091a130c6a7978b059618b4a41443f88762f8c016443ba8fa00b2087c10f03fb15b401641c98a2a186a0dfc2ef0552010c0e49375074650020a8c48d037d043e01681fd021e47141699070821f00b43b980ff01a205446ac90730316043c7ca41fd83fa1e4c24680ff005a034425c83ed0f3610246ac8f3320e641d43d884db0d8219b403884630b2e166431a81852d6910262a7802c879319b425c84b7087507f60fe802d0ee605440c8906682a300b401b80d1045a054217dc2d3153907f607f81fd09e200b4068848d1eca431c6e693a50b823f0a0fec0ff0f2600b4068848d27ea32847aa93a5021e3c2207cc0ab1b9d00b61e4802d05f601649df80f901a200a45db8eed2aaa15ac2ff81fc8793138417d80a3087d07f60fe82f7199d0e5e112802685f7102426f82fb0cfe12ac01681e301a208b4014848d0e5a013c77883970bda0f24b8f42fb895600a401681e309be0bec2248ef685f712ac014802d03c61dfc24684ab01f200b4068802909de151429980cd0a2a055c2a8879b05f611fa2a8c06903c61e84375863508c62fac5f78be7168214c42a48bed016a2fca2a2c48d095603e40168029092a2c04375860b15f617b477645338986123407c84b9095600b4299879b0c161514ade84fd201515160148e928a67078c37586350a17118c57944ef81a200a405544e18956161a26fc4ab005a078c01484df0cfe3bdc3968e7e89bf00a425580f9005a078c0288e7f0bfe15ac3bf84d9097217e4913825927da15442869642895700a45db84df095600a40168059279e3bb21e4c8e911ce23ac46588d5232a0f2226fc029176e12ac26b84de89570344ab180291cfe12ac02744df81f215ac39144ab81f200b425580290b7201649df8eec89631b2c8a844ab81a200a49db8e7e8877012425c857103365d74360937f03c2089436c40f9805a078c07c43978892084212ac7410e8a170a043c2ef0dbe19b40e482a90dea1bfcada95010f4632e2016c08701a2558c016408780523b140388397005a021c12a888f11ce43b4a6181a9091a2354b04851b25fa00a4776848d111e239c46a96090e8a43b4a6181a90b5e23a402c955505f2022c01484c30a3a16f44568c7b0b165d7421d976e86b30d64447442789721b7432f439780523b940148ec504aa021c0148bb70986139447388d50b5e1934b04874511d2473402c955505f20bdc33f802d0cf2252c922902718f63bb428e858a84ab021c0148bb704aa3bd21acc8e721da43c417b915101a1095606884c30a8a1392043c0870cfe12c2043c0291dea00a40438e7e821f010c17484aa810f03449db802d80523bdc12a8071005200b408780871cfe2edc068810f00523bd43af8de505520164aaa82f705c24b141ac40878052130c0608de50922021c47488e711d6125446588d5232a5964aba92f32ead043e014804f084e3b12016c0d100520e5c19684df1cfe3bd4772802d021e33a406882a90052022c33185a71dda0164aaa82f705c245242fa402d8052022c33185a71dda31ec63f80d1045a12443a9802d0d89137e4a680d0872f00a42588059072e441c77a849f1dc912c60278409805239fa12ac2550b0d0d9e1959495073e4c2212ac25500e212c41b384088963095433f807101a208b4014840906fe3b92227c775107d10260878409087f0e5c213c0290a8239fa204c15d01a200a417782a9254a0eb60559276872f00a476243498ce2155a113c66f044d095612a807100523bdc1a48ee506cf01a424a860d00621244261960f1b42239c47584fd11aa4654aba92ef2ead0d2601480d10cfe484c1d68ec484ab01c408782550cfe03fc06080291d8a3204068805d018e010c0ae860d00fa223c14582a311de479c8f9885704320bdc995425580520954204810e84ab043c12a85e50cfe03fc068802919023bdcb3288e911962edc9c986f284ab00a47724239859a08fa108cde90182) (q (ReplayFast.packedGroup 6 0x162679f96cd106e23a42f284c52ece0a5441a90ed065a5cdc03882b32132184455e458781fa03ec76780fb0b12161c796905320aa03948ea93a500e245247c64589871e03ec2c38e311e5a414c69f81b68b0f26a402d4579a2c65c820dbc493005e013404585e52e724a2c47488eb073206d40db88cb232a596423a958b09fe0a5c1478233104115b65d495a681fb4fd407e4567899206c42f685c48aaf010421d45518a225bc229ac189007a0dd4bb185070a6912de2fb85ed212503f607e849b81f641ea07ec0fb1e7e002407d80fd0aae154482b803f282205f4175807109365b44842449b88860b3426482eb097a19b425b82f709360f74b5c88e911762e0c20283751f3d15462ab80fd01f63cfc82b800900e23b3c01a82cf2d9a110c0c2855109c620ec17b909924f2100484681b10bda07fa2b0c44329a1155e36f831105ca532c9e082810456449436984d719724e0c8b587970c8d154601a96cd09c620d484c90ed2b8a06a40d89685211912de2f984b7211a06c4b43943b2b8903f69ce80fc8a9f0b4c9ea4545a14642dc9ea90aa8a83141c5d9453385b20b4c78e452b83225e9228fc2d905a64062213c2d905a6405207ec0fb20f603f407d8ecf001203ec306803705b23cfc2139099195617ac265c5b92119109e33686dd0f3615c426541f586ea062c21340fd81f641ec07d80fd1d9e002407d8f3f210a415c07d83c121325b3441d911b03ea3e7c985976d211a13f428f41f58a0e07d4985908c8a4345b4369451f8bca157c0c8858e877b03ec767405f8552010c02f947f254907062f3855f2385055606181550086084cbb981c1077913c633684d70ace0962064d2ff0192009a277c1970ae213845b3448789164d1a23bc50706ea109e3c880e8879312f41758195013d05be0c784450f164a3cacb814081f705bc19682c1020e03ea1d2c5071e050a6e2f7946a82df0e9489f848701f605bc14d83c9074905be0b7802d05363a8476c8ebf01f63a3425c85710d8239e402c94330362210c42388cb24f2109c316803b176e11dc27e953d09dd109e21384ef8efa3b8214dc16f005a31bc63883a50cda03ec25c860d0ae2065c12c93ad05350e961d280fa89c312e41c387390f3a16b2255c19d0972027a1d2c16f005a12ac3a683a489234bdc76d4409806e13ba14dc66d05d2454436586a882df05bc2488409053603ec1bf82d32bd620d487694c30352065c9ec44cb89721a9432185a482df0a6c07d84b902dd12462708037081200b4004849109960b4c78984efa6da5012265c4cb0922102401682d311123d2a265c49101f61024270802d006e12e416986971e92501417b84ca89231244270c4e108120b3c14d80fb097200b47f9888902de3d2a270c02d2156121e2dc80fa853700b414d905e86d3527c2c4429b853600b49d48e50853700b414d8e23092a527c17482d315910a6e07d802d053600247f9861f07923ea214dc4e101f61ac430683690922125424786b115f60a6cb02848f005a20d441c913b2caa1c0c9668f4a86d3183424780530cfe033428a94512476054c8ef879d06d2574c169856f2bd62ad489095b90c2a20d4148872111aa1cf431d90e5090d13862be80fa8997454481844c38186064c9f441d183a224b2238c2f7167e005ca0842c98bce3b8207dc02d01f6428a14dc02d1f5103ee16480a301f611c41c48471053603ec164802d1b2e4ffc24584c304ce3fca261c0370dbe0164267866d005a061cad39429106a06c487690ab21e2135c17b86d505024f92238c29b005a2e0c76d4389a93e016a14dc29b01f60b2402c802d1f5255ec2838835107643b488d90f105ee0e2407e8ff28713063457190ab0802339485b429b81f61b7c164866d005a130ca4f8fa91db6141c14d82f109ae0e2465c940f215618b43c0817d0abe11c2261c02d2b463b6a07dc0fb081300b482f42c981f600b482f846b1e9503ee20480590d6200b426183a5214600dc2708009059e5b349d49405107a20d441c8e5105ee0bf417c8885117e43b446a92d32276530c0d484ef09160b2407d8fa88593064472882cf006e36546c883750a0e132c07481270216003c164823f03c60a4c9fd40fb83220024167815705925db407d933709fa4072164c1910cda3fcc9d193ef059242ac1ee84012d2242da277c059005a4e9438196552c1216bc7d491bb09fa13fc0888939120e14849f7976d1fe5138601b84e081f70104061819327d203ec1e58214898744fc196802d273a12ae24a949f05660ee455d44098cfe10240168f4b005a4fd472893a909234edc004443fa2d620fa21dc0c3004d0a6e9ef829a88130dfc204802d21650ee61dc8e50883b18d42958fd488130b141d243b9a77a417a1d2c02d1db50dfe0168f4a840b0eac8b691a283fb12f4a6e4135a23a164208bc2df29c5043e0c88e0481a319c448f402d821e0344016875f022d00b601680d1236a07f2068c10f040a00b401580d1045a04d41dc4205821e0814196802d0056034411683b886b325340384205821e00b4aa388372bd60d64102810e86b30b4c3b8427585a64932087c37f06b200b48e280a312da0164246810f022e152c16f8e3a822f00b401b848d01a208b4261888f1b425e2c473872121da235487894c30b5e107413a873d237603d408b435986b20dfe016848d021e) (ReplayFast.packedGroup 6 0x74684c905702e3111457941138c7e113c3d140f39ad635c46738c6d006e32a2064c61301fa2ff2062c0ff1acd0206050866d018a135c0b880a10cda0204111832501030284064824f01e60204062858f0d3a118c25384d70142181c91481d1062a5174b8997d8819302840798081018a17e435187490f7e1ef4b3d80c90bba032402182530796044c9a2424f8dbe0bbc35340f3814203ccaef80c5293e020426b80fb0cda118c303824f092a2c1457d8b030fb24262127cbd9162a474c1eb86f919da35ea079c0a10102031426b824f07a603cc36f854481e719b407982ef068e0a849e986a6849f12540508081040a1b7c12f869d04c6148c2e14205892a303a040c0c509ae0284336808102e31b743dc8bc50b1d02060b880a101f602041028043213209e42e242058142163c040c33102e2031426b80a10cda56d45e282050f7a59ec06480c5014218f431f866d049e028406284d70cda56d45e287bd2cf6020407d83350b82426219ad1750a86175ca15408181020cc634a83258142031426b80fb0cda09646bc8572810302840b880c509ae19b4ada8bc5040a1ef4b3d80c902e2028406284d70cda56d42b980810d460962040c4d70cda56d404042ab80e23f820b8c4950142527c1558c0f02e20ba45644171818a527c5828aed0dbe135c33683f722ea05c458186c90fb62b44198907484bf1a54050863f0c7a527c06280fb04bd0aaea4f80c509ae03ec3368c0f0dbe0da45768b0505121a7484c82590bea1f442e58b0685132b2419a905684bf0f343808324849f1a8c1c84161875610a42128520818b028417480c481d7179484640c581d61b74050866d0d4e576c65c85f92b6a08143da967b020e0a2402180c902c2031422e83cb252503162fc87b52cf6032431f84590bba4bfc8c180c504bd058605080eb0dba1a9caed866d197256d410285f90f6a59ec14480c9097a18b49af937701f60f443868161102214c49e4864282c303240b085370bae13ea064c0430556093c06497d887a3028414480eb0dba19b465c95b50d4e0206102804301021c9497f428981d61b74353862d26ee03ec1444161870a0f4406292ff04bd03ae05082e901d612e433686ad02c212e4336843f04b10586050863f0c7a03ec0b0443f814212e42589552884712e433691510d9609c62b8825882c335e42b740eb814244fc0b08271020e028421f80ea862b010c39540eb8142010c075859d093503ae07d80a10086426407582790141058607d8315014210fc07d8107014218fc1388161107e426432882ab01d6108c22f465181d620fc02186478a464a4a0b0c0432dc246b4357816127b913e622283ee823b13e408e46439d9e4214a068f9e8bf319b42518695178909c633680a104e217e4050863f0c7a09c424a84b9293e03ec1e687490ade0c9458043cd879a45d458a83f684e31254138462ba0f617c4842427184e245ac2e1431585960c5484c4587a5923e7a138c271293e03ec1e6c52921310c56767908527aa42320b8c3cd02e109c624a80a1062a527c083822d0cfe1ac42c383d7162a1c4437c913917b233b432d8afd06d22b44138873d15fd161e8ba949f07ef2c1456c83f715d914a62c38b04862b03ec3168289a0f6391484282892119017e05082ef062a017a08ec11d0a51186e02d8ece8bf312e41114279a2ea126a07ec0fd04f217e48508ff08ae715cc5d14615806200ec01b8dd881fb03f447a8ff88bf317bc2f38fee8beb2c1457d87dd15d909e62fb8d110bd63fea0b8cc5902e20adc87082790db51786462849a8bbb010c94945d7802a5f02079cc5907a603ca2e9caf3163a1f5459045c596d603aa2e1c83f0141170658f8b1d0fb62bca1f7cbdf17ae0fbc5fa45bd97c63a4c0c78ee48b5300dc9b8459d8a4620fa2ccc0432785165eaf58ee08b1f0ba435340eb964a03ac9e68af48b13084c9f8821a849b4edc0504133806e4702094c129049a04cc5c8458796061f345834545856e09e48a844f180924f0a265c5451db50fae56b8aa307d60fdc56a449b844a0ba413440f382e20adc87080f288fb11f476b818f1d1911f60c8818b1f4911ee02d8eda85933b5c1648ed8877b305460987d517dd0c469fb8e99031e3baa122cef9189a39aa083d563014103f623d85d68143126c00480fd01f6391407d83bd014203f408382448143028400442c5825e01343d740a1814203ec07e8e4481430ef433f80ff01420b1407e80fb04890b1625e866d09ae096438c86df05e256d426540a1877a03f407d80a1048b0acca4f849520ae0a541668b4e814303ec0509084848701349e740a1877a12f4178937d191e1b7c07d82c501421e04316802f29960c4497481190eea059c10e828102fa06548c686d300e21fb43f585f306ae11f4145824504860dd41f98f011f3a06c45d0447d9106446c23e908c899713c4354918d26bd0b1616283bd877a126a226c44d10850ef61de800888d70b4c80d44018362061414d43bd81fa03ec72283bd01fa527c20080fb08d6131401781070ba6415a235c40101f6132a083c67f01fe041a234c4c9009a00ac0a685e509264e94b09963f11ce11a4b4e4401801203ec07e840108d6161c82b82b3052a0da22c3c0fb1c89100607d85871d9e421407d80fd1c8a162479f96cd106a43b426483c122e60bdc84684012131))) (q (ReplayFast.packedGroup 6 0x3c413f825109721eb42f587cb0c1a30548cd922a854300b47564251898a17ac153825105410a9e8108eb91e5600dc188427f8f9619fc07f80f1041a017c13f82a7098e0bcc1a18f311cfa3d4c2f88ca4868741ac776830106835b3441e8331a3e6314a179c4c71d660bcc81d42a7a0de411c77890c107823d7a13fc5eb098a0834198827f054e329473f42a79cea0a04797427f866208343e5867f01fe03c413f84c5054e0c042a342a7866200f410685eb054e0cd60168ebc86631f2c33f80ff01e213141988e731e460bce01b82f2866308343e5867f01fe03c413f87ad098a17ac14484e711de239c47190ed220e000419896d91d610cc62f5828906230b4c6554289805a405213fc4c50bd6017c13f828905433cdc6528e828513017c128cef7007a17ac128802d20b109fe016902c841b0f2413f41c182fa17ac0e087ad182a2f3c1068bf705120fec60d41c1a08238b47c58493038109fe1888edb0622017c13f87cb065a0b0407884b90f960a8477685eb1dee0c963d68cc6839718340e5431b80be42d218ac37517b90c463e5832d058203c41888008854f0b6465542a1a9621f048cd86cc84ff0a843e5832d058203c43e5827e810f179c3c580868543017c15382a085132f3c1af828917ed0a861508eed2f1a3bda153c7cb065a0b04078805f05420a9c86784c7006e0bcc81d831185b254ca179c5f10a550a9ebc690c7005a0a0481642a18f9630843e0919b2e021bdc2e083db06b90a261f98bc717b90a0616c93d484ff132c00482d91db5098e85385071f5903c60788195282508161de86d70fbe1f5c60c40f181e2017c102883f05d245443ba842b292a0cac1d883b3073e098ca41865d019609fa131c83f0eea098c8c6828084c720fc3ba82e9231a3184131428180920c52078c0f104fb12e402f86730ae21d82122c6151b4103c6177820501e2089441f8775118a463413182691b9e0a2c024914d062209147708f5128be395a078c2ef00be08148cd883f22a21dd413e80f1118a4634131427d907e1dd43d187270ba5093e33982e90d55081689f8205049e2f6402f976522a1093e02f820518420bbc353863f162a093c13cd0b704bf00b484c424f849e0aa49a3848b04bd093ea4f84950a51081612782e904f2017c102915104a707dca4a420584f2081402f86a70c7e09f4129883f22a210ac19580610aae0e0a13ec5dd040909e6b3e949f04bf186c016847a849f12f41799776849b128c7e742358c8e20fa113c6051c5d043e0c5810e8447124c33041d18c1608d20e4c2d5080d06fe0c291fc823b005408e40e38972038a078c34701e105ce31e822682c31d146a841138116326a083c745199103ee38a85b281e70b4c67140c9808605ca062c7430b15028602f93d68103022c1a0405f814219fc07d80c500be1b7404080f30192010c336822505d245449c183230e2656d4bec40f3814202042cc80c980be1b7410240818142032407d867f018a020402f86dd0f3619b41f4941302fa1e0483d908d034a4212064c0fb0cfe0314040878100be1e6c33686dd07d241ec8468ecf210a157c01b85e5010f06449b8405f814244fc05093b700be16e402f808708460282043c05f09720284043866d273d021e33f80fb018a020406480a10d4219743498161010e117c1e583d32525021e33f80fb018a020402f879501921de434980a1020e088c07981c9037d017e12680c90cfe03ec06280810142044c26b805f03a2010c043825f0546093c62091a10cee178212fc0870b31074607d8113293e426424a907b1d9e4214315856d15f6181c03840878cda18f431f869303a1017e08984d7019219fc07d80c5014219b436f82ef18fa56d412f80430552021c02f911f0daa0a0413041d18d3e0e42089c67f01f6031404080a10192074402181130629093e1e9827918823514214824f0da509e6336938318fa117a089c67f01f60314040811301410746232949f092a2c0c39f907b1c8a35cc8468f3f1d9e11a484240f381420aa402182ef0dbe032433f80fb018a020431681612892447c13082810da6017caf980f2820f0d0c1a386d2819303240e884bd09ae19fc07d80c501020d242dc80a1008e041c2f041d1819216e433f80fb018a02040508107064a0742127d1b30df21c143d141d183a2032433f80fb018a02043368495293e2bb484c82050d361a64144824f22c22c0a127c7df0faa2bec2e78b0683a3032426b81070cfe03ec0628081014219b436f82ef03a20aa4b81835704c60a0439986cf0da1074606484d70cda1b7cada80a105de19fc07d80c504be0c6c956835f04fa189c15383e28193028406481070cda09e421180fb0cfe031404080a10192041c02383148193041c05080c909724dec33f80fb018a0204127869b03a1093e08380a1019212e433684230d51032605093b7019219fc07d80c50102093c08380a105420c960218315907e2ffc24d42a1a2c20a2ca4f849518b251245818aed160e1f548408e4b1e8a047e01889788193093c05086df05de0aa4a4f84950542047c06442a1849e0284154825fa93e03ec30d424f8142041c33f80fb018a020412f869b049e1664144d49f092a2aec1448aec84bf0284083825e84f312f4819425f8b320812127c0a10dbe0bbc1af4223a93e186a083c67f01f6031404081070d26) (q (ReplayFast.packedGroup 6 0x6d4100c2f10955073606b90ab01ae03c410081850399070601881c08403035c078805f219e072c0e6c02d1d99072e01b82848383124cbb741b5816a1f2c30980fd162503c605a900501af03c405a81c10396035c0da81cd0f9618d423187ad0972017c5fb94b10f82466c35286f70e0a57820e6c1b50f5a12e43e5805f1552118c31a8bf6836b017c831844b0f96142a06bc1cb0972035c178826c81af0b940e580b501e207040da805f0402035c0c284b90f96017c55487ad0bde07341088b8e839b017c0e641b581e207040da8eda84231684bbb41b5836a3d2a100c4470bde3b7c0c281b51e9e030472a9571107649e4a688203035204bcbae8fac839707042f780b50f96184c10681c101e2111c05a87cb0c2617bc02f8211097a0bc455481cb214e1eb45f893211e8e06c42a88ba683971f2c02f84470bde072c0c495a300be395410093211e9d08460e080f1016a428c10884d10f5a17bc02f855f03124b5c486891511ba23342e381b104fe035c060818925ae245446682812a36484c711427f831255c473c42118bde017c8538edf0abe06243c585a8840306c4b9b943b0535072e3d682a6838302d40788ff282e3184c10640f1816a03c419687cb08c605c2078c0b50f96017c0e081cb097203c419a8071040201c425c84c50bd61f2c02f830684031eb4231863517ee1f1c9c494b123362aa41ce86a5296e0c52078c201264202d40e081cb040201c4108805f0f5a03043e580f08403072c25c80b50f96017c10082f1155209fc3d682f1179e17ac26284e70f5a23bc47182c9033a2e3a13fc2f12a4e568c25c84c50bd609fc27388e711e243b443c8447062237f41798f0c862306c4b9b829b0302383213fcf1b1ef209fc70e42018396070405a805f04023a941728310862b111c1f7431189721eb42f584c509ce23bc4718447197e1f82100c4c50bd63a9c74184e7277e06c4478804b009a21e46f48447053608040be8181024e3a5c23780410a2255e406186c32b064fa2183c63505d6549ca6e8f991c7a04bc0c0921c8423028c25c805f0422573c11142f3825e5e4a13fc49301160134b038399033a4cb47e9426d833a027a0e5c0b50f96184c0e5420d88c618d45f741cd955230520e5c5eb1625070605a81c1006e1eb426285eb05e5070601b84c50bd6017c80781852f4906d6200818522fd02d605a90ab016a05be016908c816b05bc05a87ad0f96017c59087c7271230843e0919b073a20fc37b838109f102d60da80b520bd03c624a949f180e4e24610919b17c102d60b787ad00be17ac05a8311016a05bc07887cb00be07043e393892962466cb808331039a072c2f587ad005a599413f8e408397134401884932ede18b412692c6816b02d407887cb00be06d40e08331005a38c20e0d78d02dd02d605a816f0bd613443d687cb00be00bc0da849317a623a446584750c5a2c84a58919b0bb21a9c165802d03963af205ac0f100be02d4106826d0382387c9ce8eaa83831f2c0608ddb097a31d4a8a940f05e22aa40e0426d841a02d40b787ad01e21f2c02f913f0af637741988b20841b02d410681b507923aaa106c0b502de1f2c02f913f036a00c42498bd311d2232cb2c847509fa18b41068ec1097209b4a58919b0d4909b62f58324841b59bc8868e88816b05bc2f584d10f5a03c43e5805f060e02d4106857b1c3e0cc4663420d80be05bc3d687cb062902d6004816f0f5a13442f5830704da05bc07887cb00be02d43e39701039a215c71c40b58bd61eb460a8343041a02b40ae85490a7a14c45a58c19181a02d460843439c6a106c88d88ed01ca54fa136c16f0f5a1f2c02f82ef04d90c56174831486631f1cb80857e862b12e45548b20860f00ac179c4e72f4a23a4477883711c60244164c40307f21f82136cb2118425c041ad420d815a122cb37906682df0c6c0b780f100be09b402f83c9098a17ac106426d898a17ac13682c923ee3ae2164d13f04fb00b4769426d89ce23a4128c837060d08366528ef68397124c8eb41b58af603c20b7c0f100be15ec83940f18f96017c10681cb02de36348578f4920ba03c41809031088a0b341468ed9036a4bdc5c68e4e836b41743e58d8d01e240c4166844500be0bac128826d177d05be1e481cb0f960cc43d6827d02de0b240da82f305ee19cc02f81970ae21bec2178b2085e70d0473c41b583960cc413e816f059213443d687cb060206d422282cd2dba08b402f81a9032e15c4bae822109c23a34217831485931f2c1a18301088a0a3463780f11d5d0a3616982f282df09f419881cb06ae05bc7a382811cf105be3d687cb036a3b5c164855f02de1e2cb6c8e8d130225fc93990ed0b1a4cf427e976d1bc106d618084d10f5a0e3c16796cd225601fc41e883505260a348f9894f21da0cec5a986bd1d6a10f43a1861d0caa06d49c0435784fa072c3e5835701e23abc2a7902e86af36242a78c6e8687325c0788f2084fb09f410681cb0f960b0407890171d7e0a0482d433183960c6a194c33111dd0c463e584450c1a0a9a13fc3292db1072e1e481ca84a312f417586730e3e1aac12487752319072e1288eed041a1f2c33f80ff01e209fc128805f219e072c7ad830106820c04235844505e7486caf541cba0363b0c0e58f9303160dd427742a7982a30845f7425180be08343e5867f01fe) (ReplayFast.packedGroup 6 0x21ac430813f16760aec59e4325864e0c921a7c02d1f3d0c9e075836901d6097c075802d1d9e0b5caf5883521da20f44a791f301d600b401493f91e7e35dc6b9820d2616425a192c32101d50c6e8a4802881d742dc0758029055f18240ae950e81d7417c76d82d3005203ac18d93f91e96026c83d4263a29211f20aac7b90c12133c1928093035220d423f894881d7417c76d826301d60b4c01493f9216a05547a6809b20f9055601493f9216a181c0ae85b103c6036c7a5866305a605540be8093107a20d48f9894f21da1ae44c18d6504190556180866305a605540c5803329c62d845ae91ff107a0aec8f98a9516d105560348155055e260c7cd977f20ed0abe18082d3108621248e691f307fa40a20aacb8102aa2cca131c263005203ac8318ebf20c21b1c8a48f8e84c703ac01493f904c63b7473c8ec90a7e3b7a131c0eb00520abc06681910afa4fe413142af81d600a416993f922923eb47cd809b1e0503ae0148679261603ac01493f920ea42ec85490811dc23d4416b84cf0a4a165a11ec4cf0479089e11392ca81d715f40754155855e17ea075c163005304e41e4802904be0552014c13902aa0c9c0758ecf0cfe00a2075c05f124619fc01b8029210a03ac29541558272055485b4331859e026a0aac155064f184425c824d8f3648aa0aac1550c22057402f832703860174927821901621164056905f08fa3b6c25682d302660d3c27e862d049a4e0c3fc82bb0aaa04740bd40ad8916121c0568924864f11f476d8263a0be0b4c83d9571106a43b419381330662260c1314331874a3d1a193c31913063d2a0aacd971baa030c0c980410c2205740aa921927d10c966b6809283ff134c2f4855f2cba07fc4868663247907fe0d8855f2cba0624486891521da237491e887928665a9c05485c70cce07fc02b956d083e1102073c00f01cd000e0c385ed098a5d24bd281a50d0a000a142c32120bd04e609c8285064300b482b42858272417a125d1f3129e43b4106416d85a601e209cc13902da0da20f9c5ed050905b612581f30976580c0b642a39be6489478f416d87560a8c0b6825f027105b613f824b009e04e40b681f285934a6c84b416d8c164bdc028803f0976131416485ed036220549df8ba511ce012c8768571033a5b44a9680a90b561cc428682f7128a0af4445802702da0dea164d2f700e107ce09c81f3005a09fc1648ed5098a00dc19242c98272013c0f9824b04fe0b241908e710bda182c5894321898a00dc64f85ed1e2d0b2609c81f3049609fc164860b06622c4a164c2d7006e32ac2f6807083e707cc151c139053b013c122411b8ae2010c0cb968b023648641b74245805a3cfa0f9c2a3053a04e413f84c504960b240cb9399155a18546f28e93092607cc06c82448593131416b8079032e2ab49cc818b1c110a8e14e81390546092a10ac19725da08547c3823a854700b484c82d5032e34cc021802d159e35e408d41c5805a071424584e511d220dcaf58ece838b05743068d33166e071411d429d80120b5431b829c827342cc13f824b027242dc15183988563198c00f42a385625eb41648ff305463b6a164c2d71db50ac6305804f08ce4ecc16482d5033a2e2415883211f9206047c04321897615c4a9685ab09fa1e0418ad4e729910b269d984670592509a151c88920f504e609c824b05460e0c8a78eda85470dcc9cc8fa90316065c5564139827242da14ec467064d0716151860f032e15c4b4597d9240a07148d44139809e3d2c125829d0086183c13f8b1302ba4bdc03481e30afa17f448e886102723b6c01b964b106a43b40cb907b1f52530c0c581a90b6e2dec08e92ec8273183c0f180cd0642514428a8139023a15545a387e70b6a2d2a153c37f1e710a769d9846725ee0b241934285853a5992125c2a7050a0da210dd4650c41046e0ae86112432084c10d845325fe4d14125811b2fb10a9e8598285850a0a9c18a41dd8062070424981dd2d390eae23393b3293e30021cec659163d0e660278f4a872307e44889392839b073499e438387720acc23393b317690cd60c78540862b0c5413f8343098a00dc0168335193d0c5676d90a304fe0b5caf5804f011220d4466838320f60b5c33286670cc612642af831505ae57ac2af883b223620d446a90ed107a22fc0c8878f2dfe164c28284ff1e9601fc02c94c305f216dc24487432a750e0e2af972725c223921b0c36102250e062af82d72bd620ec88d88351e9648f47d4818d281a141c9ac437387720acc23393b3157d0dbeaf1885886d300b484a4365805a4212001c0030b4d0d864ba85bf1d690d7e00483751f650d761cf832a86af030c7d14343805a3b3a19ac5e521090cc62f68ea4864b327c2f69010862b0644b3f83728623106469c43078362243a179c55f030e17a4a8242d183022caa08ec02102390b2616882d71d5d0a9e16a82e7159d0a6e2648764850b4ecc87c427f82de42aa139d35d24ca1462104c637007a0824a43836106ca221a136c36f04d508261688637041108462498e26841b0b5c331830109aa2f24584910712ea260c75a83bf0d7609ccb35805508424e020e6c84b010106d601b82d7230a592a0b8c58508f103f602f909681e300b484b40d78f9602d406b81b5039a03c42088ff101fa05c2078c1cd082202d43e5861301e217dc10681b5839a))))) (q (q (q (ReplayFast.packedGroup 6 0x131ca8e857b00e108ce1cf83a10c221d7417a41098926016c1a14011809a022c018849309ca5dbc08f80f711d2239c14b828f0466232c876801124ae57a408489d107fd028619380a1193a00b476983bb06b1028664e80a106531c240188493005a3b4c6338c6b1cee583c045976f1b4223a4a178a9b239a448a193cc9d09260c960168ed30c8a3ab218dc4bb0c4a1c642ff8675123e54b218cc26b00110c4680697372199090e73f8eed04863a92153c79b0dc60a9a17ac6e3118d0b0e0e3822083ff057c8ab41a5831206940ff42af805a3912153c67328ad0a1e11582c284c732b499b425fa1a25b247dc42558056346a0d2c787034909362f2855f04a9092e8469685213108eeab18eac846b166c7b3422faac6002210ac19526b50796a4391cf1d69076602e86f1062201f20e4cd410602251c44e889a838b1e3c31b94c9038a234424e9782838b5664a6441a180ba07640f2855682d3076408d82bb0c51031e0c485e9018d032e112883f00860f9c38980cb2fb24f0a08dc577122d036ea09804302d1031e0d8822f29b102b60169052814300b4765405580865f6403e402980520c8482f80298052015497b834300aa1244014c0550236036c02784b900ba031c014867305d2454405081550d26183c2b882d3015a22ba08dc0db0086015401481a10236091402a802902aa046c264805f01b60894016803700864bdc0e48aef2c9603d441e848b23e6085427a804b038a009a10ac15d0c1e06a410a41a1844a0e9c0aa86e70c1e068208dc0db00aa08940218029074e0554307811b0dce068625c867305d245443cd80a1282e07dc195863f0c7a4a4c1d9839f0ade06849f0411b8cf20e9c6cb811a836b0d0c76d417186ea062c070414fa5ee0d0a09fc19707ce56049e840db81b6015401484b902aa183c12640db8476017c06d813586d242ca06dc05500be4bdc75b820480ab01541b28135007e4e6c09a813f00aa0a1c06d834f0076141c6d0850723a258cc31b8687299104fe0cf814f0052055401f934102e104d602a8365027e2edc09a93f900aa4bd47499393227623acb9c8eec827f04d402a92f527f200b42c3908c82271324b3b855f0226239a09ac1b5026a0d0c02a409185ae0514048413580aa08d409f813500be0914021802d212e3e7c5f182d3281a5a4c316828b278504d602a824500aa13240168aef026a072209fc055046a04fc02f802d1e7e00dc016842703225b3c93d8835107247447438f9f21da4b4c1ba850709d108ee3738028846b0154016908500aa0d0c16995eb106e23a4b3b914902dd081617a846719a104d60c8878f2d9e04d401b8873245e11b41f641b586ca015209fc02d01b60d0c1b48aef006e04fc64f405580aa00fc9cd8055050e0154851815d007e00a43738155261605c4855855f1f52063c85993b30f1e15020b8c19f2432130a0aac6ed00be1baa0a2c83d049620d202acedb00aa017c01486eb0c2205140ae82d32bd620f48f992f521d6121c145833f086e070c10c41459db601541698f4b00be0514204907a80ab00a437393f500aa3b6c01486ed04c60b4c7a5815520f502d69d9902680ab3b6c85182d3016a13f428380552eda3eaa02ad76d00a904fe9d9817110e502d60c895eb1076446c09985912c69021e1698d02805300a4190905f0053021c01480b5027e06d20ddc48d2cdd06d6043805f005202d41e481b500864fe410241b5836a00b40148087016a4fe402f82351cee3c7c79d8f430be206ea11ac1b5005a00a404380b500be13248a482351d963ab4769976706020ca211ac02d046a0c0411d8341204908ee264802d0be259e41e08f7e846b40b41e09088836b021c0da8029016a4fe4043805f008600a4102c7cb22a220fc11282e90c0e094c2178261046a45d410241b5836a0f2404341b5810e00a405a93f900be3b6c0a2c2a720f6002419890b4810f05140438029036a4bdc3e5802d210e19643c58b1e828b05140dac1b50642021a0dac1b51dea06d46da8087005a3d0426481c9ac6600b401b8aef1a9d06ee2638ca4836b0b540438343010e36d40168f3f010e00b401b8029036a32ac2f5813f211906d601487cb0cb2021c1b28787163d021e82f90b3010e051601492f70f9619649da4087810e36d47a54087810e051483e81b51f563b7426782d32c0a026c41a90b90c8219e428184be836b4524043414580521e2404387cb073a04fe303815d038e03ae0cb8212810f057404380eb1dba4294306907d00b2028cabb8197260a13d2075c029027e021c3e5878901d63b6c0c58b1f155a065c32c40eb80521e24222815d0f963a347d280eb0c1a065c0da8af3008608942c4862d191504fe04380290f96051485280290f9604fc0a2c04102ba051209fc041010e05740148ed720ee00dcb25883d106a22fc87694c3035257bc1a9837107ba0722043c029027e3b7485680370abe021a09fc0290f0e15f43e5839c81d73a347c08637036901567d383811d1900a6014825f01d500a601482af01d6097c075802d20ae03ac1a180eb005a0c9401493f906360d3c02a813f274a180479d413f89920d3c01d8b2680ab03ac0168029064a017c18d834f02ba4fe418c8f3f0602122c2d881e300d215dc0e382d30316538cb49883d106a0a2c8f990ed04760cec1df91071d6a05ec20980550376) (q (ReplayFast.packedGroup 6 0x131c01b820d05ae198cb258c9f107a20d48f9894f21da1ae46f98301028a3ad419d81ef1849083603c816d1ccd081e221828c82db131c03c801118d20cb4027816d1cfd043e03c82f1021e08346f2857d03c6131c01b821f069e0b5c331964b193e483c41e8835129e43b44ba82071d69087e03c832d009e37e2106cc69065a013c18a8e7e821f01e41788341048a01e41788341043e01e4263832d009e00b401b8df306020b4c0878cab107a20d42ef91f3129e43b418c823b046e083211dc0791c8d087e01b807905e20cb41a0804f043e0b4c18095eb195620f42f1823b23e64a12106cc3904190d3e03c8e66843f375c6fd821f1be90d06249960f11d24734634832d009e131c0b68e7b1a823a020a1c1c306a64ebc0c983e1095a050a19fc17f039501e601680791c89043e087957080f301e4208801100f20cfc038802d00be0d048448763069e44fc816434f88860b3491a4341898e07043168c730926583c47791f300e200b41a08461170624647bf4341805a2464812433f80f247dc19f8079005a124c02f8f4321122e1c9c98b831f450cfe008807923ee00b40188493098e31a46d08f3b0a0e31d47804079805a01e476743398ce6456a08dc1dd208101e6008802d00be01e408d833f212d046e1c7805f05a600b4018849310be48dc7a190891b0247549d285cc80f30044169805f0236248c03c411b8cae00441698011062a017c016908909264e947d19237106e23a4b9c90911076446c93c9121011a0644a18909f0c0a452408d431d85d220fc8a893c309360c742158b9c8237136400880710ec65a1c56581a90672046a19fc32d0062124c02f84c72c1e31a442f81c111d20b2c31686910f3a14cc3398859044a07dc1b3432789261324ae1811f11ce0cbca9243198e821d0c35f43158062124c95a42f180220aba161ce690776399a08ac04501860664a4584a72a3e4dfc28881e1022a531436c428f85b62c5a12ec2c307c223840108603038e434c0cb856b2d164f041859511076a1154b7c4245805a377a11dc19323b908ce172845b0dc61844445835b06160c34a8882332632086211ac4fd0f020b6c31b831484471b9c09c4175808a0664b628099094e05d2100c04922a2126c1bc859e80230044190410985be57aa008c10926420042068c6e30f36230430586ab26be21dc2d2862301a104de9d9868e80230424008813700be195c100802d1246097425b961311d220dc11a834284032c2c0384137821200442498201026e00b4111908f048a3b42111c02d193a0eec7668ed30476088a122d71f11d220dc11ac1852ae104de1b48071193a1834640813684030424100802d046a42540168c9d0776558c7694235840200b484a802d09263274192859b051e17dc76a420182120b04a3b820128ee4032100cc9d1d4904260088109048a080411a82f106820c9c178952709263d6cb8f88e911d601dc8ca8f092836002c0978318864f545478b423582120b8c0088109048a08041939527046a3c240978047092608947ad82232e3e18b44758265232a329a11ad527064e08d4193833f2bf2088a19fc4931eba21d479242359e163c1c11a8efe864f0b8cafe8f16840304240088201048a0424008833f05c6549c1938341808e5b42193c49300620c9c0978fb52c5620ac2f188cb0ede11ca193c04d09264f3c7dd83271f090cfe08482e300220424afe8070866319cc12c4245848a004408493030062124c19884c91056210c474941f24ae581c0f68070866300c424988cb0cd611ca113c4bb0346476c96787310c0615ac26b8625244e089c37e425d89720a9a050c74904b900460509321002108d631b8222845f019c21d4011845e0cc4008805f0d6208d419f94612bf10cfe01884932f0e3d6a11ad563092600c402f95f908ea44ec4758a4b046908be1988011014208bc19f805f0062124c61a924108e50cfe02f925d2ac60134249834f067e4f3c866433f8062124c803922d2f0d08be1178010866300447aa805f218a08be198822e864f13242498637222e22f4464913b21da23aca5a4011802209120dbc1952a0d00461b280a10926013419f8341002206dc804973911d223ac4659195272609bc7bc41b7809a124c230971d279e23a44758b851f7900460268493036e004423093cf06072e0c7dc4011809a132404580310926115c47488e711d6232c8768345232a495caf4941f2b160bdc182830302160f14008915106dd06de193804d092606dcb8e93cf11d223ac465919504de11847dd426f808a47ba0dbc327099234046829007036e077413743598926404c23094f925623f121a7c493069d0d060508365067e0d041ac436f99b215e21acc02d09260d647cf949900e10d662498b83069d00462648cfd19f200421a7d00d2a4206a4a7c434189260c9c807846129f24ac47e1426f8992022c01884931a62411469a97871b4209bc70d433f867e124c1a0913f209a30d49c98fc08683002419f8f2703c613246df8dc300210cfe2498327066200248268c3527263f0a198c493186a445a193c4c9011600c424986632c1e50bc6d081c12ec223a44778581239a253c69386b915350bd60ee93b2852f077481f40a18142017c1a1802d193a425211dc63704750a3e01680310926558c756863723b1028608480a106860d941b480f10926) (ReplayFast.packedGroup 6 0xb4264801102b601c48468009276606c416e958727de5dfc442800d25463e7a064c15b00e203240168037166a474474382dd0b36559465540c9966a43dc8e84079897615c49334001800200446da8343019204dc0d2816f09be5eb403c416f834a00041a180c902de205447390ed0362571417b802d026e0c840f982c8834b00041a180110192047a09bc0c9002236d40a781a5026e137c03cc0791ea904de064816f0012053c40a88e7034a23a493991cd10fe237446594c900124eccb2e8dad026d069600480c902de053c40a88e91196532427e91cd276612ec16d868f0f025e9a0a7c11f002103260088db50382053c0b78011225e12ec064848b03ae14b40d241d787220d920a7c0111b6a07040b7814f03ae05d40d2cf751f6633047848cc50349075e0048365038b0b6c283818f0389070600881952e8504de9df800d05b60a3c09b92a3093a1994333878d02c2159a064d36905da03220a7d28d00210006008814f00520004027807106ca0c84016829b1e7d053e0008343029e00449d08365023601c41769369005a0044064848b08c23e7a0a7c34308ce4ecc00482db05c62b3208dc60700224e841a681c71285043e0e38cf0800315ac00084d7021e0d0a000c14f03820004078811b15b6004208dc04f005a15ac038811b0bfe3f940eb81e91e3e1dbc15841e9841200b425d8d15165a4aec69341d7805a198c26390151e5a3e3431b828f03ae24f44a090ed25a62204951826d001a07b40524001838209f40168ebd18ce31ac0278e77176e00020e0c1c101da0d0a0e0c011251a07020eec51318ad07065db8324829f053c008416d8552010c6e782e1269e4a4a0b5c2db270d047e014807081271a2426489470bbe23344779587012607a4273411b85b60b5480a41139d9e33ec004410591de47cc82b83012da503de01680112b463b3a075d0ed06c101e62f982d50eca062464c401f844a454412981f700330d749f04011855e006403c84930022007c26480eb020a03dc27288e721da495c0d480fb833a15c438594aa81ef05b4196804f0926090c0b6803109262e1c23a804d099200b4aaa9761023e03dc27282fd066623bc47388e321da495c0d4810b1dee135c46185ff01f648e40388ed50f5607b43f14105802201e4075801f0032046c08284c90926139447390ed00622e1c23a82f5062104160188493170e11d402684c9065a013c01685b12ec2047c07b84e5052a23bc47388e321da57a492b82f705fa06a408580fb02d601c408981c1020a092a0b5c4c90926139447390ed009a57a417b802d25320d64865411b80220cb403c80eb003e05b4249804f048600640088079003e05b40b18ef681d7046c00f80f70992124c27288e721da495c0d481270c1a03aa08dc011003e01e40b580190992124c27288e721da495c02695e905ee047c14c8291052a03dcbb081e302da00c45c3847503ba046c0f8929b276507c607b84c90926139447390ed24ae042c02695e92ec2596401884750e4207c4b90829683e3217443189d112161bbc31d411b8992124c27288e721da495c02695e901ee5d8408d810b09265c8442e89d1049a36f20eecee50216124cb90885d13a2093463b416b803e1324249860702d603dc272812711ce43b492b81a901d505b6264803109260c9c6a7416b8c0e078c008801f170e59640188493009a132403c832d009e00b400c8369244a03d4aaa9761023e03dc27282f705f20a6409388e721da495c0d4811309ae05ac0e0893f02d9070694d902482db042c283972119660fd20b5c079005a12fc75682130cf219240b592168227124c264803101ea4894016902d21120774194410f8976192200fc07900220cb414e401980f2131c087801905e20cb4027816d046e007c1068301047612ec89a819d295649fc04f801505961e94a8981a90a220aec0f296dd0ab22a7c70881f11521007e08781130976068c93f82f102da198c089810f0c1a54b427e801f097648ac3c0824505460c0411b832d003201e41088c2703820b543b54113848a006472d82f1046e05b400c811318761292122c07905e20cb40278237003237dc0b68663021e09bc6fa84bb03461834a9684fd003e0912137c5392ced08de0b682f10032043c0168237097608340ce94ab24fe00543d281a903ca388211bc2f104de00b40b68019046e0a32151c16d05e20c0400c8c2b0e8630f4000428d85e20cb403c804f02da00642638ded0eca37d2137c2f1021e08ec96784fd005a05b4331801f034612ec00c927f1c41091693f8dee847705b41788019041a00b411bce41185a1292106c07905e20cb402780191bf1070635887cb0bd61eb43748bd482db01e47338019821e0044196807902da013c10680190976580c008832d00f2013c106802d18d20a8a00cd225092600c42638da109fa583c475919511d2232c8e681c10c5a31a46a08f151e4600648998f048033011c0cc826f0186492c04c804b00310836196804f18d23d8a0b6c4930062131c6d084fd065a013c634816d2c1a31a41068f54843f012c1cb420d892612ca0b6c4fd065a013c0b6960d078505b627e85071e16054c310410f82da00b40878dde80030c04045802d098e583c2a5942f185623bc0008057129e5dbc6d089750c6618bcb3484ed21bd043e03c82f1065a013c016816d021e))) (q (ReplayFast.packedGroup 6 0x2420a4c04102910dbe87882aa86d303bc99e80d086cf22e41ef43658b7a27e21b0c18b00b60d761f2940b000505c601a8170817702ec976435982b604d2168c19d05a20d4e25d83870e661ce4bd343318aee0cc21a7c67b044a33721a4c2952795034e2ab80d325fd091e41f83e10195039e16d837501ce091a0e6d33d1092253c0e685bb12e9000600083b8868f000420e4165800205921a1c00121710d0600090b4867f00046c9433d800230da19dc0011b3d0cce0008d8a86530004637432780023b7a192c0011db90c860008d68862b00046b3431180023fda181c0011ac90bd60008d1c85e300046f042ed80023a82164c0011dc10abe0008fa8855b00046d342a78002368a151c0011b1d0a860008cee853b00042fd429b8002394a14bc00120f90a4600090ac851f000485d428d80023fd2144c0011f5509f6000906084f70004831426f8002416a136c0011a8d09860008d4284bf00046a4425d80023b5a129c0012149093600090a284970004854424580023b62121c0011fe108ee0008e4e846f000465b423380023e9a108c0011f5908360008fa484130004701420780023a32102c0011f5d07ce0008f7083e3000465a41ef80023e3a0f6c001215d07a60008e5483af000485341d3800241720e5c0011fa907060008fee8377000472841b980023fca0d2c0011b2d065e000907e82df000483c415180023e6a0a7c0011c7d04de0009022824b000483d411f80023b22089c00120ed04160008d6a81ff000484040f98002393207bc0011c2d03d60008e3281e3000481840ef8002405a070c001207103460008e22819300047e440ad800240ba049c0011f0101c60008eae80c3000481b40558002347a028c0011d7d00b60008c70803f000478140119e960006000805f01e2014402a8037003e00b4008832d0052131c842859500e1014602a8037003e00b4008832d0052131c0388051211a17b4bd2817f2efe3e7a028c055003e00b46bc8011065a00a403880010972014433f80ff09b215ac077834904b20324337891f2c85007e008801f01820c8200fc01f1e66007c0088055011a054479f4055800200449ce834280a300b479f801f805a0384049805100020ba400f801100a2010c05180010cfe03fc02f9151044a094c0fb826106560ec41d9806104f6015200fc01100a2010c051800100be007a049c0ad01261324051803701a2016c2ca8da481a302b4000805105de024c016867f01fe12e4068818503964262064cf9f067e4262056c0110002568c07c8050812701c4049814f00a2000489f801100860aa41778071075a4dd2041c52703aa0492028c0f50106044c07b8051005a132405680c9026d02b6264975b0159020e0288083022603dc01684c9023e0414273411f8be60d92041c2a1023e0c04008803f0226014401684c9000240942f996b911de239c47891f321da21e488384430312012c19e820317060a2c0938f7f0106122c230411f81ee0a22089c0f700a200b4089811f0192415a08fc11301ee01441448301040d044e02884c90002044c18081f300120d0c08f8443059a5b4cb6e8897112a47cc03b90ed11de441c273800b03da09ac181411f8686014400481131fca0c0401684c908860b34b6996dd112e22548f9807721da23bc88384e7001607b41358f9e822703dc19040c987365b34167883d106a47cc87680c881ef01440168113023e03dc264803d0b2a421208fc11300a200b4264811f026f00dc2ca9024823f004400095a30541044e00880012b46014401684c9023e139c4748837005a044a08fc00109720a9cab240f781ee000208dc4b901a101460288070821f062c00140fd870a0faa028c09300a103d601680e181fa0002049c0e1012600440ae8029005a132405180010cfe03fc02d848b054a4d1c9d182ad1b4a03d49438d7917264bfa07ac02d0b0e097a049c01100521324000867f01fe33c408681a902fa30bcae1848b054a024a070c011005218340ae80a300b6122c9a393a3166e0382049c0110052000433f80ff00be08ca028c051012603d4802810f0002004401f941102fa3ff4426850717063dd2087c411000103d602880931d4903860088029000219fc07f93c1068e065c1ec40938022000401495a301262edc004803d0022000401495a309923bb477285e52e7234244748e9311965dd423940938002017c05184dd000215c421a405180e2004400080292b463b3c8a480510022000433f80ff00520a9424595a30992017c0498ee91d2e34242f8810f1df9024e00880010052568c7498011000200a4ad18ee50376043c77c40518002004433f80ff04ba00a2000c02d00024252001c375006e0014070846d001e074a000c02d002236d479f80010992000c16b8093006e32ec64f80f5107a20d48f990ed023e5d2427180c90bda122c008832d005201440168e87008635e4842908d0236426208fc011065a047a08dc71d118503261808eb503de0cea049c00100060b5c196808d040900960cb931b0f49000e1908003002200041548025166a056c0498071091600b4008908d036217b49f7804b22ba50d47cf81270371024e16f8000804b000c00880012ac6373c316811b00e22cd4743866305be024a001c001005a000c80a91b7260d000e000802d019204dc59a815b06ca0094001908c826f) (q (ReplayFast.packedGroup 6 0xa2084cc4513050396066808d06ca0b6441e8839049a22149698268804b00949ff832d0582122caf99347179a0a9498d91d119e209e4126828104fd0096051836d0c1a05749a38d87166e0cb4160802481b300a40f440c58686112414b40bf85da0c941dd8326816b030416140b3848607b405f816e80ff0b4cb2d407b853635040f4407980920804031831c80cb184409d976b2a2100fe092805f00f21ac401f83590052527c142813500b2133c01b808b05ae592cadc895900fe20d4390862f05f223541a284812c1216bc27591bb018a24cc907887d0ece215201fc07900be023401f806509ae02cc05a807b02c502d603c808d00ca017c06c81628167019426b807900be023401f80a300b6527cbbf8577097e1922032c05900be01e401f80b3016a0194095828505ae09fc9f781b8816b01e401f805f01660164267803701b20a1405a827f03720c1c12640d9aefe00fa059c4cf0146016ca4f977f023101ee06c856b0bfe01ecb31810880f700dc072964b213620d2032c0a30a2a0364032807b009250dc0a38b9a80cb0164059848f01ca019407b412b80b2133c01b80b4821320d40844119806e016413f81b9029a093206cc08d073a09f205ac291051a0534129407ba60e03bc064813700f603c203cc079016a03640da411180be04d206cc03f02a618842878045033e030c9fe8cb10052028c06c84c307420e8c1cf93d10e1e08ac11740d9a40e00fa05ac03f00f218640da40a78326054c3948267265e5db203cc05f00f2029c0da8135022200fc7f280d90c0a1ee4142824d0cf202d449e823d0249044644f803e81b30d1c18f40a780f206d406c80a68207040c0ac83a52f2e2e2a06cc03f2a4206a40618199008a0494026848f15ca530a053c1b5007e0664ba181ba80f306d401f80a302e900fe02f8135055e00fc06c807909ae0444303815b03c6029c09241118b621ac40dc81190249036601f807901b201a4a4f8125293204aa06cc069293e03640888227023d0446126860709ae00c410a81b481b301a4a4f84d701b209342b585ff0222489c18d811e822301a4a4f83f081b320a47da81b8814f123c088812b260e09b4130826f014e15ac41b88cb2cc655c4b2a882901b21c6a095c48f2726232446a84cf0902234c4198031009a022c1a290ed0b6204aa113c315044e044a10ac56b259e598c93e412ba98643c4a0f812b2b15046624784cf006204bc7da8dc7105620a40d588cb21da235423a847321e2567c1d4862f0ead01e61578119055e09fc11a8079042a06d4126855f0a0e06540c782d50f1e0cd41bc862d008e0b9c112826516b1085611a8285042a06d211ac079007e2a0c1df4079855e01e408cc03f02320494088c0312c9620e48ca883511aa43b416b804d0116133c03f94c32b3e0bf417c811100620d1446a82d7091e4ea455a91212b72120462382991309046608c81b902b60a1208cc04d057901e601f8119055e04940da827f091e00c43ac81b90c1a123c2678031009a022ca96807909fa1e0423988d11192234c2ef90ed11aa0d1441990fd0752567cac582f9065e147434580c50d1d046614281b50976067408c403f807e06ea0b5c4bb2a5e08d403c40df88860eaa01fc2af007e037c0b580290372049404684bf00b22b8c320827e82d7028c02d963502b605ac0e0818d0a0e45641d6416b824a47a441d911b106a43b40bf90f129860bdc0d4824d0646141c1e3839a81bf00fc0b58029037204948f4883521da0164a618ae3035209fc2b884d70bfe230c33c815501bd05ae01f80a300b658d40ad81b9024a028c02d9635072a47a441a90ed107a177ca6181a9118609e4ab1816b23a10e56092832380b20af6571827e81bf016426790ed11aa530c87881a905ee174201fc3bd036a00fc09a82af0052037c15e80c9038a070215ec0df057a044c0e28136857b037c01480590302093428381c50f1e03bca4780f10aee0af42a68842863f196423183b915ed037e01481b9024a00a4173929b05ee0c8c18f828521e221248f982d508860cdc563828b05fe037c2b29280857b530c0d496830cb2118c31a8af6807f0abc0da8029037212ec3b68adb0782182c1e087cb027200a401f96d1050a110c15e839500f10f06014815508c618d40c0819d16d90af60c0803f014606742b896d106a60af45b1871306ea590407881b116990ef61de956306f209321dfc27f049a52a40dc43bda51a06d21dcc7890f1e092a1dac02901e90ece014823a87630b4c0e543adaac603221d5c78f1ab90e9e32583ce874b040c0ac9704873b5d740d48325052e133c02c84f48737529413c43998a3e026a105c6630602135422182d50416226cb6e8897112a06c40d791cd21da237c345946f284a441c90889750c5e015cb7e89350ca90e5e0928009130600d49c643919086441a075c8df01d50e1618082d312dd05960bf816487075394aa7434fa6460b841a74381a87a495a1bfc043003319cc174883f22a20894a0b842b00310dee31b94c905b6244a1bcc2af0012071409a40eb89aa03aa134c18f04d107d616c81f4828742c40a1431ba4060c6a0a0c44502810c262f7830883bb182c0ee413f8cfa04fa1b9c5b101ad08a61149402867312f419c4269807611da0fac03303e905060c7814084cb09949c8826883e30a240f781f1046e) (ReplayFast.packedGroup 6 0x654a0980d1282612f417586732c6242f49f386ac806b0654a0980bb0232441c421887f00ee12f401482eb006a032c1d980f104660b3414a826881970464883884309aa022c2af80cb01260b34aec89d68197063c24b40bb814e046426a808b03de0ed413e8033031e013425e81d30abe065423890fd10860bac24b40a78232198c04081ef0066074c61481d3121a07e2040c0290232350449e90ed267a020204dc4a103f1023624b884280cf08940239521013610ec04681d50616019a052c5d5190a4a040b38737269e460c4528a9715ee07ac55b409d85b62d7a048c06d05c601640e482c10aee028c15780452a421d2c12d808d03aa0afc185822e811b0b8c2bb87e5008a1d2c061819926fe0f9ca45807d09524ff4114944281070b6c5de407d9e7a0a1c3874059826a01f40368059170606e41579497024901f602c81b900fa06ec004806d2b46046404182cd0509020e03695a30106110c142408380da568c14281250602305a03ed13f00d901eead180da80b3000c0da803380b20a1401f86070065012e16d89648067071c0ca804b02ee00cc217837c80b30cb4014803f00fa07a40a78059072247342e4807a80fb527c03e939311922acc1a0407da2920aba036c0030369016e02683012d45012e22d81b6806b06548f684148033011c00c4033832a568420a40038066028c0018389050a01b408c40338376000e08c8003001201f4126812500b200d4041804b00b604ec01986370519016e0418035009602740dc809102ae016c0d2808c813b016c051836c8067020c03e80590066094c1c181c0806700d4041808b0abe012c1468e13127a00ca041c08300060022041c08300fa0932046c32d15c205249d18b928107016c051808d06da024402d832d15c2049404e81a504fe020c0ed8970813b016c8ae801d27820bdc22690f0811b04d401a8d1a8007000c157800300b601f4046809d179a064405381932eda1bfc3a38749021a14f49b58129055902761068333014d023603e805b00060234106833301370cb457082e1044a026a046c05b065a2b8400182e1044a02340f982a101375e44069408d80b6373c316822505c213541968ae100d2061c04697910136027462280ca813b0cb4570833b01a5026e16f8681006502360c3805b1b9e18b403e84d5065a2b840348003011a05440b681a7069a026c42194c30196079c14485e316a1026e41b957080fb5dfc048405b80b601f401f8003042207bc04982cf0136054202dc07d00525dfc092803f050a0d0402d8109007e061c1cc81be80b700fc02d900e80fb01f404e803f01460dfa03ec157013a0ba4021809d007e028c33980a5044a006ca0b807c813b027405d82852bd620d4876809b004a0c0c190814481770b4c16f827c813b00fc03480d9013a0b4c01f9072813b00fc80780bb00820354072803f0146037c04e40e5807e000c44493ef06ae087c81640dfabd620d4876883d117e02ec01f909720e6435ca6181a92efe5bac86381bf01bd0276046809c81ab00fc06a863721ad035605d815700820354af58479107a13f4442800706e2030c08040d5851602ec0ab95eb107244eca5f8702817700fc01b800303e20842052d151044a07dc01382830655024600182ae8103260c0a7404baa32012c41a405b85a6026a025c8dd21da135405d40338cc60b7c88140218e86194a001c00300420464019804b059e016c0bf839680b7026c155404b806604640108003019205fc0848136806700840198251108500ce11280210232020401991071306012c18a8303029e041419080430122009c1238024804300fc1a08021000606e2010c02100b60b04040803f019a028c05291e9106a43b426a80810012032e8a8822505ee0c3487e90f10096053c08280430196009a052c0f506fe03ba010c28523d220f445f805b02fe000c066808d01460b641ba8361014a0b943398020814b028c8f4805b06c204c41ba82d909aa20d487696a7107a22141c780810066530c05280a90642003402b830522d20a7c11f4021835207ac96e82c70042308a02dc081014647a441e85df01ca045c06a828500b600240dd848b00960334087411781ca016414b410f82da50d2072c0a301ca09f4b1a805a81cb13548f4883521da43f441e85df0102035417b81bb050a002402182a9069d035633182dd162d02060408285009a035441a90ed007e04aa06ac081000648dc8f483b08103000c0dc80810146016c01f812f23d220d441c90ed25a6043c1a084d522e60bdc00491510269020602680030066022c04082dd1632553431b883d106a20e4442919525a606e40bf812f00de03541184081800606e401f8341025e013401991e910724654037828b106a43b441e85df119a05fc001808d00d2033426a8663010245cc2ae82f700120b7c170822526462a7454783550952069c8d883d503ba1a243169308817717a42af81b118521ad4a6f406d89aa0e12012c03f06860c0487890948007045c0a381190602135417b8025009a00cc04580a32c0a0a1441a883900b64f048a890ed25a608740049257102606a405d824d031a03940368002828f00940268033027700fc09a8359068232441424117804a046426a9173108620dc09d8117026904ee02f8341004a135486e91728257441c1a04119807e0d02012c1bb004a)))) (q (q (ReplayFast.packedGroup 6 0x25ec033c2e91539019600880c10509016e12b801080b304d40928e13068101360b28183040d011e0ec83ea8023000c0084045818215f40dd932103c600d490982e5019a04bc0c18045034e047c09b837505b22ca2022c05f03c6011201ac047006a013c0dd81b9009a2e0c89f8092809b013418a8151023e041409b818700f2527cb7a404d836a123c02f8089071e061ca8d895b283a20d441c84ff0a0a18b446a9195183a1c6c145812d00b213c411b804d0421016646a850509fe123c17a8061009b3f6426696a1195e21f4b93864f0ac6041a023c1b9006a06ec1428443059a049414a882d220100d601a8111024a01162248340807f0a240a8805f0892084201ac03f006a20ecab89321036900fe990819103120bb201ad11b006a4c8433f84bf037600fc1c9859b0aba09e447c81b8807f19fc05f8b35091e103c1dd819680770eec1a0403584fe34dc0dc40258b0a1424205840d08720d9a011c0031e2d00667ad8003808a01b408c80030976006402c802325ee068c96791db09fa1e0415882d500320cb40324023823206e400c820b00b1006600c8003800609fa00cc28500da01140768059004a18dc00c8023024a01142ff806d1fca046402c809301c2034401d8789006a250469382cb2bfa03243b78e28806b0494247806d008a3f94049803b232a44ec7da847318160322012c01900460494022806d1fca046402c802501260384068803b0f12123ca38402580460494036804500b2046433182db006a00fc01280f6807f12ec0d192cf008e476a01ac01900da01147f28059055e209c13c4023808a4a340364019808a01b40768009004601142b5806d097607747f2838700320aba011d3b300b100661ba805905b601b433f82e308ce2eea001c003049a006489a806c8033000c126806d2d1a016403684bb00320abc01a803f01ee0674996802301a100fe01f80190371011e27e878106f500fe157812f2e6e210c423807710fe49e40d882af007601b425d8059030207ec2f1819d2a5a4cb427e93b301ce002201ac06d295600640368059007e011c01a81e901ee03d406881b103c900d6036804700320abc01d803f009a00d413d831100c204bc1a49736806b01b402380150032028c15785b1007e067407d95130a2200d42ac842d03c2048402d81cb01de04bc168405b80b207341808ad280470b8c1a98750803301b42d88059007e19fc0ca805b00f600a437480230272006425d860d2a5e48ac27e878100ce05ac93f806080cf00a400c84bb00b20ac4033401980b200fc001801880f701b402d85b100b200fc33f8003264a0dac0eb824b015a1eb403e807b0dee0b8c3e0865905b62f4203ed3250772016203dc003015a016433f82e30cb20e1c1af808280470b0402c84d30cfe000c1da826f20ea013425d860d2a5e48ac28685130f02008c8f194410441008e02c803f04f6198c001826f04be210c42491cd129e1a2c01182cb05ee04fc03e401983ae03e4331801880b716c403687cb00b200fc33f805b0445019e02c82d500cb49fc02c803f00c20da48e78d2680b7000c992824c80b301b409a84110089015e2318b6280974f9c85e8338808b000c1264035886252e419540338aea1ddc12c4025891e0ae200cc7ad00b5000e00180190369008e331930e8033009400c8f270045009601280590522012c144833b0032008c19682c1023200fc2be818f05c6065404f8099094e12a400a817904524e24032828f0cb21eb43c58b94804b008c01980450232198c011801909aa022c01a925d0f1e08cc049855f0049012e00c925d0045011600c836b004706e40118019008a012cad181348097008c0dc804500b2008c0dc82af03760b1413f4045855e1e3c33f80190afa01141bc974305520292022c1bb293e526201ac1c501e2157c331809a8047008c0c481b88047008c0dc40259156012a011c0230332009401a8119008a006426a80a301860454a4592470352495c42392790626015c91486050559015e00c80cd0122046201ac1190cc6029c3c780190afa028cba1823b067a030c19682c105c64f4403383a7013a0342012c199004600640129743053500960118059052217a40d8811909aa5cdc1c08843024e49cc10d4023a57e006608c80250602006426a8023006a54840d4849f015100d601180250232350404081c9127a03ac1214023806a00a400c8025008a04645c1829b02a64cf4993884309fa00c4465802308e500d600c8059004a04645c18291018e0a32012c019008a046426a808b273609f43318199008a4e6c13e878f268203bc1db837b009613f449e887d0b06030c08140198032015c0778035039607bc012867f00b2074c25e811909aa022c175807b2866002c29a407b8abe063c0464057803200d40e581ef004a19fc02c81d3058a03d401f80a300f50066012867f006a00fc05180570032046406480c700b203c202bc025006a06e408c867f018e02ec08c830100ae220444c96d280af00e41ba844303120b3408c830109aa5b4cb6e8897112a06bc0d588bb21da237c2068405220e0c643c2836307be003402b88b7047e0a4c42940bb80b208ca012c035004a0a12053d65d18522432012c0a7127a43b401290ed02320c040e4836e814f046401f8d41075e031c02c8290806b029c09a80bb005200d40268209031e) (q (ReplayFast.packedGroup 6 0x445ad832d058203040dd802b1a362abc153801925b2544200ec0c50021006e00880c1062e11448a540138cae0042001c62d09e100060088af100023a2c0e784d9000610bc30380232a122f0cbd180210036004c00e80a100661ddc163815f012e084a011c1b526a60a1416993f903763a2c0009353009e000c2178027229a20fc0114027839e000c0008e8b085e4fe40dd9237107a47cc013802924420bdc13a4029803605ea013ce8b0002000c21784b50aea1f0c91184332579000e303837680030cfc0008029005d00069a980270c121f2c9fc81cf03c616c401c800105661254a4f8bb1172e2ebc5d6829d123a246c4b188692bf60e2c1c6800280734d4c0178027039e18243e593f903c616c429b853b00020acca4f8b9716722ebc5d6810b053a247448d886110d22b740018bab071645ec091402f839e182486984d92c8e073c30485db0f761364869814a805314bc0e7860921a61364b234027a6a6013ca8481cf0c12434c68b806322a200bc904402381fe0b2407093a720e900863e181df004d006601c8029004200642f48022804300e40108029007a136c02082228053008401c803d095e004426d802904465164004402f87420e7c0ff4029802200a48fb857d095a4ebc2de4029805200448fb81b48053005c0dd802f0022136c01080390112023c41a827f0abe016200bc0170051008601c827f004217a40dc40218042007c0da4021807209fc0928043050a017c1a08089008600a40dd82d3246e20d4b9386690696004425693af0041009624793a4804313040dd805305a648dc41a88d5004200ac0448345119a0abc279802500120ba4a4f849515910096169923710724b4c41e88bf110a064414a8375004a07d2021c01100be00e42bd8041816617a4207403d8bce09fc01cc4d90021007e5c182eb097a104400891f7006e07f489f804b056600040dc949f092a007c1af8baa806f4c840084027886602da00bc0c1002100560298031088620b4039400d83760054008800d1b6a005c56d8027176e005c032818508864db40434027804e019456d82d30369009e56d803709fa06d40c28132802f004406080ef006e13f4b468071030a0b4c8e88132801b004400a800d015a005c12b8070802f004406080ef006e13f416996d7107244ec8e89654801b0034008805d044a155a006c015002e0894021801100ba00dc00682e91b69005e00880c101de110c05680930306078c00b81a700e22a9417d80110182106494882cb1a5602142458d62802f009c0564015837600446da939d03c6005412681bb0022005c03381a100720b2c01b84fd05e609fa01cc0111b6a07f40da8011018200dc6da81fd007a01740c484fd0266122c8ae828b01e60a1200bc1bb03c6009c00b81b4804f00440f18db5097a007a00bc1bb0022030401e8017004e00dc27e801100ba46e42458132804f00dc27e8011018200f400b822d034e04cc24585692c220aba00bc1850312097200ac015030a0604178977f040d00560dd80111b6a017cbbf8027002a0dd41574015845a5dfc01b8513070e030401e85710072005c00a403d85b20b340284015806e15c401c85a300ba02c456282bb02f60fac00a81d8802f00dc2d18571086a02bc0b3824906a2005c023403981c60d1c02b4027816a013a007c12f004e21d400783e5275620e400592d302e1003e0978375007a047c192871b00be20ac193807710fe11241358051001e0a5411c4027891e0d7408f401f8022007c013825700b5009e2be82570069007e00f8041004e06d4283974f04fd009e00f8039004d0106013857d009a081cab8883b223600e42be823326e613f401b8034804f013c1dd8134803f15f40208027003d0106020801100be36d402dc1bb293e3222020c197292e01040dd8db50e6a01040dd8db50a0e060cab8883b2236334c0f6803989b20cc2013c21100be36d401a400d804e13dc139400586ea060401c82cd052a04bc02d8005047e1ea4006882f00dd016e0978883110a1ea4418826b00160902001c0030379007e001801e8083000c7b24037806e4fd400840378022030401481b90022017402d8037018200a403681a70342019403382d3018601040ab810106e201a4126817d088657ac41e883b23e622fc93c8405081a1da413f83dd08860b4c0d380cd02fa17a42b08203035206cc0d693db07be12b445b80b910c20bdc09e83c5066d01b6008806d002203042b88db52a7a055403ec0d704f101ee0cd820680db195c6da406780b606d201bc05b036a019c116806505a600dca1c8011018200a44bd8095107244ec969883d117e22146da838f00da093403d8375028209a4283850101d22d9431c8631017a42f4b768b7716ea1e1439f8ac10e0d01eea1c82ae80db00446da867300ca0b4c01b9439018200a44bd8095107a238c25c865700da07cc108823300f61e043cd8309040901b60329439002236d41698037018200a44bd8095107a22fc03384b906ea01b403dc0cf04e101b600880c100521e043cd83470819019e0088db500ca0b4ca1c80c1005225ec036806700c101b603282d3006e50e400880c1005225ec04a883b223620f44718db500b601b4064809300f60934283976316b205a4078407b8972195c07885710b5a1e043cd830901c101b60088db500ca0b4ca1c80c10052) (ReplayFast.packedGroup 5 0x9e011800f165e00b419480ab004d0066007801f00e1003e00181b9001a01a4066800f003600649d480110159006600d800f000606e4066857d001a00ac0448023091e0e3c9d4805f00c213340148835107223548ca913b075255d438d93490e06185c0968721003100a603f800c803324041a58160801f000c0dc800d003601fc00181b9001a003c024802b1072465489d871b2692049c27e9436801f000c0dc800d00d20334008824c8007008c01781530046000402f8923002e06ec2478031005201240298611001e12542ad85530eba146c08e80190906235c465800308e9003e011802918ea000402f8923002e06ec247803109fa145c23988c911aa0ea4007817d091e00ca007c0230c9a05cc00b861102a601246e08495166e003a019c95b036900be000802100f900a600b81bb0036008c63a8009275206d2007c00f04c5006613b8018802300d4008402780f20042005c00b05fd008e008800b009d00860058154803b002c231401b80160a1200cc00b056d003e0e18010801700dc0da80110016017c010400b802203040dd802b006e0064011800b0002070c5858b5b0b7a003c372830f129a0ad416580951076446c0ad801c801f00442bd800b8022008c06081bb005600dc4bd949f081e006c59a803f011e507430f800f025e4eac41c862d026e002c8ca92d305de01d420b40238022009c0cd80230386030424a949f081e061455340278022008c0e180cd018200d41264023819a5d740138011018200d40114027802200640008143055a253419982a30502015200ec28f04a64b5c1484019806e00640da401b802200741dd801b032d006600880190043030401981348033004400c860b0ae20cb416080c10376007c37184b9023654f43cd81d101c648ac16582ef09fa18b40be8b6f00f60bb4007807080370044060820f03750066008801b0dc6008400081c308b6184410b817d003204d2010c01100361b8c37080370041006e00d8029004d006e0088029006e0cb416080c10386116c308821700362d6ca4f888b0432064ca88831706b60b2c177832504a6358c1444029802200dc0178039129a06d400880c1037600c40dc824d04fe061c2f480288073004433f80c1000200e2017c0110cfe00dc060801b005e00e698b80bf0067527c59a401b80220cb416081c308b618445ad801b11165912017c24d036a002413f815b0372157c2f484848053157c55740278222009c0dc8037026a00ec00840278022103c02280238022075c22481128043103c01d801c8033004401b86e10386116c3088219049a004406081bb0032157c0f682550489006600881c3036a))) (q (ReplayFast.packedGroup 3 0x6000953d0041000e0108001800e078c001800b0012006c006801f000212e43c184fd0a1a144c06e81d127da18b435582cb08f20044002824f00e1000e00480010006004c02f880d0c164e2407e88108013001c0f1801b088600745794007800212e400d801f037206d400a82d3049e0024003801680031e6c0008278800f062ca11883925a6465441e888506ea0a54035800703ea11b48c040018036111457983730f360074000827e802f005c0dd401580060aba008c2070007000c092400f801a06e2001c01b000606e4007800d052a123c1668014801f008c00c8027227e000c0dc800d001e01a4066801104b9) (q (ReplayFast.packedGroup 1 0x7c00081b5002a00940924001849a008c2b880010007005c00740018036007c0da82d3003e06d4015800109fa000c071817d284620e489d93490249) (ReplayFast.packedGroup 0 0x30046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40544 : (runProg 6 (evenMask 217) (s40544,get4 s40544 0) p40544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [58] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h38 h52 h56 h72 h77 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s40544 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3307,Z7477,(R u1 Z3 1)⟩,⟨(R Z802 u8 8),Z4340,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u30 Z1519 30),(R Z5775 u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2464,Z6752,Z2464,Z2464⟩⟩,⟨⟨(R Z190 u72 72),Z3491,(R (R Z7775 u99 99) u104 104),(R Z190 u72 72)⟩,⟨(R u91 Z977 91),Z4700,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1786 u33 33),(R (R Z6088 u52 52) u116 116),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2758,Z6898,Z2758,Z2758⟩⟩,⟨⟨Z509,Z3718,Z509,Z509⟩,⟨Z1158,(R (R (R Z4864 u8 8) u56 56) u72 72),Z1158,Z1158⟩,⟨Z2124,Z6337,Z2124,Z2124⟩,⟨(R u121 Z2936 121),(R Z7044 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u30 Z683 30),Z3888,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R Z1355 u94 94),(R Z5174 u56 56),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2335,(R Z6595 u99 99),Z2335,Z2335⟩,⟨Z3158,(R Z7207 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3340,Z7510,(R u65 Z31 65)⟩,⟨(R Z852 u21 21),Z4464,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1572 27),Z5956,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2516 121),(R Z6797 u99 99),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3564,(R Z7803 u104 104),(R Z298 u69 69)⟩,⟨Z1016,(R (R Z4755 u8 8) u72 72),Z1016,Z1016⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6156 u52 52) u116 116),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2797,(R Z6938 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3762,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1188 85),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z2193 u44 44),Z6378,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7087 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z710,(R (R Z4021 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1381 91),Z5261,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2371,(R Z6622 u104 104),Z2371,Z2371⟩,⟨(R Z3206 u94 94),(R Z7262 u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,Z7555,(R u65 Z63 65)⟩,⟨Z905,Z4552,Z905,Z905⟩,⟨(R u30 Z1618 30),(R (R Z6016 u52 52) u116 116),(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6850 u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3604,Z7835,(R u65 Z434 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1958,(R (R Z6217 u52 52) u116 116),Z1958,Z1958⟩,⟨Z2834,Z6976,Z2834,Z2834⟩⟩,⟨⟨(R Z591 u44 44),Z3813,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1228,(R Z5008 u56 56),Z1228,Z1228⟩,⟨(R u108 Z2262 108),(R Z6460 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7142 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u77 Z751 77),Z4096,(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u27 Z1400 27),Z5466,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2401,(R (R Z6690 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3258,(R (R Z7287 u52 52) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3434,(R Z7664 u104 104),(R u65 Z117 65)⟩,⟨Z930,Z4620,Z930,Z930⟩,⟨(R Z1655 u94 94),Z6048,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R (R Z6874 u52 52) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z480,Z3666,Z480,Z480⟩,⟨(R u85 Z1122 85),(R (R Z4840 u8 8) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z6313 u99 99),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2894,(R Z7015 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R u108 Z611 108),Z3859,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5111 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2281 37),Z6488,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3105,Z7166,Z3105,Z3105⟩⟩,⟨⟨Z775,Z4212,Z775,Z775⟩,⟨(R u85 (R u77 Z1487 77) 85),(R Z5668 u56 56),(R u85 (R u77 Z1487 77) 85),(R u85 (R u77 Z1487 77) 85)⟩,⟨Z2434,(R Z6723 u104 104),Z2434,Z2434⟩,⟨(R Z3288 u56 56),(R (R Z7453 u99 99) u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3312,Z7481,(R u1 Z8 1)⟩,⟨Z813,(R Z4408 u56 56),Z813,Z813⟩,⟨(R u30 Z1524 30),Z5788,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2471,(R (R Z6760 u52 52) u116 116),Z2471,Z2471⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3508,(R Z7785 u99 99),(R u37 (R u1 Z201 1) 37)⟩,⟨Z985,(R Z4720 u56 56),Z985,Z985⟩,⟨(R Z1791 u33 33),Z6095,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6905,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z515 27),Z3724,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R Z1174 u21 21),(R (R Z4869 u8 8) u72 72),(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2136,Z6341,Z2136,Z2136⟩,⟨(R u121 Z2941 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u30 Z687 30),(R (R Z3980 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u27 Z1362 27),(R Z5179 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2345,(R Z6606 u104 104),Z2345,Z2345⟩,⟨(R u30 Z3173 30),Z7212,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩⟩,⟨⟨⟨Z35,Z3351,(R (R (R Z7535 u52 52) u99 99) u116 116),Z35⟩,⟨(R u85 (R u65 Z868 65) 85),Z4488,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1586 91),Z5974,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2529 121),(R (R Z6802 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3572,(R Z7807 u104 104),(R Z324 u8 8)⟩,⟨Z1027,(R (R Z4759 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u101 Z1892 101),Z6177,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,Z6945,Z2802,Z2802⟩⟩,⟨⟨Z566,Z3775,Z566,Z566⟩,⟨Z1194,Z4906,Z1194,Z1194⟩,⟨(R Z2222 u99 99),(R (R Z6385 u52 52) u116 116),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2974 121),Z7092,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z724,(R (R (R Z4033 u8 8) u56 56) u72 72),Z724,Z724⟩,⟨(R u91 Z1385 91),Z5317,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2378,Z6654,Z2378,Z2378⟩,⟨(R Z3210 u94 94),(R (R (R Z7268 u52 52) u104 104) u116 116),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R (R Z7561 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z909,Z4568,Z909,Z909⟩,⟨Z1623,Z6020,Z1623,Z1623⟩,⟨(R Z2592 u98 98),(R Z6854 u99 99),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u65 Z447 65),Z3632,(R (R Z7839 u52 52) u116 116),(R u65 Z447 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4803 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1962 37),Z6221,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,(R (R Z7001 u99 99) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z596,Z3818,Z596,Z596⟩,⟨Z1234,(R Z5043 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2266 108),(R Z6464 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z755,Z4116,Z755,Z755⟩,⟨(R u27 Z1404 27),Z5487,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2407,(R (R Z6694 u52 52) u116 116),Z2407,Z2407⟩,⟨Z3263,(R Z7403 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z141,Z3460,Z7675,Z141⟩,⟨Z934,Z4644,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6066 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),(R (R Z6879 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z484,Z3690,Z484,Z484⟩,⟨(R u85 Z1128 85),(R (R Z4847 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6317 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R Z2909 u104 104),Z7025,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u77 Z650 77),Z3863,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5134 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2299 u13 13),(R (R Z6571 u99 99) u104 104),(R Z2299 u13 13),(R Z2299 u13 13)⟩,⟨(R u57 Z3112 57),Z7170,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z781,Z4264,Z781,Z781⟩,⟨(R u30 Z1501 30),Z5716,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2439,Z6729,Z2439,Z2439⟩,⟨Z3292,(R Z7458 u99 99),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3316,(R (R Z7485 u52 52) u116 116),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z824 u72 72),Z4428,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),(R Z5834 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u108 Z2480 108),Z6779,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3539,(R Z7789 u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨Z995,(R (R Z4737 u8 8) u72 72),Z995,Z995⟩,⟨Z1825,Z6122,Z1825,Z1825⟩,⟨Z2781,Z6912,Z2781,Z2781⟩⟩,⟨⟨(R u27 Z531 27),Z3746,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u85 Z1178 85),(R (R Z4883 u8 8) u72 72),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2150,Z6345,Z2150,Z2150⟩,⟨Z2946,(R Z7073 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u30 Z691 30),(R (R Z3996 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1368 27),Z5190,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2353 u38 38),(R (R (R Z6613 u52 52) u104 104) u116 116),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3186,Z7232,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3357,(R Z7541 u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨Z885,Z4520,Z885,Z885⟩,⟨(R u91 Z1596 91),(R Z5996 u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u34 Z2551 34),(R Z6820 u99 99),(R u34 Z2551 34),(R u34 Z2551 34)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3578,(R Z7811 u104 104),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1037 u116 116),(R (R Z4766 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1898 101),(R Z6198 u99 99),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,Z6953,Z2806,Z2806⟩⟩,⟨⟨Z577,Z3784,Z577,Z577⟩,⟨Z1203,Z4914,Z1203,Z1203⟩,⟨(R u108 Z2254 108),Z6389,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z7113,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z733,(R (R Z4048 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1390 91),Z5379,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,(R (R Z6660 u52 52) u116 116),Z2382,Z2382⟩,⟨Z3233,Z7278,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3408,(R (R Z7652 u99 99) u104 104),(R u1 Z91 1)⟩,⟨Z914,Z4584,Z914,Z914⟩,⟨Z1641,Z6028,Z1641,Z1641⟩,⟨Z2613,(R (R (R Z6859 u52 52) u104 104) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z463,Z3639,(R (R Z7845 u52 52) u116 116),Z463⟩,⟨Z1108,(R (R Z4816 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u37 Z1972 37),Z6226,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,(R Z7006 u99 99),Z2853,Z2853⟩⟩,⟨⟨Z603,Z3830,Z603,Z603⟩,⟨Z1242,Z5066,Z1242,Z1242⟩,⟨(R u108 Z2270 108),Z6476,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7151 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z760,Z4152,Z760,Z760⟩,⟨(R u91 Z1424 91),Z5508,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2418,(R (R Z6699 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3268,Z7408,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3469,(R (R Z7682 u52 52) u116 116),(R Z163 u8 8)⟩,⟨(R u27 Z941 27),Z4668,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R Z6072 u104 104),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u101 Z2734 101),Z6886,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z497,Z3696,Z497,Z497⟩,⟨Z1137,(R (R Z4853 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u57 Z2076 57),Z6325,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2926 57),Z7029,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u77 Z663 77),Z3875,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1307,(R Z5153 u56 56),Z1307,Z1307⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z6584 u99 99),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,⟨(R u121 Z3136 121),(R Z7194 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z789,(R Z4300 u56 56),Z789,Z789⟩,⟨(R u30 Z1510 30),Z5737,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2449,Z6736,Z2449,Z2449⟩,⟨Z3297,(R Z7463 u104 104),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,Z7506,(R u65 Z23 65)⟩,⟨(R Z828 u72 72),Z4444,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1565 27),(R Z5870 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u57 Z2493 57),(R (R Z6789 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3547,(R (R (R Z7793 u52 52) u99 99) u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1006,(R (R Z4751 u8 8) u72 72),Z1006,Z1006⟩,⟨(R u37 Z1880 37),(R Z6140 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2793,Z6916,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z548 91),Z3756,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1183,(R (R Z4892 u8 8) u72 72),Z1183,Z1183⟩,⟨(R Z2168 u98 98),(R Z6367 u99 99),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2950 57),Z7079,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u77 Z702 77),(R (R Z4009 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1377 27),Z5209,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2365,(R Z6617 u104 104),Z2365,Z2365⟩,⟨Z3196,Z7236,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R Z7545 u104 104),(R u1 Z43 1)⟩,⟨Z896,Z4536,Z896,Z896⟩,⟨(R u30 Z1608 30),Z6005,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u34 Z2561 34),(R (R Z6825 u52 52) u116 116),(R u34 Z2561 34),(R u34 Z2561 34)⟩⟩,⟨⟨(R Z352 u69 69),Z3596,(R Z7815 u104 104),(R Z352 u69 69)⟩,⟨(R Z1041 u116 116),(R (R Z4787 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1939 101),Z6209,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2827 u56 56),Z6957,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z587 u44 44),Z3791,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4942,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2258 108),Z6394,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),(R (R Z7137 u99 99) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z745 u13 13),Z4076,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u27 Z1395 27),Z5433,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2392,(R (R Z6676 u52 52) u116 116),Z2392,Z2392⟩,⟨Z3245,(R (R Z7283 u52 52) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3417,(R Z7658 u99 99),(R u1 Z101 1)⟩,⟨Z924,Z4600,Z924,Z924⟩,⟨Z1651,Z6034,Z1651,Z1651⟩,⟨(R Z2642 u116 116),Z6869,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z472,Z3645,(R (R Z7850 u52 52) u116 116),Z472⟩,⟨(R u30 Z1112 30),(R (R Z4828 u8 8) u72 72),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u101 Z1999 101),Z6295,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2857,(R Z7011 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z607 108),Z3840,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1250 u72 72),Z5093,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2274 108),(R (R Z6480 u52 52) u116 116),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3090 108),Z7161,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u77 Z765 77),Z4164,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u91 Z1428 91),Z5616,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2430,Z6714,Z2430,Z2430⟩,⟨Z3276,Z7429,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z176,Z3475,(R (R Z7771 u99 99) u104 104),Z176⟩,⟨(R u91 Z967 91),Z4684,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6084,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6893 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z504,Z3712,Z504,Z504⟩,⟨Z1154,(R (R Z4858 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u121 Z2106 121),(R (R Z6333 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2932 121),(R (R Z7033 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z3883,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1347,Z5165,Z1347,Z1347⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,⟨(R u121 Z3143 121),Z7200,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4320,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1514 30),Z5760,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2458 u44 44),(R (R Z6744 u52 52) u116 116),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3303,(R Z7467 u104 104),Z3303,Z3303⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3308,Z7478,(R u1 Z4 1)⟩,⟨(R Z803 u8 8),Z4344,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u30 Z1520 30),Z5778,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2465,(R Z6756 u104 104),Z2465,Z2465⟩⟩,⟨⟨Z191,Z3493,(R Z7782 u99 99),Z191⟩,⟨(R u91 Z979 91),Z4704,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1787 u33 33),Z6092,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2760,Z6899,Z2760,Z2760⟩⟩,⟨⟨Z510,Z3719,Z510,Z510⟩,⟨Z1167,(R (R Z4865 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u34 Z2126 34),Z6338,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2937 121),(R Z7045 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z684,Z3890,Z684,Z684⟩,⟨(R Z1356 u94 94),Z5175,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2336,(R Z6596 u99 99),Z2336,Z2336⟩,⟨(R u30 Z3167 30),Z7209,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R (R Z7531 u99 99) u104 104),(R u65 Z32 65)⟩,⟨(R u65 Z859 65),Z4468,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5962,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2519 121),(R Z6798 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z300,Z3566,(R (R (R Z7804 u52 52) u104 104) u116 116),Z300⟩,⟨Z1018,(R (R Z4756 u8 8) u72 72),Z1018,Z1018⟩,⟨(R u101 Z1889 101),Z6158,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2798,Z6941,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z558 91),Z3763,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1189 85),(R (R Z4901 u8 8) u72 72),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2194 u44 44),Z6380,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 Z2955 57),Z7089,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,(R (R Z4024 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1382 91),Z5276,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2374,(R Z6624 u104 104),Z2374,Z2374⟩,⟨(R Z3207 u94 94),(R Z7263 u99 99),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R (R Z7557 u52 52) u116 116),(R u65 Z64 65)⟩,⟨Z906,Z4556,Z906,Z906⟩,⟨(R u30 Z1620 30),Z6017,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2589 u116 116),(R Z6851 u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z3613,Z7836,(R u77 (R u65 Z437 65) 77)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4797 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1959 37),(R (R Z6218 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2837,Z6977,Z2837,Z2837⟩⟩,⟨⟨Z592,Z3814,Z592,Z592⟩,⟨Z1229,Z5014,Z1229,Z1229⟩,⟨(R u108 Z2263 108),(R Z6461 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7143 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u77 Z752 77),Z4100,(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u27 Z1401 27),Z5468,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2403,(R (R Z6691 u52 52) u116 116),Z2403,Z2403⟩,⟨Z3259,(R (R Z7288 u52 52) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,(R Z7665 u104 104),(R u65 Z125 65)⟩,⟨Z931,Z4624,Z931,Z931⟩,⟨(R Z1656 u94 94),Z6053,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u37 Z2703 37),Z6875,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z481,Z3668,Z481,Z481⟩,⟨(R u85 Z1124 85),(R (R Z4842 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6314 u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2900,Z7022,Z2900,Z2900⟩⟩,⟨⟨Z612,Z3860,Z612,Z612⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5116,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2284 37),Z6489,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3106 57),(R (R Z7167 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z777,Z4228,Z777,Z777⟩,⟨(R u85 Z1488 85),Z5671,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,⟨(R Z3289 u56 56),(R Z7455 u99 99),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3313,Z7482,(R u1 Z9 1)⟩,⟨Z815,Z4412,Z815,Z815⟩,⟨(R u30 Z1525 30),Z5805,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u108 Z2473 108),Z6761,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3509,(R Z7786 u99 99),(R u37 (R u1 Z207 1) 37)⟩,⟨Z989,Z4728,Z989,Z989⟩,⟨Z1818,Z6096,Z1818,Z1818⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6908 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3738,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1175 85),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2140 u44 44),Z6342,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),Z7050,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u30 Z688 30),(R (R Z3984 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1363 27),Z5181,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,(R Z6608 u104 104),Z2348,Z2348⟩,⟨(R u30 Z3174 30),Z7213,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,(R Z7536 u99 99),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4504,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1590 91),Z5975,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2537,Z6803,Z2537,Z2537⟩⟩,⟨⟨Z326,Z3574,(R (R (R Z7808 u52 52) u104 104) u116 116),Z326⟩,⟨Z1029,(R (R Z4761 u8 8) u72 72),Z1029,Z1029⟩,⟨(R u101 Z1894 101),Z6178,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2803,Z6947,Z2803,Z2803⟩⟩,⟨⟨Z567,Z3776,Z567,Z567⟩,⟨Z1199,Z4908,Z1199,Z1199⟩,⟨(R u108 Z2251 108),(R (R Z6386 u52 52) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),Z7093,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z729,(R (R (R Z4036 u8 8) u56 56) u72 72),Z729,Z729⟩,⟨(R u91 Z1387 91),Z5342,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2379,Z6656,Z2379,Z2379⟩,⟨Z3211,(R Z7269 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3390,(R (R Z7562 u52 52) u116 116),Z88⟩,⟨Z910,(R Z4573 u56 56),Z910,Z910⟩,⟨Z1626,Z6021,Z1626,Z1626⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6855 u99 99),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z3633,Z7840,(R u77 (R u65 Z450 65) 77)⟩,⟨Z1095,(R (R Z4806 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u37 Z1969 37),Z6222,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2842,(R Z7003 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u108 Z598 108),Z3820,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1236,(R Z5053 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2267 108),Z6469,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z757,Z4120,Z757,Z757⟩,⟨(R u91 Z1421 91),Z5493,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R (R Z6695 u52 52) u116 116),Z2411,Z2411⟩,⟨Z3264,Z7405,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z149,Z3463,(R (R Z7678 u52 52) u116 116),Z149⟩,⟨Z935,Z4652,Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6067 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),(R (R Z6880 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z485,Z3691,Z485,Z485⟩,⟨(R u85 Z1131 85),(R (R Z4848 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2067 57),(R Z6318 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7026,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u77 Z654 77),Z3864,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5141,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6572 u99 99) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3117 57),Z7188,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z783,Z4272,Z783,Z783⟩,⟨(R u30 Z1504 30),(R Z5721 u56 56),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2443,Z6731,Z2443,Z2443⟩,⟨Z3293,(R Z7459 u99 99),Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,Z7486,(R u65 Z19 65)⟩,⟨(R Z825 u72 72),Z4432,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),(R Z5847 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2485 u104 104),Z6781,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3543,(R Z7790 u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨Z1000,(R (R Z4744 u8 8) u72 72),Z1000,Z1000⟩,⟨(R u34 Z1831 34),(R Z6134 u99 99),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2790,(R (R Z6913 u52 52) u116 116),Z2790,Z2790⟩⟩,⟨⟨(R u91 Z541 91),Z3747,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1180,(R (R (R Z4885 u8 8) u56 56) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2155 108),Z6356,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),(R Z7074 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u77 Z698 77),(R (R Z4000 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1369 27),Z5191,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2354 u38 38),(R (R (R Z6614 u52 52) u104 104) u116 116),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3187,Z7233,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3359,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z887,Z4524,Z887,Z887⟩,⟨(R u91 Z1597 91),(R Z5997 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u34 Z2558 34),(R Z6821 u104 104),(R u34 Z2558 34),(R u34 Z2558 34)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3579,(R (R (R Z7812 u52 52) u104 104) u116 116),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1038 u116 116),(R (R Z4767 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1899 101),(R Z6199 u99 99),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2819,Z6954,Z2819,Z2819⟩⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,⟨Z1206,(R Z4917 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2255 108),Z6390,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),(R (R Z7114 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z734,Z4052,Z734,Z734⟩,⟨(R u91 Z1391 91),Z5381,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2386,Z6664,Z2386,Z2386⟩,⟨Z3234,(R (R Z7279 u52 52) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3410,(R Z7654 u99 99),(R u1 Z92 1)⟩,⟨Z918,Z4588,Z918,Z918⟩,⟨Z1642,Z6030,Z1642,Z1642⟩,⟨(R Z2616 u52 52),(R Z6860 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z466,Z3641,Z7846,Z466⟩,⟨(R u30 Z1109 30),(R (R Z4818 u8 8) u72 72),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1973 37),Z6229,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2854,(R Z7007 u99 99),Z2854,Z2854⟩⟩,⟨⟨(R u108 Z604 108),Z3833,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1245,Z5071,Z1245,Z1245⟩,⟨(R u108 Z2271 108),(R (R Z6477 u52 52) u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3074 u52 52),Z7158,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u77 Z761 77),Z4156,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u91 Z1425 91),Z5550,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2424,(R (R Z6700 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3270,Z7409,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3470,(R (R Z7683 u52 52) u116 116),(R Z164 u8 8)⟩,⟨(R u27 Z945 27),Z4672,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),Z6080,(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6887,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z498,Z3706,Z498,Z498⟩,⟨Z1140,(R (R (R Z4855 u8 8) u56 56) u72 72),Z1140,Z1140⟩,⟨(R Z2086 u33 33),Z6328,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u57 Z2929 57),Z7030,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z3880,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u30 Z1319 30),Z5156,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u101 Z2313 101),(R (R (R Z6585 u52 52) u99 99) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),Z7196,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z790,Z4304,Z790,Z790⟩,⟨(R u30 Z1511 30),(R Z5747 u56 56),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2450,(R Z6739 u99 99),Z2450,Z2450⟩,⟨Z3298,(R (R (R Z7464 u52 52) u104 104) u116 116),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,Z7507,(R u65 Z25 65)⟩,⟨(R Z829 u72 72),Z4448,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1566 27),(R Z5871 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u57 Z2497 57),Z6790,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3550,(R Z7794 u99 99),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1011 u52 52),(R (R Z4752 u8 8) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1881 37),Z6148,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2794,Z6932,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z550 91),Z3758,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1184,(R (R (R Z4894 u8 8) u56 56) u72 72),Z1184,Z1184⟩,⟨Z2170,(R Z6369 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2951 57),Z7080,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u77 Z704 77),(R (R Z4012 u8 8) u72 72),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1378 91),Z5214,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2367,(R Z6618 u104 104),Z2367,Z2367⟩,⟨Z3198,(R (R Z7257 u99 99) u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3376,Z7552,(R u34 (R u1 Z44 1) 34)⟩,⟨Z898,(R Z4540 u56 56),Z898,Z898⟩,⟨Z1614,Z6009,Z1614,Z1614⟩,⟨(R Z2563 u52 52),Z6826,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z406,Z3599,(R Z7816 u104 104),Z406⟩,⟨(R u85 Z1070 85),(R (R Z4789 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1940 101),Z6210,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2829 u56 56),Z6958,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z588 u44 44),Z3792,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4962 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2259 108),Z6396,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R Z7139 u99 99),Z2998,Z2998⟩⟩,⟨⟨(R Z747 u13 13),Z4080,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u27 Z1397 27),Z5437,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2394,Z6680,Z2394,Z2394⟩,⟨Z3247,Z7284,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z113,Z3420,(R Z7661 u104 104),Z113⟩,⟨Z926,Z4604,Z926,Z926⟩,⟨Z1652,Z6042,Z1652,Z1652⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6870 u52 52) u116 116),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨Z473,Z3651,(R (R Z7851 u52 52) u116 116),Z473⟩,⟨(R u30 Z1113 30),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u101 Z2000 101),Z6296,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2858,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z608,Z3841,Z608,Z608⟩,⟨(R Z1251 u72 72),Z5095,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2275 108),Z6481,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3094 108),(R (R Z7163 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u77 Z766 77),Z4168,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u91 Z1429 91),(R Z5639 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2431,Z6717,Z2431,Z2431⟩,⟨Z3277,(R (R Z7430 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z187,Z3479,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z187⟩,⟨(R u91 Z970 91),Z4688,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1772,(R (R Z6085 u52 52) u116 116),Z1772,Z1772⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6895,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z506,Z3713,Z506,Z506⟩,⟨Z1155,(R (R Z4861 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2112,(R (R Z6334 u52 52) u116 116),Z2112,Z2112⟩,⟨(R u121 Z2933 121),Z7034,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z3884,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1348,(R Z5168 u56 56),Z1348,Z1348⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z6590 u99 99),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,⟨(R u121 Z3144 121),Z7201,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4328,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1515 30),Z5767,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2460 u44 44),Z6745,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3304,Z7474,Z3304,Z3304⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3310,(R (R Z7479 u52 52) u116 116),(R u1 Z5 1)⟩,⟨Z806,Z4348,Z806,Z806⟩,⟨(R u30 Z1521 30),(R Z5784 u56 56),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u108 Z2467 108),Z6758,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3495,(R (R (R Z7783 u52 52) u99 99) u116 116),(R Z192 u72 72)⟩,⟨(R u91 Z980 91),(R Z4712 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1788 u33 33),Z6093,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2762,Z6900,Z2762,Z2762⟩⟩,⟨⟨Z511,Z3721,Z511,Z511⟩,⟨Z1168,(R (R Z4866 u8 8) u72 72),Z1168,Z1168⟩,⟨(R u34 Z2134 34),Z6339,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2939 121),Z7047,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u30 Z685 30),Z3891,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨Z2341,(R Z6600 u99 99),Z2341,Z2341⟩,⟨(R u30 Z3168 30),Z7210,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3343,(R Z7533 u99 99),(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4472,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1584 91),Z5969,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2523 121),Z6800,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z322 u8 8),Z3568,(R Z7805 u104 104),(R Z322 u8 8)⟩,⟨Z1021,(R (R Z4757 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1890 101),Z6160,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R (R Z6942 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z560,Z3764,Z560,Z560⟩,⟨(R u85 Z1190 85),(R (R Z4902 u8 8) u72 72),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2197 108),Z6381,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2956 57),Z7090,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z715,(R (R Z4028 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1383 91),(R Z5294 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2376,(R Z6625 u104 104),Z2376,Z2376⟩,⟨(R Z3208 u94 94),(R Z7266 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,Z7558,(R u65 Z66 65)⟩,⟨Z907,Z4560,Z907,Z907⟩,⟨(R u30 Z1621 30),Z6018,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R (R Z6852 u52 52) u99 99) u116 116),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3619,(R (R Z7837 u52 52) u116 116),(R u65 Z441 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4800 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1960 37),(R (R Z6219 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,(R (R Z6978 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨Z593,Z3816,Z593,Z593⟩,⟨Z1231,Z5020,Z1231,Z1231⟩,⟨(R u108 Z2264 108),(R Z6462 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7144 u99 99),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u77 Z753 77),(R Z4108 u56 56),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u27 Z1402 27),Z5472,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2404,(R (R Z6692 u52 52) u116 116),Z2404,Z2404⟩,⟨Z3260,Z7290,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,Z7673,(R u65 Z126 65)⟩,⟨Z932,Z4628,Z932,Z932⟩,⟨Z1657,Z6056,Z1657,Z1657⟩,⟨(R u37 Z2706 37),Z6877,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z482,Z3670,Z482,Z482⟩,⟨(R u85 Z1125 85),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6315 u99 99),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7023 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u77 Z645 77),Z3861,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5118,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),(R (R Z6569 u99 99) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3110 57),(R (R Z7168 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z778,Z4252,Z778,Z778⟩,⟨(R u77 Z1489 77),(R Z5694 u56 56),(R u77 Z1489 77),(R u77 Z1489 77)⟩,⟨Z2437,(R (R Z6727 u52 52) u116 116),Z2437,Z2437⟩,⟨(R Z3290 u56 56),(R Z7456 u99 99),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3314,(R (R Z7483 u52 52) u116 116),(R u1 Z10 1)⟩,⟨Z819,Z4416,Z819,Z819⟩,⟨(R u30 Z1526 30),(R Z5813 u56 56),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u108 Z2474 108),Z6762,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z247,Z3512,(R (R (R Z7787 u52 52) u99 99) u116 116),Z247⟩,⟨Z990,Z4732,Z990,Z990⟩,⟨(R u34 Z1819 34),Z6100,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2778 u38 38),(R Z6909 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3742,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1176 85),(R (R Z4874 u8 8) u72 72),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2144 108),Z6343,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2944 121),Z7051,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z689,(R (R Z3988 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1365 27),(R Z5187 u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2350 u38 38),(R Z6610 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u30 Z3176 30),(R Z7229 u99 99),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,(R Z7537 u99 99),(R u1 Z37 1)⟩,⟨Z883,Z4512,Z883,Z883⟩,⟨(R u91 Z1591 91),(R Z5993 u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2541,Z6804,Z2541,Z2541⟩⟩,⟨⟨Z344,Z3575,(R Z7809 u104 104),Z344⟩,⟨Z1032,(R (R (R Z4764 u8 8) u56 56) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1895 101),Z6185,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2804,(R Z6950 u99 99),Z2804,Z2804⟩⟩,⟨⟨Z570,Z3780,Z570,Z570⟩,⟨Z1201,Z4910,Z1201,Z1201⟩,⟨(R u108 Z2252 108),(R (R Z6387 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),(R Z7109 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z731,(R (R Z4040 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1388 91),Z5373,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2380,(R (R Z6657 u52 52) u116 116),Z2380,Z2380⟩,⟨Z3219,(R Z7270 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3401,(R (R Z7563 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z911,(R Z4576 u56 56),Z911,Z911⟩,⟨Z1631,Z6022,Z1631,Z1631⟩,⟨Z2594,(R Z6857 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z459,Z3635,(R (R Z7843 u52 52) u116 116),Z459⟩,⟨(R u30 Z1106 30),(R (R Z4807 u8 8) u72 72),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u37 Z1970 37),Z6223,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,(R Z7004 u99 99),Z2847,Z2847⟩⟩,⟨⟨(R u108 Z600 108),Z3823,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1238,Z5062,Z1238,Z1238⟩,⟨(R u108 Z2268 108),Z6471,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,⟨(R u91 Z1422 91),(R Z5495 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2414,(R (R Z6696 u52 52) u116 116),Z2414,Z2414⟩,⟨Z3265,Z7406,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z161,Z3464,Z7679,Z161⟩,⟨Z936,(R Z4660 u56 56),Z936,Z936⟩,⟨(R u34 Z1726 34),(R Z6068 u99 99),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R u101 Z2729 101),Z6881,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z488,Z3692,Z488,Z488⟩,⟨Z1133,(R (R Z4849 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u57 Z2070 57),(R Z6319 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7027 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u77 Z656 77),Z3866,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5144 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6578 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z3118 57),Z7190,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z784,Z4280,Z784,Z784⟩,⟨(R u30 Z1505 30),(R Z5728 u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2444,Z6733,Z2444,Z2444⟩,⟨Z3294,(R Z7460 u99 99),Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R Z7503 u99 99),(R u65 Z21 65)⟩,⟨Z826,Z4436,Z826,Z826⟩,⟨(R u27 Z1560 27),(R Z5849 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2488,(R Z6784 u99 99),Z2488,Z2488⟩⟩,⟨⟨(R Z272 u38 38),Z3545,(R (R (R Z7791 u52 52) u99 99) u116 116),(R Z272 u38 38)⟩,⟨Z1001,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1001,Z1001⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R Z6136 u99 99),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2791,Z6914,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z544 91),Z3749,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1181,(R (R Z4887 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2156 108),(R Z6365 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2948 57),Z7076,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u77 Z699 77),(R (R Z4004 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1372 27),Z5192,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2355 u38 38),(R (R (R Z6615 u52 52) u104 104) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3192,(R (R Z7234 u52 52) u116 116),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R Z7543 u104 104),(R u1 Z41 1)⟩,⟨Z890,Z4528,Z890,Z890⟩,⟨(R u91 Z1598 91),(R Z5999 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2559,Z6823,Z2559,Z2559⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3591,(R (R (R Z7813 u52 52) u104 104) u116 116),(R (R Z349 u69 69) u72 72)⟩,⟨(R Z1039 u116 116),(R (R Z4772 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1901 101),(R Z6201 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2821,(R (R Z6955 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z582,Z3787,Z582,Z582⟩,⟨Z1212,Z4922,Z1212,Z1212⟩,⟨(R u108 Z2256 108),Z6391,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z7115,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z742,Z4064,Z742,Z742⟩,⟨(R u91 Z1393 91),(R Z5404 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2388,Z6666,Z2388,Z2388⟩,⟨Z3239,Z7280,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,(R Z7655 u99 99),(R u1 Z99 1)⟩,⟨Z920,Z4592,Z920,Z920⟩,⟨Z1649,Z6032,Z1649,Z1649⟩,⟨(R Z2618 u52 52),(R Z6861 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z469,Z3642,Z7848,Z469⟩,⟨(R u30 Z1110 30),(R (R Z4826 u8 8) u72 72),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1974 37),Z6293,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2855,(R Z7008 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z605,Z3835,Z605,Z605⟩,⟨(R Z1248 u72 72),Z5072,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2272 108),(R (R Z6478 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7159 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u77 Z763 77),Z4160,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u91 Z1426 91),(R Z5568 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2427,Z6702,Z2427,Z2427⟩,⟨Z3271,(R Z7426 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3471,(R (R Z7684 u52 52) u116 116),(R Z166 u8 8)⟩,⟨(R u27 Z954 27),Z4676,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6082,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u101 Z2738 101),Z6889,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z499,Z3707,Z499,Z499⟩,⟨(R Z1147 u94 94),(R (R Z4856 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u121 Z2093 121),Z6329,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),(R (R Z7031 u52 52) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z3881,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u30 Z1324 30),Z5162,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u101 Z2316 101),(R (R (R Z6586 u52 52) u99 99) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3138 121),(R (R Z7198 u52 52) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z793,Z4308,Z793,Z793⟩,⟨(R u30 Z1512 30),(R Z5748 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2451,Z6742,Z2451,Z2451⟩,⟨Z3299,(R Z7465 u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R (R Z7508 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z830,(R Z4456 u56 56),Z830,Z830⟩,⟨(R u27 Z1570 27),Z5878,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u57 Z2499 57),Z6791,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3551,(R Z7795 u99 99),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1013 u52 52),(R (R Z4753 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),(R (R Z6153 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2795,Z6934,Z2795,Z2795⟩⟩,⟨⟨(R u91 Z554 91),Z3760,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1186 85),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2181,(R Z6371 u104 104),Z2181,Z2181⟩,⟨(R u57 Z2952 57),Z7083,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u77 Z706 77),(R (R Z4016 u8 8) u72 72),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1379 91),Z5215,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2368,(R Z6619 u104 104),Z2368,Z2368⟩,⟨Z3201,(R Z7260 u99 99),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3378,(R (R Z7553 u52 52) u116 116),(R u34 (R u1 Z45 1) 34)⟩,⟨Z901,Z4544,Z901,Z901⟩,⟨Z1615,(R (R Z6013 u52 52) u116 116),Z1615,Z1615⟩,⟨Z2574,Z6827,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z415 1),Z3602,(R Z7817 u104 104),(R u1 Z415 1)⟩,⟨(R u85 Z1073 85),(R (R Z4792 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 Z1941 101),Z6213,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2830 u56 56),(R Z6973 u99 99),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z589 u44 44),Z3810,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4975 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),(R Z6457 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z2999,(R Z7140 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,⟨(R u27 Z1398 27),Z5441,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2395,Z6683,Z2395,Z2395⟩,⟨Z3251,Z7285,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3432,(R Z7662 u104 104),(R u65 Z115 65)⟩,⟨Z927,(R Z4608 u56 56),Z927,Z927⟩,⟨(R Z1653 u94 94),Z6044,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6871,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨Z475,Z3661,Z475,Z475⟩,⟨Z1114,(R (R Z4836 u8 8) u72 72),Z1114,Z1114⟩,⟨(R (R Z2009 u99 99) u104 104),Z6301,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨Z2887,(R Z7013 u104 104),Z2887,Z2887⟩⟩,⟨⟨(R u108 Z609 108),Z3854,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1252 u72 72),(R Z5098 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2276,Z6484,Z2276,Z2276⟩,⟨(R u108 Z3097 108),Z7164,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z768,Z4180,Z768,Z768⟩,⟨Z1447,(R Z5649 u56 56),Z1447,Z1447⟩,⟨Z2432,Z6719,Z2432,Z2432⟩,⟨Z3280,Z7431,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3483,(R (R Z7773 u99 99) u104 104),(R Z188 u72 72)⟩,⟨(R u91 Z971 91),Z4692,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1773,(R (R Z6086 u52 52) u116 116),Z1773,Z1773⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6896,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z507,Z3715,Z507,Z507⟩,⟨Z1156,(R (R Z4862 u8 8) u72 72),Z1156,Z1156⟩,⟨Z2117,(R (R Z6335 u52 52) u116 116),Z2117,Z2117⟩,⟨(R u121 Z2934 121),Z7036,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z671,Z3885,Z671,Z671⟩,⟨Z1353,Z5171,Z1353,Z1353⟩,⟨Z2329,(R Z6592 u99 99),Z2329,Z2329⟩,⟨(R u121 Z3150 121),Z7203,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z800,Z4329,Z800,Z800⟩,⟨(R u30 Z1516 30),(R Z5770 u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2461 u44 44),Z6746,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3305,(R (R Z7475 u52 52) u116 116),Z3305,Z3305⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3311,Z7480,(R u1 Z6 1)⟩,⟨Z809,Z4380,Z809,Z809⟩,⟨(R u30 Z1522 30),(R Z5785 u56 56),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u108 Z2468 108),Z6759,(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R Z193 u72 72),Z3496,(R Z7784 u99 99),(R Z193 u72 72)⟩,⟨(R u91 Z982 91),(R Z4716 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1789 u33 33),Z6094,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6903,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z512,Z3722,Z512,Z512⟩,⟨(R Z1170 u21 21),(R (R Z4867 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u34 Z2135 34),Z6340,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2940 121),Z7048,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z686,(R (R Z3976 u8 8) u72 72),Z686,Z686⟩,⟨(R Z1358 u94 94),Z5177,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2342,(R Z6605 u104 104),Z2342,Z2342⟩,⟨Z3172,(R (R Z7211 u52 52) u116 116),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3347,(R Z7534 u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z866 65),Z4484,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1585 91),Z5973,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2525 121),Z6801,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z323 u8 8),Z3569,(R Z7806 u104 104),(R Z323 u8 8)⟩,⟨Z1026,(R (R Z4758 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u101 Z1891 101),Z6173,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,Z6944,Z2801,Z2801⟩⟩,⟨⟨Z565,Z3774,Z565,Z565⟩,⟨Z1193,(R (R Z4903 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2203 108),Z6384,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2973 121),(R (R Z7091 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4032 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1384 91),Z5297,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2377,(R Z6628 u104 104),Z2377,Z2377⟩,⟨(R Z3209 u94 94),(R Z7267 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3386,Z7559,(R u65 Z67 65)⟩,⟨Z908,Z4564,Z908,Z908⟩,⟨(R u30 Z1622 30),Z6019,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6853 u99 99),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z3620,(R (R Z7838 u52 52) u116 116),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4802 u8 8) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1961 37),(R (R Z6220 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,Z6979,Z2840,Z2840⟩⟩,⟨⟨(R u108 Z595 108),Z3817,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1232,(R Z5032 u56 56),Z1232,Z1232⟩,⟨(R u108 Z2265 108),(R Z6463 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u77 Z754 77),Z4112,(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u27 Z1403 27),Z5481,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2406,(R (R Z6693 u52 52) u116 116),Z2406,Z2406⟩,⟨Z3262,Z7399,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3439,(R (R Z7674 u52 52) u116 116),(R Z139 u99 99)⟩,⟨Z933,(R Z4636 u56 56),Z933,Z933⟩,⟨(R Z1658 u94 94),(R Z6065 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u37 Z2708 37),(R (R Z6878 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z483,Z3689,Z483,Z483⟩,⟨(R u85 Z1127 85),(R (R Z4846 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6316 u99 99),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7024,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u77 Z647 77),Z3862,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5123 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6570 u99 99) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3111 57),(R (R Z7169 u52 52) u116 116),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z780,Z4256,Z780,Z780⟩,⟨(R u85 (R u77 Z1493 77) 85),(R Z5713 u56 56),(R u85 (R u77 Z1493 77) 85),(R u85 (R u77 Z1493 77) 85)⟩,⟨Z2438,Z6728,Z2438,Z2438⟩,⟨Z3291,(R (R (R Z7457 u52 52) u99 99) u116 116),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3315,(R (R Z7484 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z822,Z4424,Z822,Z822⟩,⟨(R u27 Z1554 27),Z5829,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2477,Z6763,Z2477,Z2477⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3514,(R Z7788 u99 99),(R (R Z269 u8 8) u38 38)⟩,⟨Z992,(R (R Z4736 u8 8) u72 72),Z992,Z992⟩,⟨(R u34 Z1822 34),Z6114,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6911,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u27 Z528 27),Z3743,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u85 Z1177 85),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2147 108),Z6344,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2945 121),Z7068,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u30 Z690 30),(R (R Z3992 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1367 27),(R Z5189 u56 56),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2351 u38 38),(R Z6612 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u30 Z3178 30),(R Z7230 u104 104),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,(R Z7540 u104 104),(R u1 Z38 1)⟩,⟨Z884,Z4516,Z884,Z884⟩,⟨(R u91 Z1592 91),(R Z5994 u99 99),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u34 Z2547 34),Z6805,(R u34 Z2547 34),(R u34 Z2547 34)⟩⟩,⟨⟨Z346,Z3577,(R Z7810 u104 104),Z346⟩,⟨Z1036,(R (R Z4765 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u101 Z1896 101),(R Z6197 u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2805,(R Z6951 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z576,Z3783,Z576,Z576⟩,⟨Z1202,Z4911,Z1202,Z1202⟩,⟨(R u108 Z2253 108),(R (R Z6388 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z7112,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z732,(R (R Z4044 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1389 91),Z5375,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2381,(R (R Z6658 u52 52) u116 116),Z2381,Z2381⟩,⟨Z3225,(R Z7271 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3403,Z7564,(R u1 Z90 1)⟩,⟨Z913,Z4580,Z913,Z913⟩,⟨Z1640,Z6023,Z1640,Z1640⟩,⟨Z2606,(R Z6858 u104 104),Z2606,Z2606⟩⟩,⟨⟨Z460,Z3637,(R (R Z7844 u52 52) u116 116),Z460⟩,⟨Z1107,(R (R (R Z4809 u8 8) u56 56) u72 72),Z1107,Z1107⟩,⟨(R u37 Z1971 37),Z6224,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2850,(R (R (R Z7005 u52 52) u99 99) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z602,Z3824,Z602,Z602⟩,⟨Z1240,Z5065,Z1240,Z1240⟩,⟨(R u108 Z2269 108),Z6473,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,(R Z7150 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z759,Z4148,Z759,Z759⟩,⟨(R u91 Z1423 91),(R Z5505 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2416,(R (R Z6697 u52 52) u116 116),Z2416,Z2416⟩,⟨Z3267,(R (R Z7407 u52 52) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3465,Z7680,(R Z162 u8 8)⟩,⟨(R u27 Z938 27),Z4664,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u34 Z1732 34),(R Z6070 u104 104),(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨(R u101 Z2732 101),Z6882,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z491,Z3694,Z491,Z491⟩,⟨Z1134,(R (R Z4852 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u57 Z2074 57),(R Z6320 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2920 57),Z7028,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u77 Z660 77),Z3868,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5146,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6582 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3132 121),(R Z7193 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z787,Z4292,Z787,Z787⟩,⟨(R u30 Z1507 30),(R Z5734 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2445,Z6734,Z2445,Z2445⟩,⟨Z3295,(R Z7462 u104 104),Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7504 u104 104),(R u65 Z22 65)⟩,⟨(R Z827 u72 72),Z4440,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1564 27),(R Z5858 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u57 Z2490 57),(R Z6785 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z293,Z3546,(R (R (R Z7792 u52 52) u99 99) u116 116),Z293⟩,⟨Z1003,(R (R Z4749 u8 8) u72 72),Z1003,Z1003⟩,⟨(R u37 Z1879 37),(R Z6138 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2792,Z6915,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z546 91),Z3750,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1182,(R (R (R Z4890 u8 8) u56 56) u72 72),Z1182,Z1182⟩,⟨(R u108 Z2159 108),(R Z6366 u99 99),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2949 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u77 Z701 77),(R (R Z4008 u8 8) u72 72),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u27 Z1374 27),Z5198,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2358,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2358,Z2358⟩,⟨Z3195,Z7235,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3373,(R Z7544 u104 104),(R u34 (R u1 Z42 1) 34)⟩,⟨Z894,Z4532,Z894,Z894⟩,⟨Z1606,(R Z6000 u104 104),Z1606,Z1606⟩,⟨(R u34 Z2560 34),Z6824,(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3593,(R (R (R Z7814 u52 52) u104 104) u116 116),(R (R Z350 u69 69) u72 72)⟩,⟨(R Z1040 u116 116),(R (R Z4782 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6203 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2824,Z6956,Z2824,Z2824⟩⟩,⟨⟨Z586,Z3789,Z586,Z586⟩,⟨(R Z1222 u8 8),Z4927,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2257 108),Z6392,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z7116,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z744,Z4072,Z744,Z744⟩,⟨Z1394,Z5421,Z1394,Z1394⟩,⟨Z2389,Z6668,Z2389,Z2389⟩,⟨Z3240,Z7282,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3415,(R (R (R Z7656 u52 52) u99 99) u116 116),(R u1 Z100 1)⟩,⟨Z921,Z4596,Z921,Z921⟩,⟨Z1650,Z6033,Z1650,Z1650⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6862 u104 104),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨Z471,Z3644,(R (R Z7849 u52 52) u116 116),Z471⟩,⟨Z1111,(R (R Z4827 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1998 101),Z6294,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2856,(R Z7010 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u108 Z606 108),Z3839,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1249,Z5089,Z1249,Z1249⟩,⟨(R u108 Z2273 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7160,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u77 Z764 77),Z4161,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u91 Z1427 91),(R Z5604 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,Z6713,Z2429,Z2429⟩,⟨Z3274,Z7428,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3472,(R (R Z7770 u99 99) u104 104),(R Z167 u8 8)⟩,⟨(R u91 Z964 91),(R Z4680 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6083,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u101 Z2740 101),(R Z6892 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z501,Z3708,Z501,Z501⟩,⟨Z1148,(R (R Z4857 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z6332,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z3882,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1331,Z5163,Z1331,Z1331⟩,⟨(R u101 (R u77 Z2317 77) 101),(R (R (R Z6587 u52 52) u99 99) u116 116),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,⟨(R u121 Z3142 121),Z7199,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z796,Z4312,Z796,Z796⟩,⟨(R u30 Z1513 30),(R Z5749 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2455,Z6743,Z2455,Z2455⟩,⟨Z3301,(R Z7466 u104 104),Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7509,(R u65 Z27 65)⟩,⟨(R u1 Z840 1),Z4460,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u27 Z1571 27),Z5954,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2511 u33 33),Z6794,(R Z2511 u33 33),(R Z2511 u33 33)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3563,(R Z7796 u99 99),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1014 u52 52),(R (R Z4754 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1886 37),(R (R Z6154 u52 52) u116 116),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2796,(R Z6937 u99 99),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z555 91),Z3761,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1187 85),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2188,(R Z6372 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2953 57),(R Z7086 u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z708,(R (R Z4020 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1380 91),Z5221,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2369,(R Z6620 u104 104),Z2369,Z2369⟩,⟨Z3205,(R (R (R Z7261 u52 52) u99 99) u116 116),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,Z7554,(R u65 Z62 65)⟩,⟨Z904,Z4548,Z904,Z904⟩,⟨(R u30 Z1617 30),(R (R Z6014 u52 52) u116 116),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2585,(R (R Z6848 u99 99) u104 104),Z2585,Z2585⟩⟩,⟨⟨(R Z429 u13 13),Z3603,(R (R Z7833 u52 52) u116 116),(R Z429 u13 13)⟩,⟨(R u85 Z1079 85),(R (R Z4793 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R (R Z1957 u98 98) u104 104),Z6214,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2831 u56 56),(R Z6974 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z590 u44 44),Z3811,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5005,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),(R Z6459 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7141 u52 52) u99 99) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z750 u13 13),Z4088,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u27 Z1399 27),(R Z5460 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2398,(R (R Z6689 u52 52) u116 116),Z2398,Z2398⟩,⟨Z3257,Z7286,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3433,(R (R (R Z7663 u52 52) u104 104) u116 116),(R u65 Z116 65)⟩,⟨Z929,Z4616,Z929,Z929⟩,⟨(R Z1654 u94 94),Z6046,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2646 u99 99),Z6873,(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨Z478,Z3663,Z478,Z478⟩,⟨(R u30 Z1115 30),(R (R Z4838 u8 8) u72 72),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2016,Z6304,Z2016,Z2016⟩,⟨Z2889,(R Z7014 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u108 Z610 108),Z3858,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1253 u72 72),Z5100,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u37 Z2278 37),Z6485,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3100 u116 116),Z7165,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z770,Z4188,Z770,Z770⟩,⟨(R (R Z1473 u13 13) u21 21),(R Z5659 u56 56),(R (R Z1473 u13 13) u21 21),(R (R Z1473 u13 13) u21 21)⟩,⟨Z2433,(R Z6722 u99 99),Z2433,Z2433⟩,⟨Z3283,Z7432,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3489,(R (R Z7774 u99 99) u104 104),(R Z189 u72 72)⟩,⟨(R u91 Z973 91),(R Z4696 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1785,(R (R Z6087 u52 52) u116 116),Z1785,Z1785⟩,⟨Z2753,(R (R Z6897 u52 52) u116 116),Z2753,Z2753⟩⟩,⟨⟨Z508,Z3716,Z508,Z508⟩,⟨Z1157,(R (R Z4863 u8 8) u72 72),Z1157,Z1157⟩,⟨(R u34 Z2122 34),(R (R Z6336 u52 52) u116 116),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2935 121),Z7039,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z682,Z3887,Z682,Z682⟩,⟨(R Z1354 u94 94),Z5172,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2332,(R Z6594 u99 99),Z2332,Z2332⟩,⟨Z3155,(R Z7206 u99 99),Z3155,Z3155⟩⟩,⟨⟨(R Z801 u8 8),Z4332,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u30 Z1518 30),Z5773,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u108 Z2462 108),Z6750,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3306,Z7476,Z3306,Z3306⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40544 ok40544)
