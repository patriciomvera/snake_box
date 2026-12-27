import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841393) (lf 1062939679261016100) (lf 57349)) (node (lf 125906229436549) (lf 954870334661230632) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 9150666019036560490540) (lf 581699) (lf 581699)) (node (lf 15504023779) (lf 135804451029084) (lf 15504023779) (lf 15504023779))) (node (node (lf 11342651527) (lf 3440927) (lf 120954869743658) (lf 11342651527)) (node (lf 129754989961356) (lf 1008916280780783688) (lf 129754989961356) (lf 129754989961356)) (node (lf 15906480269) (lf 9371981927318366765128) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930661) (lf 108861046964236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3293521) (lf 999907977518104646) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 1008893188419354654) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9003002017000365523092) (lf 135799618797588) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8657969233) (lf 882783600880680974) (lf 8657969233) (lf 8657969233))) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 11658630518499585720364) (lf 1144050655263965304) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1567320846489067610) (lf 12013535274) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16712114361) (lf 8191345242015231868948) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1335429) (lf 70926621089857) (lf 891802894763343908) (lf 1335429)) (node (lf 11745419427) (lf 1008913530458210348) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 9371954891426951331886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568224772871192612) (lf 6936642381429482881036) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 147335430619140) (lf 3162411) (lf 108864268189756) (lf 147335430619140)) (node (lf 130854635823270) (lf 1008923977362178134) (lf 130854635823270) (lf 130854635823270)) (node (lf 14966972559) (lf 9372081032898448162936) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091565) (lf 8707863078881247084556) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546503) (lf 3244381) (lf 15838576720) (lf 10671546503)) (node (lf 1515577) (lf 900814493943660588) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 882803943590625306) (lf 16711868629) (lf 16711868629)) (node (lf 2007251) (lf 8707854072781503954958) (lf 2007251) (lf 2007251))) (node (node (lf 122606218076303) (lf 878296495538143256) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557073053) (lf 9371846796239801221150) (lf 106115557073053) (lf 106115557073053)) (node (lf 9298154428528259072156) (lf 999906881429028932) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816731) (lf 8707601877799440515098) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2483200005) (lf 3358983) (lf 1062939680603734052) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 1144021519413788718) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 8855301948771138011194) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 693631317019148300) (lf 1892455) (lf 1892455))) (node (node (lf 13892968591) (lf 3359031) (lf 990899676335702084) (lf 13892968591)) (node (lf 1369155863667130408) (lf 1080989262411497539) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 14295916691) (lf 666610818162524174) (lf 14295916691) (lf 14295916691)) (node (lf 69826438324271) (lf 8781316789903305113614) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 50031738740763) (lf 3359079) (lf 14899216478) (lf 50031738740763)) (node (lf 12953526425) (lf 1144009973333737518) (lf 12953526425) (lf 12953526425)) (node (lf 16711753881) (lf 891811143516471332) (lf 16711753881) (lf 16711753881)) (node (lf 8121131093) (lf 6936714443421567451156) (lf 8121131093) (lf 8121131093))) (node (node (lf 1297089473536049176) (lf 107214867234874) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 4228341807) (lf 9298275998224501112872) (lf 4228341807) (lf 4228341807)) (node (lf 105785658223678075989245982) (lf 1112510067527876678) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 114852675792889672658288700) (lf 107762474844186) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 990900775847247914) (lf 4764852231)) (node (lf 4094009381) (lf 1135014320964337722) (lf 4094009381) (lf 4094009381)) (node (lf 1925325) (lf 9371954901322555981888) (lf 1925325) (lf 1925325)) (node (lf 7315742763) (lf 1071933684510441484) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 13154385988) (lf 7748434236364146507923)) (node (lf 93091568007182266614972436) (lf 810733705034629144) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804051) (lf 16577052686) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017742) (lf 891790796242894862) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86322065875085) (lf 3482023) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221082) (lf 1144019868938387520) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8255135771) (lf 108863664209962) (lf 8255135771) (lf 8255135771)) (node (lf 16443547829) (lf 7305793440084505690132) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528894341157) (lf 878296495940796446) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (node (lf 6510338141) (lf 974928) (lf 6510338141) (lf 6510338141)) (node (lf 2089087) (lf 8191345245313766752282) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548869) (lf 70927023808609) (lf 8781496945983028166692) (lf 548869)) (node (lf 8412526037914533249156) (lf 1080971124227833896) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630403) (lf 9372080991117006307372) (lf 1630403) (lf 1630403)) (node (lf 15772442787) (lf 122057804218462) (lf 15772442787) (lf 15772442787))) (node (node (lf 1384601) (lf 3244321) (lf 122054381387818) (lf 1384601)) (node (lf 4228243499) (lf 1117002671837872200) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 8855446078252865290324) (lf 7449747535) (lf 7449747535)) (node (lf 13429788193594314408036) (lf 990868890010124300) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822230220957885309074) (lf 3375445) (lf 8781713137456840015942) (lf 7822230220957885309074)) (node (lf 1515671) (lf 783718704608559144) (lf 1515671) (lf 1515671)) (node (lf 12618104422856248672278) (lf 16577101844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1974510) (lf 108861181181966) (lf 1974510) (lf 1974510))) (node (node (lf 6375596059) (lf 3441021) (lf 6375596059) (lf 6375596059)) (node (lf 11658900736126696718380) (lf 7895981169550786134046) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 123709890977949) (lf 891816085010481203) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615723) (lf 122055723565076) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335431) (lf 116061638510494949099438144) (lf 1062939679261327396) (lf 1335431)) (node (lf 15503515783) (lf 1080971124496269356) (lf 15503515783) (lf 15503515783)) (node (lf 56630687899719) (lf 8264979113515059462196) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307497681061) (lf 8191020978444014092300) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 11611119757) (lf 3326251) (lf 12617121852) (lf 11611119757)) (node (lf 3154485289) (lf 1135024766928781398) (lf 3154485289) (lf 3154485289)) (node (lf 12396716473473078771784) (lf 1112497969007476748) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 130307497500845) (lf 130851279847436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1253401) (lf 3162463) (lf 129750962896976) (lf 1253401)) (node (lf 8120639541) (lf 1116987276057837612) (lf 8120639541) (lf 8120639541)) (node (lf 15101255833) (lf 98416626106394) (lf 15101255833) (lf 15101255833)) (node (lf 2023635) (lf 8781650056275731136526) (lf 2023635) (lf 2023635))) (node (node (lf 855771350710796430) (lf 1026927927625547800) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971885) (lf 9371954882630858309662) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690034719) (lf 13154312260) (lf 53332690034719) (lf 53332690034719)) (node (lf 9372081034554964132026) (lf 84667764391962) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1220741) (lf 3522823) (lf 12616957994) (lf 1220741)) (node (lf 90068884532267569981440010) (lf 954870335466537012) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1646789) (lf 9298167921729048674362) (lf 1646789) (lf 1646789)) (node (lf 13208400238163494748198) (lf 8191093036038052151308) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1204243) (lf 3506487) (lf 1071964470836330564) (lf 1204243)) (node (lf 483379) (lf 1144039662764933220) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 846775145766289422) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567638062) (lf 7231817309306648477710) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10404369013426299748362) (lf 3506535) (lf 130857722298476) (lf 10404369013426299748362)) (node (lf 16711622809) (lf 864793393506025530) (lf 16711622809) (lf 16711622809)) (node (lf 1117010369560772760) (lf 990890335318802468) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389566517) (lf 8707601874500905631764) (lf 8389566517) (lf 8389566517))) (node (node (lf 2885984291) (lf 117660831678550) (lf 2885984291) (lf 2885984291)) (node (lf 8523341871) (lf 7379481350381815316524) (lf 8523341871) (lf 8523341871)) (node (lf 140202699612319) (lf 13288529990) (lf 140202699612319) (lf 140202699612319)) (node (lf 139105067180221) (lf 891797393983979546) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1171591) (lf 3277077) (lf 1071965570347876394) (lf 1171591)) (node (lf 7315365933) (lf 963877535526600768) (lf 7315365933) (lf 7315365933)) (node (lf 1925327) (lf 9298239982621621616704) (lf 1925327) (lf 1925327)) (node (lf 7181459499) (lf 8781496932788888633356) (lf 7181459499) (lf 7181459499))) (node (node (lf 10182836929063844724740) (lf 3342661) (lf 13288210502) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 6420241640352802766872) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 806229005626982420) (lf 121510330785941) (lf 121510330785941)) (node (lf 9372026984762097385646) (lf 9529802766) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 121506572230797) (lf 3473779) (lf 121506572230797) (lf 121506572230797)) (node (lf 1126004372998078618) (lf 1026937273742819412) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853147) (lf 16576544810) (lf 14832853147) (lf 14832853147)) (node (lf 1040503) (lf 8781532965983954173972) (lf 1040503) (lf 1040503))) (node (node (lf 95119098552483) (lf 954870333990141982) (lf 95119098552483) (lf 95119098552483)) (node (lf 8657575997) (lf 8265042159511796252716) (lf 8657575997) (lf 8657575997)) (node (lf 70925010313297) (lf 129750358917200) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634616894) (lf 122056126218266) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 548871) (lf 70927023611969) (lf 107763145932836) (lf 548871)) (node (lf 3154452519) (lf 878297596391964716) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 8265006131814288850990) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162520101) (lf 1466496) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 106507) (lf 3227941) (lf 1071986461069115434) (lf 106507)) (node (lf 7449468967) (lf 1144024269602144328) (lf 7449468967) (lf 7449468967)) (node (lf 5302181903) (lf 9298240000213807661152) (lf 5302181903) (lf 5302181903)) (node (lf 13429788193594314358828) (lf 1071933684510752780) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2080579607) (lf 3359063) (lf 14764703824) (lf 2080579607)) (node (lf 1466519) (lf 1026913084487008296) (lf 1466519) (lf 1466519)) (node (lf 14430134471) (lf 135799619190804) (lf 14430134471) (lf 14430134471)) (node (lf 958515) (lf 990869989521752078) (lf 958515) (lf 958515))) (node (node (lf 6375596047) (lf 3408255) (lf 6375596047) (lf 6375596047)) (node (lf 139101174472891) (lf 8264925058224903012382) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103322218701) (lf 12616958003) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833435) (lf 130851816718356) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1335443) (lf 3227907) (lf 120957285662756) (lf 1335443)) (node (lf 1333096278779019300) (lf 878300895061114926) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 98531217785703672605851654) (lf 8855301945472603127860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497435301) (lf 666609719254876172) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3309873) (lf 130854501072956) (lf 1171471)) (node (lf 7583686697) (lf 1080987063388209219) (lf 7583686697) (lf 7583686697)) (node (lf 1513271053890756680) (lf 1112510063635562508) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 9298240007368015970476) (lf 5682263785514463297550) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893333) (lf 3342687) (lf 8781650099156684619868) (lf 10268893333)) (node (lf 3825541145) (lf 864786796436258862) (lf 3825541145) (lf 3825541145)) (node (lf 16711950549) (lf 10335182874) (lf 16711950549) (lf 16711950549)) (node (lf 2056371) (lf 8781713106670514438158) (lf 2056371) (lf 2056371))) (node (node (lf 999903581552427150) (lf 1144021517937393688) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697964) (lf 8855301938875533361192) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 69825364451415) (lf 1112519962998456388) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727731888189) (lf 1062934181702877210) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 11074117765) (lf 3260685) (lf 107757508788266) (lf 11074117765)) (node (lf 3020251149) (lf 1116999922052169780) (lf 3020251149) (lf 3020251149)) (node (lf 647179) (lf 8265096213702441074752) (lf 647179) (lf 647179)) (node (lf 1108016365720846502) (lf 846753699786473484) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5570256915) (lf 3440955) (lf 8781641078763290329156) (lf 5570256915)) (node (lf 1532083) (lf 1144040762276560998) (lf 1532083) (lf 1532083)) (node (lf 46734814781461) (lf 891790799531458574) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090799) (lf 84671925010446) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407194837147) (lf 3260781) (lf 120407194837147) (lf 120407194837147)) (node (lf 67624059232283) (lf 1116994972639232058) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376104027) (lf 11006828580) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 999880487445282836) (lf 16980582645) (lf 16980582645))) (node (node (lf 11208532131) (lf 126456924700774) (lf 11208532131) (lf 11208532131)) (node (lf 17114341567) (lf 7084360466799689891884) (lf 17114341567) (lf 17114341567)) (node (lf 8265145767599913156766) (lf 108863664685126) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664395965) (lf 8781541976481743814682) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10134610055) (lf 3490073) (lf 655402) (lf 10134610055)) (node (lf 59927477723149) (lf 1035935129564659776) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794187) (lf 9372081002112122585152) (lf 1794187) (lf 1794187)) (node (lf 16846266603) (lf 8191237151226128269324) (lf 16846266603) (lf 16846266603))) (node (node (lf 86321931657363) (lf 3195211) (lf 8191345269503022563398) (lf 86321931657363)) (node (lf 9002857885867424759972) (lf 8855301930079440338968) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832803989) (lf 98416223141908) (lf 14832803989) (lf 14832803989)) (node (lf 62129856946257) (lf 7305757407988951777294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121508719730837) (lf 3375481) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 1144031963566293078) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569883) (lf 122052099334186) (lf 14698569883) (lf 14698569883)) (node (lf 2089207) (lf 8781541973183208931348) (lf 2089207) (lf 2089207))) (node (node (lf 125906229436579) (lf 1135014319085289502) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115624304824) (lf 9371909854331165917228) (lf 106115624304824) (lf 106115624304824)) (node (lf 12987084341976450695248) (lf 8590590003) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 140204578693311) (lf 130852219371546) (lf 140204578693311) (lf 140204578693311))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889525345) (lf 891802891542118436) (lf 77978150488493595035746308)) (node (lf 11342766243) (lf 878307491996762156) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 9371846805035894243374) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930162274341) (lf 639588118269378572) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1155211) (lf 3375401) (lf 8781532987974186729532) (lf 1155211)) (node (lf 91277957943849737030778894) (lf 1080980471888609364) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14966972615) (lf 9372081019704308629600) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091621) (lf 8707854071681992327180) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10671562903) (lf 3490135) (lf 14898937936) (lf 10671562903)) (node (lf 1368215) (lf 783720903631814700) (lf 1368215) (lf 1368215)) (node (lf 118211661586583) (lf 84670381637658) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 1071934784022380558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86441664369572064459407374) (lf 3211649) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 7379562407478526738462) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344076) (lf 891820490371940420) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599019) (lf 7305649328194964455450) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1089541) (lf 3326211) (lf 129753378816036) (lf 1089541)) (node (lf 32438747504683) (lf 1026927929101942830) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 8855446060660679245876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1062975421309026468) (lf 8191048000041778364428) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 9961593105864873598986) (lf 3424565) (lf 8191246189211708604484) (lf 9961593105864873598986)) (node (lf 7583834153) (lf 1135030260728823904) (lf 7583834153) (lf 7583834153)) (node (lf 6107619411) (lf 16577036300) (lf 6107619411) (lf 6107619411)) (node (lf 62129856929839) (lf 7305577264003856629774) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1253525) (lf 3375461) (lf 14764998748) (lf 1253525)) (node (lf 12416622761) (lf 1026916383021891630) (lf 12416622761) (lf 12416622761)) (node (lf 16711852185) (lf 98417296883748) (lf 16711852185) (lf 16711852185)) (node (lf 9224480056518695862450) (lf 7231817312605183361044) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6510092313) (lf 95667981738030) (lf 6510092313) (lf 6510092313)) (node (lf 9298023808193998979228) (lf 8855446054063609479208) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 105785658228184424664186958) (lf 108863664291910) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68727329366109) (lf 7305757414586021543962) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 1062957271447273514) (lf 13221798021)) (node (lf 59926403964965) (lf 954870335869190202) (lf 59926403964965) (lf 59926403964965)) (node (lf 12175328519692063621130) (lf 8855401031261475225664) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1925227) (lf 990868890009813004) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3309885) (lf 8781650085962545086532) (lf 14161191059)) (node (lf 33538930286613) (lf 1135043454868357240) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135043605) (lf 990890333842407438) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 738668409583337486) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 8043492070650799079562) (lf 3211631) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559963) (lf 1008911880117026880) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087635) (lf 103366105989162) (lf 6376087635) (lf 6376087635)) (node (lf 16980549861) (lf 7231970434992514236436) (lf 16980549861) (lf 16980549861))) (node (node (lf 55528894275619) (lf 138548935221372) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819226783) (lf 9297996777246626889772) (lf 12819226783) (lf 12819226783)) (node (lf 9371950412022486253726) (lf 122052099571763) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1139548161054572732) (lf 10335420442) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13356032135) (lf 3244315) (lf 999920069864292394) (lf 13356032135)) (node (lf 130304812884109) (lf 1135012668542779456) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480325) (lf 9150593976835685220424) (lf 15906480325) (lf 15906480325)) (node (lf 62129722712165) (lf 882782501369053196) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 117110136283283) (lf 3178833) (lf 990900778263347270) (lf 117110136283283)) (node (lf 466995) (lf 783713207050420254) (lf 466995) (lf 466995)) (node (lf 134705007206597) (lf 891811142442729492) (lf 134705007206597) (lf 134705007206597)) (node (lf 7584211025) (lf 882783597659455502) (lf 7584211025) (lf 7584211025))) (node (node (lf 990895282651873428) (lf 3473785) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221977645) (lf 1144037461124431968) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605909) (lf 2023466) (lf 68725718605909) (lf 68725718605909)) (node (lf 1693423836756623476) (lf 9932767252) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 125906229469349) (lf 878300894658461736) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953567416) (lf 9298167914032467279916) (lf 12953567416) (lf 12953567416)) (node (lf 6913040483) (lf 14764703795) (lf 6913040483) (lf 6913040483)) (node (lf 1148555360443547838) (lf 90165322530852) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 90117) (lf 70927023841377) (lf 7305757420083579682852) (lf 90117)) (node (lf 6641602578041397330052) (lf 1008913530189774888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 15369789603) (lf 14898937907) (lf 15369789603) (lf 15369789603))) (node (node (lf 1253509) (lf 3473695) (lf 14898937898) (lf 1253509)) (node (lf 1062952877763625100) (lf 1026930679290298440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695823) (lf 9372026963314640552008) (lf 1695823) (lf 1695823)) (node (lf 62129722662957) (lf 8707754992490189996044) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 3342673) (lf 129755660517446) (lf 117110136348821)) (node (lf 1515699) (lf 1026907586928869406) (lf 1515699) (lf 1515699)) (node (lf 1761367) (lf 990890334245060628) (lf 1761367) (lf 1761367)) (node (lf 16175186156) (lf 891790796914212878) (lf 16175186156) (lf 16175186156))) (node (node (lf 2080595991) (lf 3375485) (lf 2080595991) (lf 2080595991)) (node (lf 95509714830349899919687724) (lf 1144052854287220860) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1567320846287716436) (lf 16576938026) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 136905708437688) (lf 120956211920916) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1597573) (lf 70926620958785) (lf 990882084149657636) (lf 1597573)) (node (lf 15503515811) (lf 1026927928967725100) (lf 15503515811) (lf 15503515811)) (node (lf 8412670170696942895236) (lf 9298239972726016966702) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134604253569890156580) (lf 7305577262904345001996) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1206988890263601156) (lf 3195179) (lf 8707755018878469062716) (lf 1206988890263601156)) (node (lf 130853629116558) (lf 1026938375871692886) (lf 130853629116558) (lf 130853629116558)) (node (lf 16040714383) (lf 129754385539180) (lf 16040714383) (lf 16040714383)) (node (lf 132507057627309) (lf 8781650055176219508748) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14429708439) (lf 3277149) (lf 15972810832) (lf 14429708439)) (node (lf 4362543157) (lf 954857689472204844) (lf 4362543157) (lf 4362543157)) (node (lf 14430150809) (lf 891797393312735258) (lf 14430150809) (lf 14430150809)) (node (lf 2007219) (lf 990869991937769486) (lf 2007219) (lf 2007219))) (node (node (lf 122608365592731) (lf 878307490654584856) (lf 122608365592731) (lf 122608365592731)) (node (lf 139101174472877) (lf 8855446048566051340318) (lf 139101174472877) (lf 139101174472877)) (node (lf 9298167940976408625308) (lf 1112511166905303108) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816699) (lf 846761396367867930) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 882808885621522474) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 878304193998700596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512069) (lf 9298023806540972556346) (lf 13490512069) (lf 13490512069)) (node (lf 61029808365639) (lf 738667307521572876) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7600842271574514024582) (lf 3408183) (lf 999906875724660804) (lf 7600842271574514024582)) (node (lf 1369155863667114024) (lf 1080989267981631588) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14698602707) (lf 806229005224329230) (lf 14698602707) (lf 14698602707)) (node (lf 69826438291503) (lf 666610818766503950) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10404224882845061103626) (lf 3408231) (lf 8781713150650979549278) (lf 10404224882845061103626)) (node (lf 16711688377) (lf 837768497206870068) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867253227720) (lf 90165322604580) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8121131061) (lf 738671708118220820) (lf 8121131061) (lf 8121131061))) (node (node (lf 158336117375000) (lf 107215269888064) (lf 158336117375000) (lf 158336117375000)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 140202833862871) (lf 1112511167039520838) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672121417788) (lf 8707745992987516633114) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764917767) (lf 3522835) (lf 999907975236206634) (lf 4764917767)) (node (lf 3020201997) (lf 1144021520219095098) (lf 3020201997) (lf 3020201997)) (node (lf 1679499) (lf 8855464081656258527296) (lf 1679499) (lf 1679499)) (node (lf 7449960547) (lf 76974404222988) (lf 7449960547) (lf 7449960547))) (node (node (lf 1220629) (lf 3227973) (lf 1062957272789778500) (lf 1220629)) (node (lf 103916265447589) (lf 837755302798901272) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916741) (lf 1062947927880466446) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017710) (lf 78070694625294) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 103914386186389) (lf 3359091) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126004373065261234) (lf 1135017067730141256) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14967087323) (lf 135802974158890) (lf 14967087323) (lf 14967087323)) (node (lf 16443416757) (lf 882786896194338836) (lf 16443416757) (lf 16443416757))) (node (node (lf 88253503491431971867082756) (lf 878297595452440606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 532543) (lf 9150449846254446313516) (lf 532543) (lf 532543)) (node (lf 70925010329681) (lf 2023504) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023726687) (lf 120956614574106) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 90119) (lf 70927023808577) (lf 7305793448880598712356) (lf 90119)) (node (lf 8412526040113556504708) (lf 1116999921246863400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 7084360467899201519662) (lf 1728707) (lf 1728707)) (node (lf 8634112179769926238370) (lf 15839158380) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1646745) (lf 3277089) (lf 15838576682) (lf 1646745)) (node (lf 3154468879) (lf 1135017070347386952) (lf 3154468879) (lf 3154468879)) (node (lf 5436465167) (lf 8855446079352376918102) (lf 5436465167) (lf 5436465167)) (node (lf 13429734148749317144620) (lf 999876089399083020) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230218758660702340) (lf 3391829) (lf 1062958372301406278) (lf 7822230218758660702340)) (node (lf 2023609) (lf 837761900137103400) (lf 2023609) (lf 2023609)) (node (lf 12618104419007622332438) (lf 1062947928283119636) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1974508) (lf 8707754993589701623822) (lf 1974508) (lf 1974508))) (node (node (lf 2080563215) (lf 3539325) (lf 2080563215) (lf 2080563215)) (node (lf 106115557187765) (lf 8264916051025648255006) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103053766813) (lf 891816092325429308) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 8707863083279293595668) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597575) (lf 116061638501487749844697152) (lf 1071946878650286116) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1116999921515298860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47833655336967) (lf 9297996781644673400884) (lf 47833655336967) (lf 47833655336967)) (node (lf 125909316706469) (lf 81373255860236) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 13758603405) (lf 3440943) (lf 120958896275516) (lf 13758603405)) (node (lf 4362461229) (lf 1144031966183538774) (lf 4362461229) (lf 4362461229)) (node (lf 1513262256791076936) (lf 98415686582284) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007368016167116) (lf 9396289548) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1677910037) (lf 3211615) (lf 130850474541136) (lf 1677910037)) (node (lf 4362543145) (lf 1135001674567352364) (lf 4362543145) (lf 4362543145)) (node (lf 16711868617) (lf 135800021450778) (lf 16711868617) (lf 16711868617)) (node (lf 2023603) (lf 129751902421006) (lf 2023603) (lf 2023603))) (node (node (lf 999886538786652302) (lf 1080971123154092056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971869) (lf 8264916056523206393896) (lf 139100905971869) (lf 139100905971869)) (node (lf 69825498701911) (lf 16577495108) (lf 69825498701911) (lf 69825498701911)) (node (lf 2072701) (lf 990876586591207450) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1351813) (lf 3178765) (lf 1062952873400696874) (lf 1351813)) (node (lf 1417261) (lf 1008913530995081268) (lf 1417261) (lf 1417261)) (node (lf 647235) (lf 8265042170506912530496) (lf 647235) (lf 647235)) (node (lf 131407143526599) (lf 90169349013516) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1812111379) (lf 3522871) (lf 107760730112068) (lf 1812111379)) (node (lf 417827) (lf 1080990367493259366) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 882803942785318926) (lf 1744981) (lf 1744981)) (node (lf 110621361578709332299202606) (lf 7305604285601620901902) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 85232590957989897410068490) (lf 3178861) (lf 15838740588) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 954865386053599290) (lf 1531963) (lf 1531963)) (node (lf 1117015867253129368) (lf 1112510065246175268) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7852564565) (lf 891794094777778196) (lf 7852564565) (lf 7852564565))) (node (node (lf 6644080675) (lf 123155772432480) (lf 6644080675) (lf 6644080675)) (node (lf 12953575611) (lf 7822203208151649861676) (lf 12953575611) (lf 12953575611)) (node (lf 140202699579551) (lf 16577511494) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067049149) (lf 8117459189826991996954) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1237127) (lf 3375385) (lf 108860241657898) (lf 1237127)) (node (lf 7315234829) (lf 1008911878976176192) (lf 7315234829) (lf 7315234829)) (node (lf 1794243) (lf 9372026958916594040896) (lf 1794243) (lf 1794243)) (node (lf 8255266859) (lf 7305793435686459179020) (lf 8255266859) (lf 8255266859))) (node (node (lf 10182981044251920580612) (lf 3162439) (lf 1062958370958999622) (lf 10182981044251920580612)) (node (lf 134702859460773) (lf 9371720692151699734552) (lf 134702859460773) (lf 134702859460773)) (node (lf 117112149942421) (lf 806234503185203220) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372022478413690945710) (lf 1062927584633110542) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 121508719730843) (lf 3506547) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 1117009266290393172) (lf 1548349) (lf 1548349)) (node (lf 14967070931) (lf 120952453488682) (lf 14967070931) (lf 14967070931)) (node (lf 974951) (lf 891794095449096212) (lf 974951) (lf 974951))) (node (node (lf 99517145063587) (lf 1008913529518686238) (lf 99517145063587) (lf 99517145063587)) (node (lf 8657575997) (lf 9371846803936382615596) (lf 8657575997) (lf 8657575997)) (node (lf 6510321745) (lf 135805524607056) (lf 6510321745) (lf 6510321745)) (node (lf 115457101795695841518534718) (lf 8707863086577828479002) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 70926889590897) (lf 8707745998485074772004) (lf 286739)) (node (lf 6912548903) (lf 878300894926897196) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 8412580084404233699374) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 55531981545509) (lf 135805658988654) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 122891) (lf 3309861) (lf 129750962896938) (lf 122891)) (node (lf 7449600047) (lf 963886881576763476) (lf 7449600047) (lf 7449600047)) (node (lf 7449862223) (lf 9372026976508780085344) (lf 7449862223) (lf 7449862223)) (node (lf 139104396091627) (lf 76974404534284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5838675991) (lf 3408215) (lf 1062970465587003472) (lf 5838675991)) (node (lf 1564839) (lf 1116985077034582056) (lf 1564839) (lf 1564839)) (node (lf 14967038151) (lf 806234503587856410) (lf 14967038151) (lf 14967038151)) (node (lf 1007699) (lf 999877188910710798) (lf 1007699) (lf 1007699))) (node (node (lf 6375858207) (lf 3441023) (lf 6375858207) (lf 6375858207)) (node (lf 103916399665325) (lf 7084360459103108497438) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709890863261) (lf 12617932860) (lf 123709890863261) (lf 123709890863261)) (node (lf 8523833403) (lf 9933160468) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1597587) (lf 3252619) (lf 122056797306916) (lf 1597587)) (node (lf 11342766245) (lf 878307492130979886) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 9298023803242437673012) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 7305604284502109274124) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 9961448981879698046982) (lf 3326257) (lf 12617515068) (lf 9961448981879698046982)) (node (lf 7583834159) (lf 1080987068958376032) (lf 7583834159) (lf 7583834159)) (node (lf 5839167571) (lf 9395658764) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 666610812995141646) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10268893333) (lf 3408225) (lf 999920072146010204) (lf 10268893333)) (node (lf 8120639529) (lf 954858788983832622) (lf 8120639529) (lf 8120639529)) (node (lf 15101239449) (lf 16577151002) (lf 15101239449) (lf 15101239449)) (node (lf 1859795) (lf 1062927585975828494) (lf 1859795) (lf 1859795))) (node (node (lf 4362330137) (lf 107213659275304) (lf 4362330137) (lf 4362330137)) (node (lf 9298023808194401697948) (lf 9150449844055423057960) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69825364451359) (lf 107764153057348) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492573) (lf 1071941381091835930) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 990899676335603754) (lf 13221601413)) (node (lf 7315234859) (lf 1135014320561684532) (lf 7315234859) (lf 7315234859)) (node (lf 745539) (lf 8855392024062220468288) (lf 745539) (lf 745539)) (node (lf 1108012517094375590) (lf 882782497342308364) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 82814444134824463330082835) (lf 3522875) (lf 990899678751719492) (lf 82814444134824463330082835)) (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 64327672045637) (lf 1112497969141694478) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735783) (lf 8707556835206096961550) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124558541550665770) (lf 1135009371148746810) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869907) (lf 16577232932) (lf 6241869907) (lf 6241869907)) (node (lf 16712114405) (lf 9932455956) (lf 16712114405) (lf 16712114405))) (node (node (lf 15235063971) (lf 131954482839664) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 8855247897879028072492) (lf 12819325103) (lf 12819325103)) (node (lf 9371954918371161194654) (lf 135802974634054) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 139104127525053) (lf 891797397205205018) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 129749620490282) (lf 11208351879)) (node (lf 103915460010125) (lf 1080971125838446656) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925259) (lf 9371900862525073948744) (lf 1925259) (lf 1925259)) (node (lf 16040943843) (lf 107761535320076) (lf 16040943843) (lf 16040943843))) (node (node (lf 99516071190675) (lf 3260747) (lf 120959567364166) (lf 99516071190675)) (node (lf 9002857885867424759956) (lf 9371846792941266337816) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443416773) (lf 846758097833058324) (lf 16443416773) (lf 16443416773)) (node (lf 7584211053) (lf 103363622961166) (lf 7584211053) (lf 7584211053))) (node (node (lf 121508719730829) (lf 3408249) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504365) (lf 1080987066341130336) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846119067) (lf 122057803939882) (lf 16846119067) (lf 16846119067)) (node (lf 2023655) (lf 891794098670321684) (lf 2023655) (lf 2023655))) (node (node (lf 99517413531813) (lf 1144021518340046878) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115624304824) (lf 8412724198492798189612) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321437) (lf 12013535312) (lf 15101321437) (lf 15101321437)) (node (lf 140203773386943) (lf 10335813658) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1106053) (lf 70926889525313) (lf 8117459195324550135844) (lf 1106053)) (node (lf 11745435815) (lf 900827139401121836) (lf 11745435815) (lf 11745435815)) (node (lf 125908377215173) (lf 8855446057362144362542) (lf 125908377215173) (lf 125908377215173)) (node (lf 64328208785445) (lf 78074720927756) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1171595) (lf 3408169) (lf 891816085681651772) (lf 1171595)) (node (lf 131403384938639) (lf 1117009268907638868) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 9298276037806919712880) (lf 16040714439) (lf 16040714439)) (node (lf 132507057823949) (lf 8781641047976964751372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429659287) (lf 3539287) (lf 1062971565098647632) (lf 14429659287)) (node (lf 2023591) (lf 810742501396086828) (lf 2023591) (lf 2023591)) (node (lf 9076798001593970114710) (lf 135800021139482) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023669) (lf 78073916162062) (lf 2023669) (lf 2023669))) (node (node (lf 87421577519247) (lf 3309953) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 7822284265248361283614) (lf 106115557138605) (lf 106115557138605)) (node (lf 8265136760400524181660) (lf 891820486345408580) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599003) (lf 738675006653104154) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 130852890460196) (lf 1409392645)) (node (lf 58827026571307) (lf 1080971124630487086) (lf 58827026571307) (lf 58827026571307)) (node (lf 8486466154191170060422) (lf 9298167918430513791028) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1099004218327990436) (lf 84671790792716) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044522893318) (lf 3473717) (lf 108864805060676) (lf 81605370723245044522893318)) (node (lf 1369129474180087848) (lf 1135030264486920288) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 102157552558725185994768402) (lf 135799082319884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 69826572574823) (lf 666610815545278478) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12416393365) (lf 3391845) (lf 1062970466929311836) (lf 12416393365)) (node (lf 12416622745) (lf 1080959578550435886) (lf 12416622745) (lf 12416622745)) (node (lf 16711950537) (lf 846775147242684452) (lf 16711950537) (lf 16711950537)) (node (lf 2007157) (lf 693635711844433940) (lf 2007157) (lf 2007157))) (node (node (lf 158333969612824) (lf 107214061928494) (lf 158333969612824) (lf 158333969612824)) (node (lf 1564735) (lf 9150593959243499175976) (lf 1564735) (lf 1564735)) (node (lf 105784551419033653416149022) (lf 108859637760070) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68727329235005) (lf 103364428267546) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1105927) (lf 3244303) (lf 1071964470836232234) (lf 1105927)) (node (lf 33538124898317) (lf 1026927929907249210) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695949) (lf 8855446067257749012544) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 999876089398771724) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403111059) (lf 3350935) (lf 999906878006476868) (lf 10403111059)) (node (lf 33538661720085) (lf 1135043458626453624) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262509879364) (lf 9529876494) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191861423) (lf 90169483231246) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 8043618172539944263818) (lf 3285391) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 138001528627387) (lf 1080969474155085888) (lf 138001528627387) (lf 138001528627387)) (node (lf 8255168603) (lf 107764152565802) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 7305757411287486660628) (lf 16980549845) (lf 16980549845))) (node (node (lf 29140078370853) (lf 138551552606332) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7379562415175108132908) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 135804584968272) (lf 1843297) (lf 1843297)) (node (lf 1139548160517701820) (lf 1062934181703188506) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1253511) (lf 3277083) (lf 14764703786) (lf 1253511)) (node (lf 103365704188044) (lf 1135014321366990912) (lf 103365704188044) (lf 103365704188044)) (node (lf 13758931085) (lf 9298167929425630068808) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930667) (lf 891789697402585100) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 99516339658901) (lf 3211601) (lf 122059079008326) (lf 99516339658901)) (node (lf 516147) (lf 837756402578964510) (lf 516147) (lf 516147)) (node (lf 121510330671253) (lf 81369229582356) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926084186193) (lf 8191237152325639897102) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 990895282651873420) (lf 3506553) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311925) (lf 1080989265364385892) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 129754385449002) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872528070710259515448) (lf 1062930883168305172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 125905424130181) (lf 878304193193394216) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953551032) (lf 9371954890327439704108) (lf 12953551032) (lf 12953551032)) (node (lf 7181475939) (lf 16577691740) (lf 7181475939) (lf 7181475939)) (node (lf 1148553160883421374) (lf 990882084149346340) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 155653) (lf 70927023841345) (lf 8117414159328276348964) (lf 155653)) (node (lf 8412526040113757855906) (lf 1026927928699289640) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 811075) (lf 9298276000423524368428) (lf 811075) (lf 811075)) (node (lf 15772475619) (lf 14899142750) (lf 15772475619) (lf 15772475619))) (node (node (lf 1384581) (lf 3178785) (lf 1062971565098647594) (lf 1384581)) (node (lf 1433647) (lf 1035937878545055816) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 9372062992111659581512) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930605) (lf 8781541968785162420236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6641530511650192507012) (lf 3162451) (lf 130855172161606) (lf 6641530511650192507012)) (node (lf 1564857) (lf 1144001177240715294) (lf 1564857) (lf 1564857)) (node (lf 52232641470535) (lf 1112510064172433428) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175186156) (lf 8117459183229922230286) (lf 16175186156) (lf 16175186156))) (node (node (lf 2080595983) (lf 3391869) (lf 2080595983) (lf 2080595983)) (node (lf 11658900736126696767532) (lf 6420241643651337650206) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1567320846489067604) (lf 882808885621522483) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 2056315) (lf 8707854076080038838292) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1138823) (lf 70926084087873) (lf 999889283538616356) (lf 1138823)) (node (lf 11745419399) (lf 1035935128222482476) (lf 11745419399) (lf 11745419399)) (node (lf 8412670172895966150788) (lf 9372026949020989390894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382180388) (lf 666609716033650700) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 147337511018506) (lf 3244331) (lf 8781541995173441486908) (lf 147337511018506)) (node (lf 130854635823246) (lf 1080981571400237142) (lf 130854635823246) (lf 130854635823246)) (node (lf 53331750412361) (lf 891789696731340812) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 999876091680899084) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642887) (lf 3293533) (lf 1048656) (lf 14429642887)) (node (lf 3825639465) (lf 1008900885000749100) (lf 3825639465) (lf 3825639465)) (node (lf 15101255881) (lf 891811142845382682) (lf 15101255881) (lf 15101255881)) (node (lf 2056439) (lf 122055320911886) (lf 2056439) (lf 2056439))) (node (node (lf 122606218043535) (lf 900827138058944536) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472861) (lf 9150593953745941037086) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 13153894451) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 882790193923702810) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3424519) (lf 891816085010481194) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 878307492533633076) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490512069) (lf 9371846811632964010042) (lf 13490512069) (lf 13490512069)) (node (lf 61029808136231) (lf 7305649320498383061004) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1171597) (lf 3424567) (lf 13153992772) (lf 1171597)) (node (lf 1466419) (lf 1117018065000661092) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 806234502782550030) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567834702) (lf 693632410759413774) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10404368998033136959498) (lf 3424615) (lf 1062971566440939614) (lf 10404368998033136959498)) (node (lf 12416524441) (lf 864790094971142196) (lf 12416524441) (lf 12416524441)) (node (lf 1008923978503880856) (lf 98417297195044) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566565) (lf 8117306064141126238228) (lf 8389566565) (lf 8389566565))) (node (node (lf 1335331) (lf 116558702665812) (lf 1335331) (lf 1335331)) (node (lf 8523341883) (lf 6641611587432091074604) (lf 8523341883) (lf 8523341883)) (node (lf 123710025097375) (lf 13288128563) (lf 123710025097375) (lf 123710025097375)) (node (lf 114852675792886373586534460) (lf 8781532969282489057306) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4765048839) (lf 3195157) (lf 13288128554) (lf 4765048839)) (node (lf 7315234853) (lf 900827140743299136) (lf 7315234853) (lf 7315234853)) (node (lf 1695939) (lf 9298185939426093072448) (lf 1695939) (lf 1695939)) (node (lf 8255299691) (lf 7305757406889440149516) (lf 8255299691) (lf 8255299691))) (node (node (lf 29138736029715) (lf 3260741) (lf 990900775847329862) (lf 29138736029715)) (node (lf 103916265447573) (lf 864776900563173400) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295916693) (lf 1071934784626606094) (lf 14295916693) (lf 14295916693)) (node (lf 8855513644349823500462) (lf 990869989521440782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 121506572230805) (lf 3391859) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 1144024266984898632) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853203) (lf 5369126954) (lf 14832853203) (lf 14832853203)) (node (lf 9298276040562678857908) (lf 8191237155624174780436) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88255274378863047984037892) (lf 878307491057238046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575999) (lf 9298023798844391161900) (lf 8657575999) (lf 8657575999)) (node (lf 6510338129) (lf 129749620490291) (lf 6510338129) (lf 6510338129)) (node (lf 69827243663455) (lf 8707854079378573721626) (lf 69827243663455) (lf 69827243663455))))) (node (node (node (node (lf 155655) (lf 70927023743073) (lf 882795692287361060) (lf 155655)) (node (lf 8412526040113757855876) (lf 1135014319756378152) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1859779) (lf 7084387489496965791790) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 16577822828) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3326241) (lf 15972810794) (lf 1646761)) (node (lf 7449468971) (lf 1144024264971190283) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 9150621006130030886998) (lf 6375989319) (lf 6375989319)) (node (lf 13429788193594314407980) (lf 9395896332) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 1071965571556163654) (lf 7822230220957683957892)) (node (lf 1564851) (lf 963862689703706664) (lf 1564851) (lf 1564851)) (node (lf 12618104422856248573974) (lf 1112518860265586708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1007733) (lf 8781541969884674048014) (lf 1007733) (lf 1007733))) (node (node (lf 6375596055) (lf 3359103) (lf 6375596055) (lf 6375596055)) (node (lf 106115557187757) (lf 8412490003615593103390) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218709) (lf 990895278289027123) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 999880489727410196) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1335435) (lf 3162371) (lf 90168544067620) (lf 1335435)) (node (lf 1384489) (lf 1135014320024813612) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848834) (lf 7896071253637961613364) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 134706081079493) (lf 8707529812508821061644) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 13758734477) (lf 3178801) (lf 122058407919676) (lf 13758734477)) (node (lf 7583686701) (lf 1026943873429831776) (lf 7583686701) (lf 7583686701)) (node (lf 1513271052884099144) (lf 76973800554508) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 9298240007368016167084) (lf 8781713105571002810380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3825410069) (lf 3277151) (lf 122060555403356) (lf 3825410069)) (node (lf 4362543129) (lf 1144008873822109740) (lf 4362543129) (lf 4362543129)) (node (lf 16711868569) (lf 990890334647713818) (lf 16711868569) (lf 16711868569)) (node (lf 2056419) (lf 130851414065166) (lf 2056419) (lf 2056419))) (node (node (lf 999903581552459926) (lf 1116999920173121560) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905906333) (lf 8264925063722461151272) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690001951) (lf 1062957276212330564) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727732019293) (lf 999883785980166170) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1613957) (lf 3195149) (lf 1071960072789655594) (lf 1613957)) (node (lf 3020251173) (lf 1026927929504596020) (lf 3020251173) (lf 3020251173)) (node (lf 745551) (lf 8855337980866691924032) (lf 745551) (lf 745551)) (node (lf 131407143297191) (lf 8781388846397831544844) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570207763) (lf 3359035) (lf 8191345268403510935620) (lf 5570207763)) (node (lf 417811) (lf 1117019164512288870) (lf 417811) (lf 417811)) (node (lf 51132995625029) (lf 891790796242968590) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192090855) (lf 693632413309550606) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 87421711769747) (lf 3195245) (lf 15972958318) (lf 87421711769747)) (node (lf 34638710399003) (lf 1026922980091658298) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117015867118911640) (lf 11006271524) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 7852564533) (lf 81369229508628) (lf 7852564533) (lf 7852564533))) (node (node (lf 2886000675) (lf 123158389817440) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 8264925065921484406828) (lf 12953575599) (lf 12953575599)) (node (lf 140202699514015) (lf 1062958375723958342) (lf 140202699514015) (lf 140202699514015)) (node (lf 139104664527069) (lf 108861986488346) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1368199) (lf 3408153) (lf 120952453726250) (lf 1368199)) (node (lf 33538124849165) (lf 1008913531800387648) (lf 33538124849165) (lf 33538124849165)) (node (lf 1925315) (lf 9298276011418640646208) (lf 1925315) (lf 1925315)) (node (lf 16040960235) (lf 882782498147827724) (lf 16040960235) (lf 16040960235))) (node (node (lf 10182981059645083369476) (lf 3227975) (lf 1071965570347958342) (lf 10182981059645083369476)) (node (lf 134702322458773) (lf 6862999526919656341528) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804037) (lf 1112479277846396948) (lf 14832804037) (lf 14832804037)) (node (lf 1974385) (lf 1071934784022069262) (lf 1974385) (lf 1974385))) (node (node (lf 103914386137229) (lf 3539315) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738222026805) (lf 1135023664799907924) (lf 35738222026805) (lf 35738222026805)) (node (lf 16846151899) (lf 120958292295722) (lf 16846151899) (lf 16846151899)) (node (lf 974935) (lf 108861583835156) (lf 974935) (lf 974935))) (node (node (lf 125905424130211) (lf 1026927928028200990) (lf 125905424130211) (lf 125905424130211)) (node (lf 532537) (lf 8855392013067104190508) (lf 532537) (lf 532537)) (node (lf 8657838173) (lf 130853897093200) (lf 8657838173) (lf 8657838173)) (node (lf 140204578824415) (lf 8781650062872800903194) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 548883) (lf 70926889590881) (lf 8781532974780047196196) (lf 548883)) (node (lf 6912598055) (lf 878304193461829676) (lf 6912598055) (lf 6912598055)) (node (lf 11953868501719538221060) (lf 8855301942174068244526) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 64328745918533) (lf 7231763265011608305676) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 221195) (lf 3326245) (lf 7305793462074738245692) (lf 221195)) (node (lf 7449468943) (lf 1008922877850550356) (lf 7449468943) (lf 7449468943)) (node (lf 6375989263) (lf 9298276029010826690656) (lf 6375989263) (lf 6375989263)) (node (lf 139104127639781) (lf 8191345237617185357836) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838659603) (lf 3424599) (lf 1071977664975962192) (lf 5838659603)) (node (lf 1564823) (lf 1134999475544096808) (lf 1564823) (lf 1564823)) (node (lf 14967038103) (lf 84665818234906) (lf 14967038103) (lf 14967038103)) (node (lf 1007667) (lf 9530114062) (lf 1007667) (lf 1007667))) (node (node (lf 34636696870927) (lf 3506559) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665309) (lf 7084387480700872769566) (lf 103916399665309) (lf 103916399665309)) (node (lf 139103322218653) (lf 1071960072789655603) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 8781713109969049321492) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597603) (lf 3293443) (lf 8707863092075386617892) (lf 1597603)) (node (lf 12416524453) (lf 900827139535339566) (lf 12416524453) (lf 12416524453)) (node (lf 8486466157489772093634) (lf 9371810779537410097204) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1099008066820260036) (lf 693631313797922828) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9961593097067773902854) (lf 3375413) (lf 891820483728162884) (lf 9961593097067773902854)) (node (lf 4362444841) (lf 1117015862219309152) (lf 4362444841) (lf 4362444841)) (node (lf 6107603027) (lf 12013633548) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007367613317292) (lf 6936642382528994508814) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253527) (lf 3514795) (lf 129757136912476) (lf 1253527)) (node (lf 8120639513) (lf 963865988238589998) (lf 8120639513) (lf 8120639513)) (node (lf 16711852233) (lf 1062947928685772826) (lf 16711852233) (lf 16711852233)) (node (lf 1859763) (lf 1071934785230585870) (lf 1859763) (lf 1859763))) (node (node (lf 6509813785) (lf 94568470110252) (lf 6509813785) (lf 6509813785)) (node (lf 9298023808194401632412) (lf 9371810772940340330536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 69825364418591) (lf 135802840416324) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889492541) (lf 84670985617434) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11074183301) (lf 3326221) (lf 999906875724562474) (lf 11074183301)) (node (lf 33538124898341) (lf 1144021519816441908) (lf 33538124898341) (lf 33538124898341)) (node (lf 876611) (lf 9371900858127027437632) (lf 876611) (lf 876611)) (node (lf 1108016365720617126) (lf 891789696731267084) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10134659219) (lf 3195197) (lf 122058944790596) (lf 10134659219)) (node (lf 1466515) (lf 1135039060579942512) (lf 1466515) (lf 1466515)) (node (lf 51132995510293) (lf 98415820800014) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 8781343811501069385742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (node (lf 94905178124558541550665754) (lf 1144016570403504186) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8255152219) (lf 1062947929356861476) (lf 8255152219) (lf 8255152219)) (node (lf 16712114389) (lf 1062930883167993876) (lf 16712114389) (lf 16712114389))) (node (node (lf 1017911383462019235) (lf 136349911965816) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12819325087) (lf 9297969755648862617644) (lf 12819325087) (lf 12819325087)) (node (lf 9371954918371161129118) (lf 120952453726259) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1139548161054703836) (lf 990876586591518746) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355835527) (lf 3162395) (lf 130849266335786) (lf 13355835527)) (node (lf 130304812884133) (lf 1116998270033264704) (lf 130304812884133) (lf 130304812884133)) (node (lf 8634058124478226382986) (lf 9371909869724328706120) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16846282987) (lf 8707745985290935238668) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339626131) (lf 3293515) (lf 8707854103567829532742) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 8855446045267516456984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295802005) (lf 882803943187972116) (lf 14295802005) (lf 14295802005)) (node (lf 70926084202577) (lf 8781496933888400261134) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 846763051944411276) (lf 3424633) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 68723570860085) (lf 1117015863360159840) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 417834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023639) (lf 990873288056635412) (lf 2023639) (lf 2023639))) (node (node (lf 95119098552453) (lf 878296496611885096) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115624304824) (lf 8855446056262632734764) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101313244) (lf 8590909520) (lf 15101313244) (lf 15101313244)) (node (lf 1148555360443678942) (lf 8781713113267584204826) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 70926889394241) (lf 108862657576996) (lf 1138821)) (node (lf 11342766215) (lf 954870334929666092) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172896167502018) (lf 9150593962542034059310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418382426180) (lf 8707502790911056789516) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1269899) (lf 3457321) (lf 8117459208518689669180) (lf 1269899)) (node (lf 131404458745999) (lf 1135023667417153620) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 9372063014101892137072) (lf 13893165199) (lf 13893165199)) (node (lf 132507057823917) (lf 990868892426141708) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671546515) (lf 3178845) (lf 1071978764487606352) (lf 10671546515)) (node (lf 2023575) (lf 837764099160358956) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 846761396367941658) (lf 15101255893) (lf 15101255893)) (node (lf 2056437) (lf 8191345238716696985614) (lf 2056437) (lf 2056437))) (node (node (lf 122606218076311) (lf 107212853936152) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138589) (lf 8412580075608140677150) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976811344028) (lf 1112497972765573188) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980598971) (lf 8191093043734633545754) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 11006902308) (lf 2483134469)) (node (lf 58827831877675) (lf 1116999921649516590) (lf 58827831877675) (lf 58827831877675)) (node (lf 8486466157489704943750) (lf 9150666023434607001652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 8707556834106585333772) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11745353871) (lf 3506485) (lf 8781541999571487998020) (lf 11745353871)) (node (lf 1369155862459154472) (lf 1144037463741677664) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 14430150867) (lf 666610813599121422) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 8191020979543525720078) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1515673) (lf 3457381) (lf 129757271130206) (lf 1515673)) (node (lf 16711622837) (lf 1116988375569465390) (lf 16711622837) (lf 16711622837)) (node (lf 15101141145) (lf 882803944261713956) (lf 15101141145) (lf 15101141145)) (node (lf 8389599349) (lf 8781343814799604269076) (lf 8389599349) (lf 8389599349))) (node (node (lf 158336117096472) (lf 107214464581684) (lf 158336117096472) (lf 158336117096472)) (node (lf 4362592315) (lf 9298167911833444024360) (lf 4362592315) (lf 4362592315)) (node (lf 105785658228184424664121374) (lf 135802974240838) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 68726792364093) (lf 882790194729222170) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1543626759) (lf 3260687) (lf 107760730013738) (lf 1543626759)) (node (lf 59927477723179) (lf 1080971125435793466) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679555) (lf 9150593972437638709312) (lf 1679555) (lf 1679555)) (node (lf 7315742819) (lf 9395585036) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161207443) (lf 3547567) (lf 129755526299716) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 1144050657881211000) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308438262509879316) (lf 12013649934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 131407411994799) (lf 846754799298101262) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618171440365453450) (lf 3309935) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 1116998271174115392) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376087579) (lf 135802839924778) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 103364025614356) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528357437477) (lf 139651064234110) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325151) (lf 8265006130714777223212) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051153) (lf 655411) (lf 53332690051153) (lf 53332690051153)) (node (lf 9335178535360133824700) (lf 1071941381092147226) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1384583) (lf 3293467) (lf 1062970465587003434) (lf 1384583)) (node (lf 129754989961380) (lf 1144021520621748288) (lf 129754989961380) (lf 129754989961380)) (node (lf 15906611405) (lf 9371954905720602493000) (lf 15906611405) (lf 15906611405)) (node (lf 62129722712109) (lf 8117459182130410602508) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 117108525703317) (lf 3244369) (lf 8707863110767084290118) (lf 117108525703317)) (node (lf 417831) (lf 864778000343236638) (lf 417831) (lf 417831)) (node (lf 134705007206549) (lf 98416223453204) (lf 134705007206549) (lf 134705007206549)) (node (lf 8657969261) (lf 107761669537806) (lf 8657969261) (lf 8657969261))) (node (node (lf 8117414155484147122316) (lf 3539321) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311917) (lf 1117024659453182064) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492374438441861204) (lf 130849266098218) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1693419988264583224) (lf 1071938082557263892) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 99517413499013) (lf 878307491728326696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1597507) (lf 8855464070661142249516) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 120954869743667) (lf 7181492323) (lf 7181492323)) (node (lf 9408965512754617893054) (lf 999889283538305060) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 286725) (lf 70927023808625) (lf 103365099356196) (lf 286725)) (node (lf 8412490009117514285188) (lf 1035935127954047016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1614019) (lf 9372062976718496792620) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 16577708126) (lf 15504007331) (lf 15504007331))) (node (node (lf 1646725) (lf 3211553) (lf 1071978764487606314) (lf 1646725)) (node (lf 3154468903) (lf 1080973874818842696) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 9372081006510169096264) (lf 6376005711) (lf 6376005711)) (node (lf 68726792429613) (lf 891789700623810572) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822122132367603810436) (lf 3227987) (lf 13288603718) (lf 7822122132367603810436)) (node (lf 1515687) (lf 774711505353801768) (lf 1515687) (lf 1515687)) (node (lf 52232641372183) (lf 999880487445356564) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175186156) (lf 8191246159524894654478) (lf 16175186156) (lf 16175186156))) (node (node (lf 4228112411) (lf 3416479) (lf 4228112411) (lf 4228112411)) (node (lf 11658900734477227950124) (lf 7084324430306089467934) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 139103322218715) (lf 882808893070671932) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523849851) (lf 990873290472652820) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204359) (lf 116061638510497148122693696) (lf 11006509092) (lf 1204359)) (node (lf 15503581351) (lf 1080958476085649452) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 130307497681093) (lf 8117234002149041668108) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1206988890263601156) (lf 3309867) (lf 891816088902877244) (lf 1206988890263601156)) (node (lf 1071961176664227982) (lf 1117010368419266646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 891789700019830796) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127590573) (lf 129751768203276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7895918115861830975622) (lf 3342685) (lf 1071986461069115472) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 1026915283510263852) (lf 3825639449) (lf 3825639449)) (node (lf 16711950551) (lf 84667764465690) (lf 16711950551) (lf 16711950551)) (node (lf 2023651) (lf 8707863079980758712334) (lf 2023651) (lf 2023651))) (node (node (lf 122608365592719) (lf 1008913529116033048) (lf 122608365592719) (lf 122608365592719)) (node (lf 103915996946589) (lf 9298167906335885885470) (lf 103915996946589) (lf 103915996946589)) (node (lf 69825498701915) (lf 13154803780) (lf 69825498701915) (lf 69825498701915)) (node (lf 16846119099) (lf 891797393312661530) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1155205) (lf 3457287) (lf 990895278289027114) (lf 1155205)) (node (lf 90068884532266470469812234) (lf 900827139937992756) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646791) (lf 8855446063959214129210) (lf 1646791) (lf 1646791)) (node (lf 13208400242012121219110) (lf 738667310071709708) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1163404) (lf 3473719) (lf 1062957271447371844) (lf 1163404)) (node (lf 434227) (lf 1135032463510175844) (lf 434227) (lf 434227)) (node (lf 14698569875) (lf 98415820488718) (lf 14698569875) (lf 14698569875)) (node (lf 110620845065368920025317422) (lf 6936669404126758780942) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10404369013426501148682) (lf 3457383) (lf 1071978765695696990) (lf 10404369013426501148682)) (node (lf 16711622825) (lf 1135006072613863476) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227672) (lf 135800692539428) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389566549) (lf 90169885884436) (lf 8389566549) (lf 8389566549))) (node (node (lf 2617548835) (lf 116561320050772) (lf 2617548835) (lf 2617548835)) (node (lf 4228243487) (lf 7084333445201925619756) (lf 4228243487) (lf 4228243487)) (node (lf 140202833862815) (lf 13289021510) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180253) (lf 882790197950447642) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9666409167489918418951) (lf 3227925) (lf 1062958370958917674) (lf 9666409167489918418951)) (node (lf 4094009357) (lf 954870336271843392) (lf 4094009357) (lf 4094009357)) (node (lf 1794255) (lf 9150666030031676768320) (lf 1794255) (lf 1794255)) (node (lf 7449960491) (lf 103363488743436) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801155093) (lf 3293509) (lf 999907975236288582) (lf 46732801155093)) (node (lf 101716973625493) (lf 1008892088639291416) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 98415821193230) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762365821102) (lf 999877188910399502) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 103914386186381) (lf 3424627) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126003273486450842) (lf 1008922875233304660) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16846135515) (lf 7986610218) (lf 16846135515) (lf 16846135515)) (node (lf 991351) (lf 107762072190996) (lf 991351) (lf 991351))) (node (node (lf 88255274414894044026257412) (lf 900827138461597726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532541) (lf 9371810775139363586092) (lf 532541) (lf 532541)) (node (lf 8657838175) (lf 129754385449040) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747966) (lf 990876589007536154) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 286727) (lf 70927023743041) (lf 8191237164420267802660) (lf 286727)) (node (lf 1368103) (lf 1144021519011135528) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 7379562416274619760686) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 15972810803) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 900812294652477572) (lf 3195173) (lf 1048618) (lf 900812294652477572)) (node (lf 3154436111) (lf 1144024264971190339) (lf 3154436111) (lf 3154436111)) (node (lf 7449731143) (lf 9150666047623862812768) (lf 7449731143) (lf 7449731143)) (node (lf 13429788191944845590572) (lf 1062926485121794060) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957885309060) (lf 3539285) (lf 999920069864292432) (lf 7822230220957885309060)) (node (lf 1466535) (lf 1008898685977493544) (lf 1466535) (lf 1466535)) (node (lf 14967038163) (lf 98416223846420) (lf 14967038163) (lf 14967038163)) (node (lf 958563) (lf 891790800135438350) (lf 958563) (lf 958563))) (node (node (lf 4228112399) (lf 3383707) (lf 4228112399) (lf 4228112399)) (node (lf 106115557187741) (lf 9371720695450234617886) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 999902477677985843) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833451) (lf 129752305074196) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1597579) (lf 3195139) (lf 8191345250811324891172) (lf 1597579)) (node (lf 3825541157) (lf 1144021519279570988) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 8265006135112823734324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134706081079461) (lf 8781316788803793485836) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7527046286980775231620) (lf 3211569) (lf 129754989428796) (lf 7527046286980775231620)) (node (lf 4362461225) (lf 1080987063388209163) (lf 4362461225) (lf 4362461225)) (node (lf 1513271053890756686) (lf 135799081926668) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8855504637150434525356) (lf 1062926486464200716) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261038683667218452) (lf 3318163) (lf 8707863122861712195676) (lf 1261038683667218452)) (node (lf 8120705081) (lf 837765198671986734) (lf 8120705081) (lf 8120705081)) (node (lf 15101239497) (lf 999883785980239898) (lf 15101239497) (lf 15101239497)) (node (lf 2056403) (lf 9530507278) (lf 2056403) (lf 2056403))) (node (node (lf 999903581552459918) (lf 1135014318682636312) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7084401006900703232156) (lf 8265006128515753967656) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69825498701855) (lf 1112518863486812228) (lf 69825498701855) (lf 69825498701855)) (node (lf 68727732019261) (lf 10335109146) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 891820483057057834) (lf 10000375941)) (node (lf 4094009387) (lf 1080971125033140276) (lf 4094009387) (lf 4094009387)) (node (lf 876623) (lf 9371846814931498893376) (lf 876623) (lf 876623)) (node (lf 1108016365720846534) (lf 738667313292935180) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1812127763) (lf 3391803) (lf 120959433146436) (lf 1812127763)) (node (lf 1482931) (lf 1135033563021803622) (lf 1482931) (lf 1482931)) (node (lf 51132995624981) (lf 891811142040076302) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203907735787) (lf 8191048001141289992206) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 102815008792731) (lf 3244397) (lf 1071986462277091436) (lf 102815008792731)) (node (lf 33539064422427) (lf 1035930179346415674) (lf 33539064422427) (lf 33539064422427)) (node (lf 1794139) (lf 12013830180) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 990873288056324116) (lf 7852433461) (lf 7852433461))) (node (node (lf 6644129827) (lf 125357413072996) (lf 6644129827) (lf 6644129827)) (node (lf 12953575583) (lf 6862999537914772619308) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918371161194702) (lf 1112519963132674118) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664527037) (lf 8707755000186771390490) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1630343) (lf 3473689) (lf 122052099571754) (lf 1630343)) (node (lf 59927477723173) (lf 1026927930309902400) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925339) (lf 9372062987713613070400) (lf 1925339) (lf 1925339)) (node (lf 15906726115) (lf 8117450174931155845132) (lf 15906726115) (lf 15906726115))) (node (node (lf 10182981059645284720644) (lf 3162443) (lf 108860241739846) (lf 10182981059645284720644)) (node (lf 6936804533563976614036) (lf 9150395792063801491480) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482325) (lf 81367283351572) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202605) (lf 7231970431693979353102) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 121506572181645) (lf 3252619) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222026797) (lf 1008923974744932438) (lf 35738222026797) (lf 35738222026797)) (node (lf 14967070875) (lf 135804450734122) (lf 14967070875) (lf 14967070875)) (node (lf 2040055) (lf 8707754996888236507156) (lf 2040055) (lf 2040055))) (node (node (lf 99517413499043) (lf 1116999920575774750) (lf 99517413499043) (lf 99517413499043)) (node (lf 1056833) (lf 8265105209906579554348) (lf 1056833) (lf 1056833)) (node (lf 8657838161) (lf 135805658841168) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824383) (lf 129752707727386) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 548899) (lf 70926889590849) (lf 882795695508586532) (lf 548899)) (node (lf 88859811084653856798556166) (lf 864785695783780396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953940559313576148996) (lf 8265042160611307880494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 64328745918501) (lf 7305550241306580729868) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 352267) (lf 3227943) (lf 107764756545596) (lf 352267)) (node (lf 61026049810447) (lf 1026937276360065108) (lf 61026049810447) (lf 61026049810447)) (node (lf 7449731087) (lf 9372063005305799114848) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 120955675049996) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838725143) (lf 3473751) (lf 120954869743696) (lf 5838725143)) (node (lf 2023615) (lf 1144006674798854184) (lf 2023615) (lf 2023615)) (node (lf 14430036119) (lf 98416625795098) (lf 14430036119) (lf 14430036119)) (node (lf 679987) (lf 1062927584633421838) (lf 679987) (lf 679987))) (node (node (lf 52228882915343) (lf 3539327) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399599773) (lf 8264979101420431556638) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053717661) (lf 891820483057057843) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114833147) (lf 1062930884510711828) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 8781650068370359042084) (lf 7158066364012550996100)) (node (lf 101166412513444) (lf 1008913530592428078) (lf 101166412513444) (lf 101166412513444)) (node (lf 7896134315035445444742) (lf 9371846808334429126708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820260004) (lf 8117261023746805940236) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 9961593105863866925062) (lf 3391797) (lf 8117459212916736180292) (lf 9961593105863866925062)) (node (lf 7583670313) (lf 1117015865977405536) (lf 7583670313) (lf 7583670313)) (node (lf 5704933395) (lf 9396215820) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 7231790287708884205582) (lf 1957999) (lf 1957999))) (node (node (lf 12416393365) (lf 3309923) (lf 130856648556636) (lf 12416393365)) (node (lf 12953526453) (lf 1008901984512376878) (lf 12953526453) (lf 12953526453)) (node (lf 14295834777) (lf 98416626499610) (lf 14295834777) (lf 14295834777)) (node (lf 1728691) (lf 693635709294297108) (lf 1728691) (lf 1728691))) (node (node (lf 6510092319) (lf 107213927710764) (lf 6510092319) (lf 6510092319)) (node (lf 9298010295745849426076) (lf 9371846801737359360040) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69825364353055) (lf 108857020432435) (lf 69825364353055) (lf 69825364353055)) (node (lf 70926889361469) (lf 7231970438291049119770) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 13153894442) (lf 13221666949)) (node (lf 24741897609229) (lf 878307492936286266) (lf 24741897609229) (lf 24741897609229)) (node (lf 876635) (lf 8265105220901695832128) (lf 876635) (lf 876635)) (node (lf 9076870067985174806694) (lf 76971182997516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 3277117) (lf 8707863109667572662340) (lf 10403094675)) (node (lf 1482805) (lf 1144046259834699888) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 135799216144398) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203907735759) (lf 7305649321597894688782) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 6862900449933387776138) (lf 3162479) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 94905178124557991190806554) (lf 900825489059938368) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869851) (lf 103358119960618) (lf 6241869851) (lf 6241869851)) (node (lf 16712114357) (lf 81372450734100) (lf 16712114357) (lf 16712114357))) (node (node (lf 1351717) (lf 136352529350776) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 7084387488397454164012) (lf 17114325179) (lf 17114325179)) (node (lf 9371954918370892693662) (lf 135804450734160) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1139548161054703804) (lf 999883785980477466) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355901063) (lf 3195163) (lf 8590589994) (lf 13355901063)) (node (lf 130303739076749) (lf 1116999922857476160) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832738501) (lf 8855446071655795523656) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 8781532961585907662860) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 3342667) (lf 8781641079862801956934) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 756691609286148126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443416725) (lf 891794094777851924) (lf 16443416725) (lf 16443416725)) (node (lf 8657969263) (lf 7305793436785970806798) (lf 8657969263) (lf 8657969263))) (node (node (lf 990878240020267148) (lf 3449251) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570860077) (lf 1135030261869674592) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 1466410) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 999880487445594132) (lf 2039929) (lf 2039929))) (node (node (lf 125905692598437) (lf 878297596123529256) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953567420) (lf 9150593961442522431532) (lf 12953567420) (lf 12953567420)) (node (lf 1859683) (lf 16576938064) (lf 1859683) (lf 1859683)) (node (lf 1148555360443678910) (lf 891802890870800420) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 70926621089889) (lf 8781541981979301953572) (lf 1204357)) (node (lf 15503532199) (lf 963877534184423468) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 9298167915131978907694) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426148) (lf 639588121490604044) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1155085) (lf 3522857) (lf 8191246184813662093372) (lf 1155085)) (node (lf 104465350049934) (lf 1144030866671910996) (lf 104465350049934) (lf 104465350049934)) (node (lf 16040845519) (lf 9372081028500401651824) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091597) (lf 122055186694156) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14429642899) (lf 3195229) (lf 122054381387856) (lf 14429642899)) (node (lf 9076653869361316282518) (lf 864785696924631084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150857) (lf 846775146571595802) (lf 14430150857) (lf 14430150857)) (node (lf 2007267) (lf 120955809267726) (lf 2007267) (lf 2007267))) (node (node (lf 105014032031887) (lf 878294296514854936) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 8855301933377975222302) (lf 139101174472885) (lf 139101174472885)) (node (lf 9298167940976811278492) (lf 990899682174271556) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17114816747) (lf 90170288537626) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8781713118765142343716) (lf 4630618117)) (node (lf 58827831894059) (lf 1135014320159031342) (lf 58827831894059) (lf 58827831894059)) (node (lf 1646665) (lf 8265006138411358617658) (lf 1646665) (lf 1646665)) (node (lf 1099008066820014244) (lf 8781343810401557757964) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13892837519) (lf 3522869) (lf 891820486949388356) (lf 13892837519)) (node (lf 1369155863667130412) (lf 1035953271707844708) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 14698586323) (lf 806225706689396750) (lf 14698586323) (lf 14698586323)) (node (lf 62129856700463) (lf 81373390077966) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269787) (lf 3539301) (lf 130856782774366) (lf 1269787)) (node (lf 12953526441) (lf 1135002774078980142) (lf 12953526441) (lf 12953526441)) (node (lf 16711950489) (lf 891802890870874148) (lf 16711950489) (lf 16711950489)) (node (lf 8121131109) (lf 693635715065659412) (lf 8121131109) (lf 8121131109))) (node (node (lf 158336117375006) (lf 102265051504698) (lf 158336117375006) (lf 158336117375006)) (node (lf 8523358271) (lf 9371954888128416448552) (lf 8523358271) (lf 8523358271)) (node (lf 105785658228184424395685918) (lf 990900781685899334) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 114852675792889672658419772) (lf 8191237158922709663770) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617368583) (lf 3293455) (lf 108857020432426) (lf 2617368583)) (node (lf 59926403964941) (lf 1116999922454822970) (lf 59926403964941) (lf 59926403964941)) (node (lf 1794253) (lf 9298167925027583557696) (lf 1794253) (lf 1794253)) (node (lf 8255283307) (lf 1062926485121482764) (lf 8255283307) (lf 8255283307))) (node (node (lf 14161240211) (lf 3178821) (lf 130855037943876) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 1144052856904466556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308434414017740820) (lf 9530433550) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773452463) (lf 882783596853936142) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8043618172539877081226) (lf 3342703) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 138001528610971) (lf 1135012669683630144) (lf 138001528610971) (lf 138001528610971)) (node (lf 6107586587) (lf 108856349188138) (lf 6107586587) (lf 6107586587)) (node (lf 16443547861) (lf 8781496937186935144468) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894308389) (lf 878294296917508126) (lf 55528894308389) (lf 55528894308389)) (node (lf 9371810785588751483038) (lf 8412580083304722071596) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 70925010329693) (lf 1466448) (lf 70925010329693) (lf 70925010329693)) (node (lf 1139544861982818492) (lf 84670985928730) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1646727) (lf 3326235) (lf 1071977664975962154) (lf 1646727)) (node (lf 129753983254668) (lf 963880284506996808) (lf 129753983254668) (lf 129753983254668)) (node (lf 14832738445) (lf 9371972920119112007752) (lf 14832738445) (lf 14832738445)) (node (lf 68726792478765) (lf 8191246158425383026700) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516071190661) (lf 3260753) (lf 8781650087062056714310) (lf 99516071190661)) (node (lf 417815) (lf 963857192145567774) (lf 417815) (lf 417815)) (node (lf 134704470204565) (lf 81371847065620) (lf 134704470204565) (lf 134704470204565)) (node (lf 7584194641) (lf 8781532962685419290638) (lf 7584194641) (lf 7584194641))) (node (node (lf 990895282651824268) (lf 3187075) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723570810925) (lf 1135043456009207928) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567305453124927572) (lf 8590352426) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1693423836756623416) (lf 81372451045396) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 125906229502117) (lf 900827139132686376) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 9371972904725949218860) (lf 565315) (lf 565315)) (node (lf 106993846205060452603936802) (lf 120958292590684) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70927023841401) (lf 11006197796) (lf 70927023841401) (lf 70927023841401)))))))
set_option maxRecDepth 524288 in
private def p39305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc15f40ad89163c2c85183e909064a9494e809b090e43f41fb85ef253229b45ee90f5015a158c94b52a58136120c94f92a3930222bc15f8285254301a4061529f9d06114442680a4a53b121c87e85db253217cc87a529b81ae15bc0ac5299a33a3a0c24580c51e154676228844d23394a5e2ea8c5b24a61c1a94ad26712014a4e2f985d4a523113c937526d8eea1dc42ec444b894a114422585db0b3e167493684cb24594a3e3ba87710b9d4a3618787350ca14a1e11a808ea4db122c94385eb251a11dc93685ef1e464a2e03a845d08b64a2a946c5ef250e121c245845d08b63c0486d8075088e469a945c443234d4a1e24292870bd2441a944c2d704114a1e24292870bde42fa943c48508ee17bc87c5285a4c2032c919487b92b621ea941c04d011d4a060378445087149fe14f86eaa46b252c4a9897f125e21d44299234a4df49c4051526da4de49b293ec4f5020d49ee3de827124f31a348b680a4a4ef4964492527588ba118c939c2d505a600da938d16d0d1949be24385eb08ee44b2936c48721a949ae09481b9011e08b416152698f561a32933c92f116149964818927095611342bf522d807e48b2931c05708ee13ec20f5261812200ec050525f8426454292ec5eb0961496e01d80a722da1a2a92cc92f12a5495e23d80ae8baf016421145d38bae119c2e9525588d211bc2e852538dae1b3c23a51c38ee20f5c8e147f98ee21fe21b0c79d0fad0bc6168839305e60bc41b0805503de035c01b4ad9809a11242114ab5859e03ec19d82f293ab0b444ea4a75839245aa41dca7510762b6455a48f791ee1162928c8e111f5493e01f80a3249b12ac8f8c85511b6240a4eac3d506c122fe45f89d4931b47c44c6524b90b249264c0894ca48f1d543c1524589e205d2921c5290bb147be1e691ee86ab0b241aa524186120c140d4523f931e263253ac83b14e948f62ae8197028948ee18a83f8a473032c0a25237a456028a91ac0a1000a0512470c98111c148ce0a29231a2e6212a916d22d014148be278859aa45b1054915c85511b623a2914c8ed12de216a913c92912fe23e2912c09b018d22e64bb88b8a4471044870522181ce0b7a466c98f11991dfe3b3877ea43f0f6414f521d843e194a90dc0e71ecd486608b84b30a15485e45b82dea42b0eb435752138e021bf437b9126a3831dbc8e05211846e483e18983f894d70b1c3a18a6aa41b144c2e8520b8d421c2a904c4e10e71481e19f91cc94d71d9c1948a6aa40b1dbc1a391c0a4070f6c3725201811a15323c1c76f068e1e0a8ffc76f0f0547f619f83d107e547ee3b3874122ce1df4488d1f112210076016801d15720bd41cd8206917f272c40a89d8907f20fc45f42df858e0b7a8fcc7710f2e1fd28fbc987121547968f2812ea3eb0e741fb51f3859e0e7c19b875d05e547263b991c8a3e3263c4b8489d92c222728f7c3f9060e0a7a8f6c2d10f460da28f5c6a10fb525d64bb8974a3d3401c1338e4aa3cf1d643ec51e5907a25ea17bc2cf05ed478e36c82a2a3c322744b0897895730b3c19b82f294f30ccc3b382c70e86076c535c77d05ba22de8e38972907720ec55c881714d520ee40a882314f106be41d88b6835706ac18a81aea3bf06f48eec84d23b7260444351d98eb21a6431a872d0fa920ee41d886d025d475e3ae87d8a3ab04a404751d3922e251e4b08946a3a31dbc3a991c9060e1e0a8e7c76f0eae0cf43c151cd87a20fe24b1c98710d9210e42189630e31472e8d7886aa393180432951c7930e22da8e2c309060a027404d81a8a3871e8c3fc48c1908623041804941931e25028bec30122fa21aa8e0c7510f0521c63b082f4907b20f443851bf85a21dc43d18738a37b0b3c17842f5859e0bd28ddc139011d46e61e08239236f1e341a9c2c906a52b6640e8ad8a36b026c8d9c099018d46c612f86610d1946be4c78910854b1e5c3fb42a385460c4c1524bb583a208aa434c95b10d11f7e2b4815885df0b3c17747db8fbe1c743ed463f85a20d8231cc7730446181c32843fb8c721c7c31f43f787f60c141fb4bb3976a2ebc4048bb2993b31846498821192d326e6338c9b100a32728d6c75f0c6946ae5ee880b17f546a61e887f8a34f144c21b51a5929e238e4b788e2a3470c4c1f9450d8eda14328afc05322bd22ae4558977118910e62048438a34321344c088ae8487025c12148a192fe2282419c0a3109e20cc4718416a33f0cdc1fa519d814a466e2c0919990a2465e4ad8922a32b0ffc30c8045082d229e11182210dc920de41b88a6a32719b423a4893925e224a8c8c56b0e71228e4c088a2a31f0a5405b518d816e45be8b788a2a31715bc23a516b807a45ac051c09101454626333828d048502de04980b6a30f0d041fc51858a12460e38c8913130e2592475c97f11d54606379868aa2ff1984345517d931e23028bdc8a112fe212a8bcc061016d45de1ee879722c945d6425885792fe215a8b9c97f10e945c643b916f930221628b6c953125e214a8b5c1e522d3213c448c96f1121459e2598508a2cb1dc42e387f8a2c71dcc10f831ea2c3128c06141fb83da07ec01b515f88f610828aec7710dbe456e1138656a2b3087c32851578bf2187a8aac0a902fd454e19182c703c20de416e4c8d8ed61db464651518bf2191a0fac1e903ea00da3bcc7670ef12bbe191832d15dd) (ReplayFast.packedGroup 6 0x6ea458c04f02c2035c08648ab8922121445546d184d21244242844f089a1b4478887bd0d1a25444ad89230b0217b478d46d187ce09a404c848f090a113c458856f195a1b44346894d12a226044ad88af11ae0e141a5815f004e4b1c8b04cad87ce09a4241844f222a1ef4346894d12a226044ad88af11ae0afc1c282850696030c013815e91630f9c1348485089e22c4368c4850da122c6346895112b6235c458838492a73f7c1a79076916341c41a78fd890eb00a41034451853202b4246848508a2113c43a910f1d1649ec88d4875853202b4248848508a2113c43a8e191e2249ec78b4875815a121424883e7091e120c43a80ad090a0a6413483e705020fdc3ed8be50da31ed43de9116853302b4248848d090a0a6436888b1018a3c4a458c5f3053122ae6568ecc8da3031c2ed848509060f9c3688e8f04ce22ac84f46d1890a123c2ed88b107ce158c2488483089e09a43688181034237d43da868d129a2604443919c8da30fdc950809b12a60a045f08a19163e1b442c9847492a744ac38387b516b6165463448b18922123424284831d16446c789826b07ce4b3c455c853109a24bc4c088b1110e0afc0df828503024a8214cc0ad0922121422783f7053222ac78b8f1b04d20f9c3da868d12a2256c46b848d090a12447898563091e3c6466a8cd708fe02642418385069649c44a98ecca4e312142488cad869e3b8a4a9c16916be270c0ae859b08ea037c3ad92b49157031414cc491090a113c45582991c323c5c78d826b0f6a49c484f48ab891a12142278e8b223e446c13587b524e24b3a14cc48f09221214241856307ce0a6443acde51bd23a3c133909f10a624bc45882bf050a4a840c081a111563f6a14cc3e7091e1244242844f04d24ac40c081a11bea1ed4346894b129a25444a9897f1302256c4978875115e235c429909f05860afc6568e350422123c2488451089a0e141c482c9064a0f040a2834f019e0a626face931bea37c44558fdea56309a41f3848f090a120c22792a10baa0a1495887b50d1a25344c08fcaa5630fdc958912a91570f9c228844d04ce427c429884b109a24bc4bf8981116221d444382bf058605140a381bb04220f04067834f06620a6618088ab05314b3e2468485213e3a2a966c57f2597429c47d52c9929a260447d52c7850a0afa056c0ad214121964c08864a58b43ec24a8f08a58713e427392b4a58303b4433c96f10cd491643a897f11bd24564bb89148897086c150436385a20d8a056c0ad0896491295fc1bb257b21d44bf8884a577070c95cc903111b236c446444b891602b42258f0b0f6a3c3a95bc475256b19d43398738889703140568451089e112c95a90f324f6440a950c09b25414ad674187bd1cf946761f381be8897112c8ce52a9880e01342248420889702b42259245a1d61ed4877444ba55249142254e33830206fa225ce331d06122c78580ad0f5601a42255245815a1ed49548e330f56031c0348e8708970f9c04d85630906427c429884d125e26044588887057e0a140618181034206fc2ed844b248a1662959c209255f0b9c18f52a9a55238cc1f383f705022c7a954d2a9233b467487450ed92c643b424990e692c7122424390fe9217258c48552a9818e38cc95791050b2601a471992b3030206847e68451089a3a04052884b12fe21d49548146a567117c2318e330906175406183e707ee4ac636c828117c14abe22884891cf602941f38853125e22c415f828d20bd02b605690a0a55b183416b820aa55700cc23a52798252041a84dc79d06c53c0e23a8999881a1ce2056c999213602b493c8f030516417a93cc3e7089e0afc4578981129a49e2954c34f20c923564c088d4a54f0d041f852a38bbe160294fc2e702154a76450894aa52704dc18f523988a2113491c509b818a02b484d80ad1cf638cc0568451089e0294429892f12a649e634690eaa46b25441c28f0792b6235a719c26904ce3a0a42ac8db10a902b6227848b1e0e02b47198f0b1de21a3424583e7129a26044438181037e17bc78750a389da166a84fc451014938ce05681811e0e121c2278e33213e428c0d0868d1f7248d40628e64a46b114422692349c6738cc8cec48721f5222e4ad888a9c6702b40d080c51c653f2e45782be9c670f9c05681811e0e11442279279233a1a349498e3324f63f2a8cece8321ea17ac8ce527988a2113c94e8e3324f23f3a94ec451089e1134949868d1d064a140528f6f10a6212c4268049125e25fc4c088d910ea221c1c4814503760b5c064812909e2042a949c451089a252c91a897f10ea051c1a78e54a14f260448f40ad89163c2478380ad2526429a94cc94512ee264a949c48721f64a4c2278f0725324a743465299a1ea17ac94c529d889a25444ad892321e617ac2c052999e0e4a6487a529387ce122478380ad253a026c241844f08fe158c886910b07ee1a344a68981115e0afc14280c3004e00ac23a8675252641ac6e887f324a60d8c620815f069e3f4a94ec09b09060f9c951844f129a1a3494f4f079332428c1299044933309a41279066815b113c056868d09164a7477883e90916121c783895112b6248c4a689811332120c22685ef104e1f8495385811e094a9e2b19292a54b0274952529d889e02b4346894d130222bc241929ca54b035c3ef529d813601a40618285252f)) (q (ReplayFast.packedGroup 6 0x24ea9a7c4d508294d3699f8859109a02929a5c3390ec60bca9a4c7ab0d554d1e42580a2a68b01643188424a68745d405147fd87ae1e8c3fe53418c02194230fc61f125e232299fc28b22f14cf622d84690d5d4cee8bd8242a67313d421253378ce219bc99ac4e309e61ce2999c55702914cc62a8857ea65f23a4996c85501414cae42580a0a653145c09353278c1a10fc20b5325809a13d49835323909a0282990c75b0fb14c3e987931aa63f04740908036a63b21ec42e80b4a637032c0a2531990b202d298bc7ab0d1d4c5605d916f04854c4e3af8500a6231ecc37e8690a61f491492d530d8392090a8c5c49f23154c2e20f93098ebe18da983c449083d4c160378036a6071ecc37e868ca60318340f252ff85164bf442c80b6a5fb228c04986610516231400b8242a31b0a2c8c68e50a5f34be412152fb923a15fa97cc8a911ed4bde2288942a5eb0a5c12152f38aa223da978c49d00ea0a1406152ef83a200da976c557028d4bae2758738932f234c4cb528d8076028a942c68d08ae160292fc62b0c661ce292dc4d5083148f63a986010c6d48b64ae86c6a433132c2bf520d8aae469e0658148a313035c0ac516788ee015c27d8424a2a3157405350ed893610da84dc49d00ea030a728c661051609124cdc7a307ae0d8a4c7c29522f1261e0cb8963130b003405a49818cb60a54364497f830248324bbc0b7001e090a4b7c091245925b604a928492d7024492d4833807e20ca053c03b014d25a61348e50803b0cdc00e49678eda48624b1c095247925863b5925e92af12648d34241812e0902123c097048d24f63b591508c931dac32446478ed6191a20ac3ff0829092604b8248848b025c122493b812e462220cc3ff0831104e1ff8412882f0ffc20b435785920d5a284c76d0a1124de3b691668ef71d9c3bd477d8ece1df2285c76d0a151fa63b487e88fd71da43f547e78ed21f9a0a5c0950295050e04a8142829302540a44147812a051a216c401085910c62008430828b02540a240b9812602e216ec2c705b90b8616382e08167024c05940bb812602ea05ac093016910be200842e8143024405040a58122029249ac2d1213523be87688dd890a258a069c8dd01a520be46e882e91a72374469489f91ba227a439c8dd10e5236e4bb88ee909325dc424484592ee211241cc8db107122a646d88a8912b236c44a487f91b621fa430c8db10c123164c088c48033260400c488f9302223a48cc9351231243649a890c80cf2584033492f92c224f2228c98708a124a64c38984920f261c49d48cf930e233a420c98f108117fe49785fe920b24bc4cd48d9925e236225dc96f0975085e4b78216906325bc41848ed92de23b2463c97f118d225e4bf8896905b25fc41648f592fe255a479c97f12511c664b6871891e325ac38c48ef92ce1c62464c9690e3117fe49b85fe8977241c25d48c7920a12ea22cc8f308b123164788458918723d422c489791de1162180c8c90601218e463830090932314180484791860c0210bc897042d034e43180d280cf211c03348419082019a422c84500cd20be4248066803320bc00c48399072006241ac835003120c64188018905b20b400c51798922024c8bc5263809a108256cc40715b1495e04c9256a43b1dcc90e42a58ee20a922ebc4070bad46a63b891a88fbf02743ef415b813a056a0abc09d02ad057604e815c82bf02740af443d881210f221ac4090869458604d91608187026c06147f58ee21fd2577c32f15dd0da6168836886cf0b441b347fd8ee21ff23fbc7710fed056604e81588993102c26440af813202ba20fc407083d1fee3b887fa81c30b5407042f3859e0bca329c7730ca5456e3b9915a8caf1dcc32b464f8ee6193a8a9c74d22a545663b991588ca31dcc32846558ee6195221dc409087510de20484368c171034305441d880e1072212c4070849108e20384228843101c21041d585a6075228dc7750a3548ce20392ea8e571cac946515f880e498a646c7671919256e203915e925b256c49640a78122032c91980a6a5d7016423b84f90c661092974c49b08e94b3e2b392cea14711dc85152e789324832972c7ab0b392576497895ca5c711dc20384ed08494b86048866104be496a96fc7e30d914b760268477080e13b4224841ea5b701ac036831ea5b3469434552d7888200fc25688fb109a028296ac44d041b1ef42c04205841a008410252d387e20cdc1a08104a5a3066c18f52cf8aca1ce2876d0ed091a123c88e52c7821605e2958c83710f94a6e4b88778a4f70b6c07648cb860223744654877930221da8edc0310215247e8ed891ea4e31bf4892522f8b961512728c26b1ca121364c0884ca13f102c23a504b84d609448254f1787de42ca728c2531ca13c4604e929a9d7729b453e880914ed248e491895b11c937d63d087f899af1ef43464bc3a3420b0a5e0cbc1177a20245e14cd59f1e135486e4cada3420afa1b2c2d107aa0d924b2c5ed0b0125361688364928b1ce495a840d08e9235e1f382be916725dc4a248ab91b622ca368c4bd0e710a662f9922e815b02b42428299215111464b28718853302b42468485223202b414c848522410a662288299015a1244242844f089a09a41f386d10302031478887bd0d1a25344a8898112b6221c46b892307120e142c182d7099622ac4588ebb01ce) (q (ReplayFast.packedGroup 6 0xd963ce8364aa27465c2c255118fc616f2a87c061085d54362ab931a8b07248c2c1550b8f7a401aa84c87f124d541e20a9505924615faa81d1f1095d540602780531e8e4d3c80854ff816a4eb40c08f11206553f62209494a9f704dc1728104a9f3094412054f7800202d2972c661048d4a4601f80a3109a23ec42788e308be105425884ad0996176c9729290a9eb19847ff54f3a4a210523efc03f0141009e00d80270ad205a40ae87df015e167c1ea8399126953c612f8ffea9df227446454ed888e023c2968436a9d73b6c06294e98142392a0d7c1af05c1539e1098230a9cb473c10146b58e7e1de2356c6ad08c21ad2a71c6d5044e1942a70c5c32351537e10d8236a9bb15bc0ad479b806e49cc110831e8f331e643cd8474a78b015c22193c487930f243f354db851a0912a6cc4410955535e3a1877ca9ab0e741fa54d38f0e1f9aa68c747065a0dec91042a587b61b6415254cf8da61feaa66c3ab15690d960a78364a997113c47e84aca993122c256949b016d531e33686b0a98b1e5c3fc52a38aa24a8aa61c563093e11d2a60c001014152fea489494a97b49542e783dd0fed52ee0e68215048552e697b89609177227445d542ba8564622a5bd39b02b152d62b4859aa96711bc2cd54b1809e05bc05754af89c252b62779378a5d713fc97554ab8ade52a60b09188a94f0d2c2b4815ca94b145409354a38aae15faa50c84d04be0292a4fc831109d13e647d84aa89cf19c433784f909ce1ce2a4ec1c90031526e4308902a933225c47c531981964c62a4bc185016952562f584aa912b22544aa4a7584ae29d20f2c1c903c9524e47688fca92347c4050548fa5961612a46c4a10ba1522e48084aca91347c405154878aae2312a42c85711594a1e09b9286a90712540c880b8a9030a2c42b88a1231e51fe007944ca56f102495b547d90ae517aa3dc027011d51e62b781b0a8ef07fc084518d84a612448c654758cda1b9aa39c1a11e2151c623380bf2311515e3b09456a8df035418f522da45a230a9efc28527bd51b61b187a508e951ae9b785baa8d304a40855371891e4dc2a21c8771146510c0a254678ada15aca1154658cc2094c34592591185518e0228619083151863308896a8bf018424880b4a8bb145c21b545b8bc24cc40de84cb24f14f7620c84cb27b90a662b1816f0531516618c81b0a8af07fc8de54558cc22312a29c4f5282551462dd8503086d4ade24d92b6a89f0a5405c544d8cc2094c121544b851651263308242a88f05749cc8158a88b01bc204844712ad510e0098242a31f125c8c7544189aa4d3ca1fc923266150f63d985ed0b0950ee194877aa8730a5c8bc543786320a82a1ac605087950ce2cf859b0eb61e6439c543189961052a17c0cb27a90f5e3d183d70fed50b621f8956a8570f540ae534f80864d3aa14c8f30b75509e2b98571284550963399334a847189c3168738a8434cc4a0fd3ad283b2184493541ba5ea45bc8bc54198d8e257442f5417a76e02e2a0ac4ed2827110c20f5319812a1004030818500324c62a08c2230c0e0752a07c619230150362f98598a303196c8c053e7809a101c23c9263083e189c99b93e72669502e09e8135063d502642692609e071f1c9bc8f02a80f155c9ea85e122e64beaa02c18912d9500e3ac8636a80315749ffc493112d4ff68cb857ea7f70cec17953f987a60d8a9fbc41114dd4fd601880c904120b5c07453f385360a7418f53f189d24de29f7c189037d4fb62b185f30b354fae0d281a7063d4fa626593318bc24cc29f3c57308e94f960b293e381ae05729f0c47502ba1e941b153df8302030a9eec0c90026043416b81e6a7b707c401b53d98aba25b29ebc35511a7234c38c53d5831215740a2529f82764a7a9e9c29d25414f463338242a79f01c4039831ea5a3067c96853cd8abe15849e5c4dd121a23c29e4d37908e947de259850909ba47dc48953c780ae4f1623c84f5083d4f0e2ab8185263a05129e0c02904114efe95a918aa77b04ec9da53bb8cc2097c123917b01494ee68b780b8a72310249c853b7911621728ddc04923754ed6098831ea76701e418f53ad892a4eb29d8c185247202d29d7c0cb01d54eb60c880b4a757035c9d4c049274f13c409c8106a74b143c264517580c212440c280b522ea02829d1c4ed083d4e8614b80b8a73f11f43e684fd0b414e76336918b813a462a9cdc5a102ba4e661ea8934a72f18c48b3537ba6f6028298bc60d262d4e562ef857c906b20dc41a5393890209dc02880aea72319b4974538fa456496a9c6c0a1271721a4428538984c6028a9c3c503099615229c2d34322f14e0e24a819701714e060f58036a6ff04143b18106a6fb028c9bdd22b082d4de6338866f0e714dae23e936aa6ef0414083876323794dd621882850c821b9297ac66703924bd29b9d2cf0e7219c423a53718cce23129b7c8c512554db6203847908e94dae38486aea4fb015c93e535388f24d4a9aec49526b948a60188206821f10c491491788213043c00f8108a6d31f1c39c53678ae21ce29b2c47d0d564d8e3e6909f8f8e4b3c84f8738a6c30f4c49a535f89aa25ba9aec19701694b8e02c863125c54d6e210841f08ea189c31684bf0ada1ce29acc347046d25de429884b106e215c4bb5357801e02da9aac479088a4d4e3189262a6a300f40e480a322f6) (ReplayFast.packedGroup 6 0x440aabec5ef0bce446aabdc5630932173aabcc053084955de01880210215476e02a91db041555d68f0877caae702a4140557189661372ab7c3cf254d55b647f84aaa49b493405052e988124ba2ab5c0752ad3127421b556788224372ab2c1dd03be0e22955d2ab02b9558e00d93c0aac3122437c84acaabf0154085955d80620822aadc04d08495566248950eaaaf122c255555584da028aaa9c7cd229555463e987d10c69553e0b881088fab16343ad87d4aa9b171c1ee87faaa973b6c77e86191e5554e623f8173015d2f660e8846b08e2012c036803697af2c7458d836d163d2f56065803b2a7205225e7cbcf17ca2f541b68bd8979f2f3c5eb837517a12f3e1b8837b179d55261349094a8cb025ca3251f78b5a47daaa3cde30882372aa99c1012a65551678481971f99550e01f80a2aa83122c05b553f91f212b24c3d17310ae12544c3553d909a23ec256537b807e4deaa9dc11f006d54e643d8851014554de23784672a6b1dcc3b886eaaa671d8c17a55319c961864753552d90ae548624580b88177018424880baaa17010c20a54ff895a010ca79543b8e8650eaa7ac8cd130548de01f9237082953c624284aca9d711bc233948b8ee61dc4370546f80aa0412419c3ff1065516e15f80ad24ce522a945c0cb22e34e0c4b1d17112c519f602a8109020e0b3ca374433a5b6023a055c51b08661532004c0ab202211dc81390310bd60024819945b0cfa23ec257848b090a3b6c945901c8cfb02ac33e9010a8b702ac808902708f25482a20c65b0912225a33fc4b10d1610fc30684228cfb11e481c847b1c962134a7880a4801302ac808847720621544813847b1c9611e481c84870cfa16044b480088b7f060428185be8013024405080a500121a1433f9499095d19f6048891d124e465c42a88ff0142029425780090cfa225a055c0ab204d50b613586f30d1950a60c085d0a52326140a2497f8aae051227cd26104e346642bf40abaa5e02ac7a384f912fe40c4138901d24f353f4220867991f623849a7427189f202ac7a3897f20625104819927904e23e7c03780ab1e8e135422e92911c9612040b39039200e1ef433c8584a5230ffca16935e92ff13e40558f4708fa11fc81c8e4b24c225a642688fb0b271bfc25744f984e23e7c27c903108fa11fc94885932a5a05ac81c828312d21c2c5fa44f9891611340558f47008613542bf892710aa53aa138c0ab1e8e1174138844d0916121c2428edb2066407403a84f9206213542bf86799242238ca16934e89f3117c22d847f2522164c725897f12d909c60558f4704e240cc27c8557206211fc7259261109a23eca6c951889f309c481994ff01563d1c09f809500860ffc27c903102ee1354240857f207224744909197112e238c47f925b0cf212ba27cc09508fa11fc81c8e4b24c2212ca7a889684e302ac7a394410aba0624818896d08fe392a055c45b04e210fc220901d288a01bc8198437090e140c055903108fe4a440b28e4b1f3e1f7c2f2855d031250a442540ab84e2110480e94452066121c2a885dd28b609c4220901d288a40cc2ee8551087e04e4024806f011e08b422d84370a06121c457892b0b76060493c8191031202ac76d8f9f0186058c142900723d20f9c15d427189f24a44818827111f6542a138d03d04e213e494890310bd6113442690a70fbe392c24090390f66160227cc27109f223eca8590312a5a12c4a97c5ef207954b623e9521a072546e37d903caa1717ac25892d58e0240f227cc84d214e1f7c725848108fe05b481c9031200e17ac96a427189f240cca7f827111f6213485387df1c96120423f816d02c240e481890071f3e17ac3de93cd8aae1602138c4f9206653fc07183ff1aa23534a4a84ad206211f423f817102ca40e472590071f3e02444b787df04e22154419874b0c1e19e49e688f689f3542c818847d08fe40e4725951b0bca13e2a85d4950bd6154447d945b909a429c93c87df0b02392c240816d2a1640e293cd4ff206651047a395211f3e516c93c9494a8b753fc81994411e8e54847cf81890aa217ac22d843f08824074024806f086e140c2dd892b1262429c43b888d27aa0324a2d54418aa217ac22d84d5288215fc21f8441123a249c80e88f310aa01bc3ef84371c96140c2dd952b818a064476d5521a9fe40cc1ff845f08b6462406b815d07aa54aca4a88fb109a1f7ca908e4aaa57353c21f8441203a012409c806f011e041421b8439067254a628b9162aa4f01bc21b54ffa9fe54962209518aa47154424388c4aa43154424090392a033ffca2ac09728a949e647d88e1269e3d1c481888d10ee429c42685e10fbe062499893d51c9606f426580c92a0249e2a7fd2912062525447d90a7109a17ac3ef8e4b090240e4a7f8f9f0aae16043d9903ca9ff4a44818949511f623849a78f4711f2215ca398edb29fe547e0309519a88a4072948c47d08fe11dc81390391c96404481e86fb2522547c813847d207240f437d8477202211fc725803f08824074a2290330bc612bca8c88faaa3f409c22e848b090e121476d9033203a01d4a16902708fa40e481e86fb08ee404423f8e4b252353c4948551d909e213447188fb082a12ac26585db0b39168e03084308b3b167422f85a2aa3700fca8cc84d29e2028aa8bc26b014953de426885729ee0282a8ac28b1ffd)))) (q (q (ReplayFast.packedGroup 6 0x11fc01354fd890a53f2a76c06f29d94636030918ca6e3025c9b8535184a24d424c0c6f3130122de19488b6ac971d14b254453802e114ab56c73f0ef9535602494faa6bf0cdca6a48c787fe4d7a2ffc4050bfd034e16680d28807100c46344bb880612ea728c2531ca1496e021925aab8f0124ae355c980965722b18c3bf2c61168e24885a2ac430f14b1054d78652535a9d2c56b27490a6623f8298a8a7015ca2952d9a5b2105aa58c47f296157f623f95fcac270e74b095639873e58e2ac2c0532b0955e623d9578aa670ceca9954cd8eba5332b55c7530f055aa623486b0a9f353e46ba5389807e4e22b53d6a30959583623e960c87070fa41c156a58ad24ba28bdd17b048d5a8e9288416a75705949d556a1823206c2918c7df2462050a960c03f059a0b1c96087dea9f300fca7c917b2b4d5a7e19b83f8ad3b1f4cb41568d8de61b1a9c4d38904c6214c449968cad3715442dd569991e616f2b4bc5510bba1ae436095bd244e16f2a88c5df2a215a161339684ad2b08b48dd53338fbe48c416682c92665527e16682cb007e527c3ef5203a4061b828acc60122b15a4e22391baad2300fc16682c724c2135496055cd80aa57329c7c03f271e4982b47c5e9095d5a3616582c7007a079aa7cc2c905960a2ca7c52c1a582213ab45c3ff12dd5a262f5857ea4af014c92b52a582ca4a92b43c44524c55a1616482c707ce0e029a6c2cd058e00ec9a646798cf25252a07c265281d50362b1940cad0715a40b585a0ad031784b3fc55109f159f6a05808ea74f04e49d3567b84d659e6b0f95e892eb25d44685677893211d2a3fc8f910ae23ec451828b28fe5712079c0f3006d161e2c38474aceb121c2ee84aaacc7121cb3152afa5de4abab39c5510b0159c642189830f814f2e23a8999881626629cdc47f02de035c2b4939b29511e3e259878f279559be4218982acdb09dc359566b889a12aab34c4890de212b2b33c4010aa2123444b533980ae4ce2ab6c57f090e465cab65665892a51429a2c4792689504e0269412a82b11dca0a54b588fe52d2b31c5e50955574e0c884950bc21544ae9566189165252b1dc04f015d4d862a893fe932f0e649b046e9878a1e4c1a989970fcd1b8e37484690dc522deb1d88b72875597e24080aeacbb035c0ab52ef881201e4977565b8c7611e431b56598a2a1742b2bc7fb23860f441da56558f1a1f02b23c7452c8d594e2d693b2aca3085435e893c803b1d8c080801cac9f1cfcb26c3330ef5592e1bf964983c20b72b23c6870f1a0ddc3df564586661dfab21c32f0efd590646688b4ac7f0f4c14f563d8e920b7ab1dc74305b958e619b96378eba46f2b1ac78d06a958ce1ed87faac6320143f4c7870fd158be1e986e6ac5b22848b982450482115c0098148ac5724a44b953b9892e4ee497a5629a4a212ba8b4c0a322d2079ab13c7c72b8558962ab814524620292a04d40911f5588e1748176ac431e4c3f4561fa3e20292b0ec60d26f5212602e805f10910fd61e783f4867b0cf4179561b93221faab0cc33d0eae46f29bac49126e9585e1d485a0870f028c1c396159e0e2142b09c76302062ae2b08d23f1131583e1e9863eac1b1f4c358538d8bb612ba9a6d38d01d12766128934c938b27142bd89d8ac170afc8d080a2ac130b0cb03d1a10149574eae985baaba3155c1a795d12562536ab02c21f046d580e1d083f6a74f0124a3d93a6ac0302e4a4282be86570af419582beabff098446b55fd82e65792afdc169015d57e613380a4abef072449d55f5807a4e22af9c7d10e7157c60678111028957be13095a0abdb0a2cae295eba90a0af2af2c0512bc957a62f584aeabcf11b437555e584e602ba22ac3e908a9536e33394daabc70a2c82c528780964a1aadfc075120256fc4ae84570d8955ee289957aabc304a40e155dfa5961602aeec5a10a5e167aa4cc46d006d12a6a4c84a8abb701740c580b490eb006c43a55d9805218e421c55d79152257aaeac06f0871574e4988861016921f62ab8185028d11563db838488a7114c00a84552ba20d3c43e8837048d57461a78148816706140df8887110a21dc42b80b9016611340068144ab9f0ce417755cd85d2080aae5c16328e5572611981d10405571e06a81310215571614580b6ab8718bc3148738ab83540c93055bf893a240447c895d11e616f42dc81810a06030c21e82850c821b2aadec5dd2b77121c25755b98912121c86c55b7809a108aadac2c90786232aad9c5f90c9156c625180750c9610e2ad7c4890de212ba955c09d0ae60d7495555ad80660572a14c491285156ae3178629259d56a624484acab4f094405155a58cb6199430f55a393261fa29bac06110ae23ac9ba80b685d7081c10281d305d61ce222cc0950cc209741a78459118621ec41b814900264b92ad0c3e705854c1e023847b260d567e2f085510419567612986ff0cc212bcacdd2c90d15566601f8414aa1f17e432f92f7127951462a888f310ae17849d6819100b65142a14c8eb10ae0184a8780b50a0650a2a5dd4bb1279565e23e846f0d261682acac26b0145564e2c0932d124d564613880a292af10242218956ab1f48c4050558d80ea562e2048956ab1309c40525587856606fa9d9c117126d01de03b93b2ab0b11ec20f5583807602848f894f0a96b05a4a5a558192fa1df2abfd1210882) (ReplayFast.packedGroup 6 0x4de26fcc17f2d8605ea6f8c03f279a37668cc80a29bab117c23786b09b2b1dcc3ba80750879364623e86ad2b2e1aca6c7c4d52a0a4d3a6c6d06504ae40726c4c489090e44c26bfc44121e535d681884d51e8d35c6a4484ac9acb01c40d285150267035409981269abf1dcc21e4d5783924f426a1c47d26e534c623e86ab08de1662693c45b2d51348eb5196629a3b41c48918fd90cce500268acfa9285e41ba67bd02704ae41c2679c48719df157444b491b8aa2199c9ff48e98aae15447eb48838aba06240a348818b0216142268411095521162f585ef2101210616782d1076d20be16a82d102b91c5e2448f908e2b047408c946e8e2317942f7913280cf019cb594383888212b2042c6592691019e0428067049600fc1c180a2870f1104a7842ff8c1a1aaa0f1c5ef2165021604287d300ce11f412582cd059200fc051884b22e6078c441844f08ae19640a48d3102d6019c125803f0146213447d884f11c61f4c23e85692d06167c26585db0832183435586ed095e37720f1c24b007e028c4259173059a0b241638d6503c6345491893d5029235c422682ff088251146af42ff909a23eca8e84ab074e0e5c1d081b7184d078e01f83ff01220b2c16680a3109620b402d856902d65a0c2cf84cb246e10fc2208d5f0a3a55a2042c1e324a2363401f83ff01220b2c16680670496028c425882d00b6213447d88511116214c46c883705fe220c227968505920b2c12080850bd657a40c0958685ff37646ab41e39bf24ccc698806704ea092ca7c86771bba0e1c01f80a3109a23ec1ff809105960b34425882d10a620dc44982c905fe078c1204387870e572c67b41e385960b1c15881e31a990bfeb48836b05fe1c5417e871119de2204a7e816328e621141c389890e021efa033c0672d651706051961507010e0e42988d92d0a364217dc0d702c60154174810c85f315cc9b3406780ce00fc6f88d9080cf0be403382cd05920e0c17d884b22e634c40a48457110635d217dc03f05f50e0e30687d308fa00fcb4184cb083223a442a82fbab4e35d217cc06705f649443ef885311b25a1417c42fb80ce0dac17d82f91baa4ccc69342f98c1a00fc050884f11c610649bd809107fe527ca7c82ff05fa19dc220884510822624435890905f25a446fc42f9807e0284428888b0e2e0bfc17c87150e22137409785eb1102070c1f787be85f7019c30682c705f637549c496911a8633ec17481631aca094458d42fb8c1a53e438b82ff059a1c5417e82fb05920b2c01f83ff01221f7c429884b109e20dc479882d11c6016c20b8441108a20bc4c9891b0a1635d412888831276090422784571c1e0a1425180c30302068470185bb0b82178c3f3408585920b2c49d82411a463652033cd7f010a0e0c376803f00ce37c48544067807e019c6f882cd059200fc1ff80911a3a48c4050949f0312212c426805b1b1e45cc47d8149089a12b496b843f2b163622033c03f027e37f46f894f905fe0bf417d83ff012233cc9308851109a527c44588fb00ce42ca6fec03f02ca51cc6f8803f1b1e4b0447d884d1bfa028a960c5e52b7535fe0428d7f24a342a46ecc7df2c2a5a126bfc0851b1a4ccca7c8d7f0fbe214c46c8dd92d0a34726ecc0850fbe214c41b926707061eacb6086ed05920b2c6fe838703424a841428241057e0f9c6ab4d7d882a34be92884b09a470a148b040858706021423e87d30d66196469188831ac9348e33686590dda348c697888319de35f46ec8d14a2f706d42574dd9a4624d349308489036a540a697c17109e2565a691c7d308fa5a0c26584f111064b04677488385920b2c01f825122f6569a042c3831106375499996910fbe349c67d885310a2058c41b888b232e51cc6ec85e10aa24cc42c084cb0f560214683c45f17a711bc359408581ae058c16482cb231206046b281bd037e09441208129055e041c0428b0691071bb41ff80911bf24ccc67b88830fbe527c426805b11f653f4ade925d1a462f4c6974cf7ad220ffc04887df109a527c47d805b29fa56f492e8cf71a0e2f4e21f958a9107058ca39838785920b2c3ef8853109a20dc47d95e92b7a113c6b88251048d066647d95bc80cf17bc1f784b1095e06fc22084870332019c4414383a9f21ab43d58bd3070635fc85482c9058e00fc1c34d7f910236321c3c267070d0e0e35687ab05920b2c163803f08fa1abc32c8dfd0146214c41b88d9048e355c1c18d7e9bfb099c1288d569b1b00fc6c68df184ce5a14b0a80a297a71ab43e987ab17a637c46ea93332d221f7c6938cfb10a2058c8cb9473254637625e9c7ab29f22f4c440d69126660bfc17c82fd05f60ffc04887df0bd62144426949f1116465c47d858129fa15444228841110221ac0cc812f03792f4e3e982c71bfa1c041f78bd304a235aa5e9cbe1073e2f4ab66c8a912055b2ea8180a0ad93008c01a8202a4630b341649230ad8f128406156c585c60812b61c0d702bd5b0622d84690d655026a0484b0a37b1d848de56bf8e3a1cb431d56bd89c216821dcc77502460c7a0a7c3b1029e0ee2b5dc33707e95ae647a88f8a5bf124c96f56b78eb218eab5ac41724a259d2b59d4f919b55ac630687ab0d595abe1748204ad2f113cb4b41af864e06ba98cc49126314c3e021930ea5fb094c97e5657a3f2595a9dcc2972771574612795d0804f)) (q (ReplayFast.packedGroup 6 0xfcaba0c3cd05415cfe20b91a50d1d4a260e29288ae7b5cb495ed2bd0b614afe0c492bf285d5cee32d848f112d5ce632d848f1189461626984cd23095cde1269072ae6b0f443fd572b89ca5caab6cc4f12db14abe02a92aea4d311fc0b48569015e49a42d0525d91f64972b99c0970cc2599aa89d34f09aa544c4725731831215742de572f8c9a10f2b96c34f11055cae06c93a4ae5352c4b889269849649a2b93c6ff04d25682b92c1d30c155c8e281958aae431984129868c9237025c48d571fa802190421c571d87ce5c3ab8dc28d1c795c661168208adbf5b7c8ce5717869e2d22b8ac65b0d194a1613487bd25095c4e2ed919cae2311fc0b785a0ae1f0a3412782bea7c705849f1570d928e25e296cc6ff25b133ce04a8cf2ae171d2c8abd157127a250449c5469837a0324a344141818a0502b84c84312e1050665c80c502815c1e379912291cf079447348d78c32079209bc13711ad5c161d38208828305047465437862a50dab81c8a128995c061e796ff87420fc245bc37b116d5bf68f08230adf70b3c169820885df07cc19c83a705dd5be62f5912c828303140a056f7809204c406a8106adeb1c0494b42e5826e0b94aa756f387c6064c0df414182823a9ab78c23504660c7a143c2870512211ab77c16302b95bb6103820905d20a02b75c919126d2eb615a82ab17595b9646088990461257e08c831e91af0b9ca37489b84d2235a0a0c95f0282226cb7256e98116151ab72c6ff1c963a048ca848511c623f41c1490985d2571a2d8c1892339050637f895f11363a04242838311f6240447c890311d6223448496e52dce012ca6582851cba499c15f83e71cce0af411688a3249232cc65b81d707fe025c330917f0b62513412288c50c1a07141a581410a9e081c1048e3b074e056ab72c0bd1213257c74084850dfe0e0c481888d11f223ac480895d11f601a444d83ff2dca4a848b084a11d523a7c32d94cb0bca242472e828d26e216cc36456e59d02121437f83831206223447c88eb11f62404a6596e52dcf17bc75556e5830224266598cb703ae39742d8c95d11c2228c43b924907fe025c330917f118a1a34484828d2da624ec364800f0b6210baa65c2531cb9475611691d492131e2c129860f0c2a242420a8001085e10c425cc4b925ee52ea484c78b04a615e425a845111b6210c4a1891311a22424a5d84dd086210b40078063289a4b942848289285e46741aa495f818a257a9f2c66104b24c3296cd195008a186413288e329964b624afc95f27ca392a4afc0c512bd11662ab8458adc71be48a4556987a60a8271ec24f2ad1257e4af849d00d2226c2239445086e10e475085030c82121c2f29663120223e44ae88f32b1638f4b708ead0df2397ca00c66728015b8624e8069088e10e432684370a2e1024999804b27a6023c11a916325a25b3aacdc04b046a566ab6fc2bf2dbb060497856db8062080ab6cc2e92a9d5b5e0d396cf853a426a957c09b02ca4a9406b810d0336067c957495f92be2404b67495fadae3974223849d00d210e43209445196e32cc74f895f1d515b5e72e849d00d2111c21c864d24ce496420493330096511437f83ff012e1984129917f0d1a32dc6598e9f2d9e1854307848711f623e467788972a4638ec2ac855b27a6210c0478983045a568416183ef0f81365624e8d9483cb099492c866103ca45fa66bc26919ad5b56813940f224545fe129917eada71bcc32d895d24ce4964129828d0d1a1b2436382bd057e0cacb18961129cd079641b889303ca0ac498656d188823a02b67d4452d871bfc9608e9eac2f0a343645235a46a1a329cdc8b102c211fc2b494b12c2e4e6ab59c01301d957ee23f95faad530a740d39160ad4b0a7414d940aab2f09943309596ad230fbc2f381bea5f715442f084d525f55a1604a85572bd25976a2088f88b3717cc23f856302e6166ab0ac0db02bd565eacb9472ab7705a4acfc5690b414f4e09e940b25a24f4aacdc2e70405355e14682531aad565e94e930cab1706242ae85baab0f4924457556987ce0d3c15f962d115930361f3834f181954c606b8161020d547606b816328dd541626a9330a9f305a4a77c56902b5527e28e85a0a8d715442f0946a99df02546774d579aae4a74a07522d8ade5b0a4afc28d04a6025c32d86f307fe124c91686c70ab2156c4ac895f2492228c455940f0d1624ec19582bd0c2a183c0e694ef046151ce30c82650d15500614686c6a7ff0714103489b913612749ff489b91364ffe9e88441018a3a0244dc89b27a24f960eb80c51cba3a9ca98944504b24f925f6c1612cb9226e44d843f00ea10dc06293d11cba3a9ca2286ff04a63a7c24385e52b3a10443858bf50a3a2fb29f2c6ff0cc23a7cacd92c0a7b71784acf891f23394e2623f96a49137092c03a843f086e0ffc9c4836b018a09fc02593d11cba3a9c65b8cb3288a025c37f86611d3e121c2f292c12b3a23ec48086150c1e4924a9188c524ce1a342ac855b08a2236c44d89890f820fbc38582c3057e08b41088231011e53b41998529191d4f460628e8c8fa34dcc2cd87d1259d4e260628280a6e7167c2ce84ef259d4d9e2b493e4a69b17b49a4c3eb037d4cce04d8069009649ca928d11f1efe50bc7ef52319faa50bc7ba522984024f6a8ccc01f245144ce16782d3041537f6417815d01be) (q (ReplayFast.packedGroup 6 0x15494f4141a5a2426a053c141031a111ca2280a7007e070425281392242565442992592daa00fcaca884f10ce214c92c970704d604a424e80692bb2102404d804b006e02242ac918122fe41d22acc03f0c1a4fd47bc44a5807e4484aca885324b25b54b83803f2b2a214c933826b093a01a421c872b1b2a012c047822d046608d415e92f1007e5654425809107fe4b4468e911887db563c9ea41c182820634053803f07da1294aca8853109645cc0e0813d088e127403484390c9a08dca2291191b2a102404d88ef0106156493993d2838300fcaca88511116212c8b98139025251146ca84092dc24ccc88c96a5213606040e09250894b04e4223849d00d210e432694451b2a379c88d8f7b2d4a4f4c84d8fdb03024f621f6c141031a1274223806908725114053803f013e024420783ff094a09acaca884b11ae0fec9dd911907da426c36f827f17fe2e342db85b328c241c2477d1bb1ef10fb60c080a7031a51140a084a5007e565442988d722324eec428888b2d220fb22acd42f2776156246bc03f2b2a111c24e8069086e145ca228d950812012c999808f2de20a7484d81811c0a44622d4c3ef0385156e20681d3006d15667cd81e51a290fb6499902c8383179c1f781c083770b3c085418d8376050401f84a52b2a2144445885312ba4964425826b014e02441ff83ed027216a40c081891fb243a46f18ddf1bc237747bc848d11ae448c32d86f323025cec2ad86150c1e1564228818c91af01a4251916105364f4a2d4c4a50376050401f959510a2222c0538e0287db16940a0803f2b2a2144445885312ba4964425826b014e02441ff88d7224623bc8748de11bba196c37991812e76156cb338cef0c2a183c2ac91111fb2114494b92a51ef246c40c6c193031a16cc2d486c90522211c1f6812d0385235e0a0803f2b2a213c4718853106e212c1358069014e027c04883ff11ae012c94b916121d2378c6ef8285053a12348388661048a599c6778897069644447ec854f02be056c06d816b2de20a0404793272331235e0a0803f2b2a214c05388d6a77718648135297830246c2938c66120e146c601f95951c0b21444458e03ad2244924b7c6fd252d24ce0f290768377050425280a7037643a46f191191bbe1284950828512de448c14e829b281624ca4b7c03f2b2a214c4ae926724b209ac32d86f3091e503c364942d06560afc36382bd2c621914b08823092670a142508141007e565442788e310a620dc933826b00d2029c04f829d053641c49f2944d204e0714025896f011e10fc20b860d2dda24cc7bc496f845a49c415e49338096377c6f1809f011e10fc463937b222218342f985630412081cb2c82810be30b8c18f41bb8282129405381810be204a401f959510a2222c70181ba8be3050425280a70be200fcaca885324b2448c874848f281e5b4c83845f18282029c2f8803f2b2a214c6f191191bbe06940d396f111ad17c60a0803f2b2a213c4718069014e027c1ff85f11bc644646ef8f79034a069c02491bb087e46544b7937b204e132c306955f05ce0c7c0e896ec8be3060401f9595109645cc429806921d244640d08fd924724c6c2af85570ac217c421f808f0096235e81388d720e117c66ee8de10d6e00fcaca88511116212c475885324ce09ac1ff896f26f6136430784511286244c49985f11c070fbc89245f1837e06ec2f8812b0dfa142416189610859156e332855b112d2f562b4815e894b4484053c0a70dfe5d8a143c4892eb1029e0a09773014e0a1ca22803f2b2a213447d8853258240cc30c81e521050a1e0a0803f2ee6565442688fb2582029c0eb944510a60a1c89f84892da6420a143c141007e5dccaca884d11f64b04bb280a7288a380c702804b093a10fc03484370a0636544289197109e219c425917310a6499c92c826b01220ffcb7090831fd219848d8917f0e8a1834208860f277642b49ff844d094a15fc896966f1f12032c5ea931b2b4203ac25d878d02220fbc0968451050e0afab37c1392db156860658bd5097659ba9ffc84d11f6212c25795e9112e17bc2b0855f2ce14eee135809f06d656841a78281045a4ffc9dd496b827213c42a640a7828200fcbb9959510a65d9422080a7203a18640f29064814f110401f9595109a23ec96090fb0942372c6e38069109e219c429926704d610fc02580a725420a144b582bd091208b488296a5011d25ae47d84412ed612ba053c04b1b96371c034843f007e06040d281a1034e3f34b7891bb011e3db409480cb014e03ac22b841112d55dcebb28441028200fcbb380a3109a23ec8819445258244f2a44d48929e15dc619b831eaecf09448455765aeca050401f97670dfe565442688fb095a12c424394452edf17bc8a0576d890e450a991c03f26455d9ebb29445028244f42439766aecb050401f97650dfe565442688fb29e25dac258566facaa1e34b37576b8bde441abb4c5ef09615d96881976502814006131825120015d9e845913d04a217949275765aec25d8e380914aaec3121404892d6a61f155c987575f801e5122baec34f29b55d6e27b82ed02155426ba895092a195d6632d86c6aeaf4d3cbaac9232ea15d4e28181812d355d462ab974f89aa15faba6c2e702115d2e0f98108ae9323144ac5747812e5182ad2d4551cb9198e33195a4ae8b4b243485743879a) (ReplayFast.packedGroup 6 0x33a465f818505162e12072c1c9012e0b3c0208d6d198634941458401267e2ba45e2885901ca00626b6c7350e621c8c39b8557019615fc48e885722e620b49d884012ed1345e6788d6d1a2e358466380cb090a4f0ac06c0ad00a6092ca9c8d4f049a35b41258d4f049a02b492b816d02ce602402d80691a2e331c24597e719e102b60568d92a8d30a2c5e34ae595ca06d45ac40ad87ce6034186830307e260241878069053e02b46718d7b049e0a2ca34981181522cc2056d80900d26004c06805b080e026439a87310e461cdc37f8269015a51a496e807f0152256c417860d30225fac6639769198633642008458b0231bfc42c924922fe35dabf5d5c5016a061468b5469861a0c0c1f8840701321cc439182d1059e495c5e7807f28d25faabfcd7f90959603ea42889ab01b35dc186830307e2364c1f39809080e0264187830d00d20a7cc06860d00fe256ac06c24f18260a2c66e4c1385a20b3c5e38c13181602a435397eeb01718d41054835906a4b92bfcd7f919b1600604c9800b0130264203805324e5601e27a9584a9ef23eca7b88f89ae706040af856f1ae5601616882d517a9600e0e492c980824b22c00c04726095ffe853848b012617ac2ab95e9118a19ec2c057fd83925fee0209318aff3110496e8cca908305c44205479809a107a417c30d06220b4416a815728f220baa3ed47d10955fc616982cf0c62082a6d0c2d105aa06040c281911a425fc46d048418fa62102bfbc5ef29b15fd623e9390a49b00ec926530585a60b542049304afcb05a4bf257f380d25ec2bf8c56f02bd5fbe5af837516915fb60b597e4afd75ec4ac28069018d01fe03f808724e559563a49654afd309e4b2f57e781964f0abf2c569105d51060b987d304f22102005c00b00225102bf1c84b0fbd5f8644281bcaddf035c1ae96eeafbf17acbeec5e51d29527ea4f859e8c0b181432857db91e62212becc37104895e062889780a67318c499c4f0381363c0abebc4670b415f56318847926713c0e25085630be64a3c2b1847d09e25caca0687cd1e05225644a81e6afa7132cac2578181be5e02be8c5d50a3a1762be7c1a1018552f623485f30a1e52f2bd0d7a1109d52362b781a129195f362f595c0af2b11f4bca4d318c1a34c2be5c7d328195e960c4942f0aba5e92be4d40d274a57caa04c43f28115f1e2f786f5095d5f162b781a102b15f0e2709682af830d2cbdfc1a124595ef606b96eeaf77155c4b257b98f664eeabdbc7bd0b0948d61a79234af6b4de4b4957afaf5e50babd9c45726195ec6203804d24e5555601e9554af5f562c43f8930af5b17bc25757ab9426077c511578d82ea5e32074c04105b603a2964c2db03cd45a616d9168a3634b248d852b1a52e409a686d2b10285342e6868d0b063d5ea62209104af4f103422e846d0d625adc35757a590ee24ac2de57a388ae16f2bd0c8e308315b46b688e8caf3f12242438ea2af3b04649bb46978f8e1f3434b93caaf37162c359579982e24ea2bcbc7d308fa5e5a9f6c47d27d95e5eb41852f2f2947c68f894fcaf2b1f4c47755f38f9657ca388c5eb0e215e4e2f6910eaf23077c535578f96b22ddc4028b78926b24d4bc6c63f17ad078e0f190a8926b2c6c0ae8b1f126a0dec595578baa06028a8d5d1ab17ed363667b84411b195e2627480d9020d5e1e0a181470026115c1235785a8f20572bc1c3a702155e0627084c8a5cf158c9734985830a26144bf577f871e057abbed44522055dee24294d8aef306e407442258f36089418f561dac3a1ab2bbbc18501715dd60378447011e1e0c2a65773929224f2bb8cf25288a3c220a4c1490026091a6ecc03f1bb24a8e3db92a2aed70a141205769999e334c39c576588de1682bacc4891e51494601f80a3109e238c20b884d11f6212c4758857246e4944b699556ae77215c47596d292ef199c4bb56ed8f6e1612b70d44522315b5609c85feada71af4b2e56a582720412697cd2f082d5a4e3e9847d0d6556a637a95a89b231f4c6c847af8f5e1a32b39c19128bd59c60379692acbb168caac945f22f2085449e91d32ca559661e886e683770b540dd563182d605741cc9682ac5b420ca229064ac23058c8c44977807e25daad0c2cf05a6080a9ccd023118e3d0a8f8d1f10fbd1af68bc86bd0b454ace2a7859e80e30154b7d802900e24aca9b3d2a526ce4e6446b559f859e5dc2ac7c34f25ca004c0a1551d8df65da2a79cddf0882371aa34c5970fb951862ba8474a5e31ed49784287850e25744809668a893186481e522ba51a48ac92d542d8c321a2a9ffc495112d4fee3d992f0a7eb176c97353d98ec24fea9e9c06f08754eee32d86ef0d114df63b886e2a6af15442be5347acba59a2993c25f1e990086018802102192526b758948a5ef3dfc4639116a5e31bbcb8a529f8c1a4df294bc441203949462458d70a413196c378868ca363196c378868a92ef125c14b89770145454617c815e9c0b028c429884b106e215c9ab94489c071e4497b4de7a9e612b268ec34f2c5a4d1a09dc13b09ee153268ac7ab0b3233be277920897ff0624b4849658f662592499d3d5031251a2362c7690ed61b12477c56902d6167a2ffc2e92a39073e0e785fe91af0594acf46df9b2a37022dbc5e12ce5156611a9162894b0324b12439187960e4449a41c19ef244648a88fd8831b))))) (q (q (q (ReplayFast.packedGroup 6 0x409a689c4890df257a2687d3cd124e215467ac0a504a23ffa678c6f9091212ba675c1672bc933a603496c68c0f088c303865299cf0614a2f4ce3822256d4ac048b7902e22da45dc2dd117608c25ebc76b0bf252e25a4cbd716922d0c1b78b4496930de41b98b4899bb33746718c5d101e325a671c80d104a31ba66ec821103e201c6304cd980aa0ba4105460b8cde182a23bc40708ee530a667c04b2782023a665c79306a516a62f685a89153131408f80e090ff0944052414990fe22a40a44cc980ea127421c414590ee0512663d5610df223ec6b888a3198b001c49d4cbf89e20422605c66d29850b4e16982cf00a209dc101497784a225da5e8c4d922ad2f26336847d29851cd62ee967e80ff01fc663872b814e369c043c09b2fe501fe03f8087018d045613a83b0810f026c65f884d11f604545e8872b1792371c2048075093a49cc04384388e6302c406341158e621cd408a8cc92fda02944258857198a360469b8c0b19ce122c1459776981733245e88731022a0c3418183f905a20b3c39a87d30766029442688fb258233147048563093e05c468797ed1a6e212c8b9866d0122302c04d8cc326da5fd40c08db31ba248e496b4cc5822a1cc405288511116302c03f85ef07de3312664cbd1197e213447d8cc9091621444458c0b1c2233742f783ef1c66330a664c4af2bd217bc6ff4cc780fe031a662c1bf0302031c661c06922c132fe39881150149328e94a96f498274ae40df4c0f8ca61baa606c44d2bd1302e14281150e623844b0396f49793109c5e494f097a31c047084bc9813653ccbf98da68e6f521415d415182a205ea39ac30d06060fc403f873504f6364c39b80c708124ccc13d473780fe031c03f83e7244a0b4c16882cf009601a499997b1148a295c1ba8a7b0d4e08240468da729e6299239acd9300fe045439a830d06060fc416982d1059e0b541f38bd7179e489450c80c700d200dc024978d02fe60142b4847d0b2a02f405f81a117ba2f1c23a85ef0bca0a3433691468e6b0c3418183f105a60b3c16a8d5907ce489450c8bd1018e01a499980371a72012416d8cf0822b0454398c07f19690c3e2f580430cf213542269506822b09446bb40ad80b209d4bf8407fb00202b403f8d5b1ac204540628cc6822b1214030811510ae23e41c187011b01045616882d502290b1622092d8822b4eb405a8d732fd501fe0568115018a600402382c5090201fc68b8279288202bc0b6830f1b32332c6908d9f19ea121425bc0612fcd0c3e187830d053e6004398848b051612dc6a08d4924f233aa398c7350e621c8c39b976919b232fc188c48524f101fe162830f061a02b408a80c5053e600439a87310e460c0c39b83f1062201fc1458cc52ed2332413b8441049e0f9c605407fb002026425b8d411a7611041f38a3300fe303a25bd801008e026416982cf04ee080c03e808d29e628d49394311861e0c3414f8d3d1b0e332c13b824f07ce51a2162c0ad022a0314c008047061a0c0c18882c507e22f2424284b71b5a361c66586ff04d20f9c1458da12c012f26187830d053e0b446e68ccf1b161bfc245828b28fe3034af48d252fca36fa25bc2d3059e121425b8ce319921bfc1c188fb12024924933917f2e4e1834b8c44b7890a4cfc42b88f907061bfc70543119a7a35046aa8cc50882018467442c5808e1cd439182d3059e09ccc054115818a0c3c186829f015a0454162824d3002026418184b707e2304c145831101522f1c50883e700fe362c2208bc886230c3418183f1062220bc0d48ca307ce2cc2651cd1f030a2be2609c30d0606093408a80ad058a12dc1f898010e6a1cc439187372ed2332422083e7181602a4168882f2e2e330a605c09917b6286403f44b7861e0c3414f84813002011c04c87350e621c8c39b83111a2e09e4a2081a9015e05b425b97691986336465f84410bd65d5a25bc28b14222e1403f81851792110469242c5849a6004187830d062236640628ccb053e0a2c6d0917910be499c1628d1704f206a45c242c5861a0c0c16783f11b0e0f9c15d8c0b03be304a08ad801015a04546d68d990cc2121416280c519950b1612681c9051636840309314822b09340e48097058a0ffc02280a71a26328c6e68ce300c2110499f828b10b2216c42b88a311c2006447688f9261a105420b84b72ab2598c33586690e9623c408a96ea9a271bfc96c959708820a2c6674d0b8516565a674c6ff05165322574c3e7143103961f39716815b0b4c167980900a602b4072827300fa080a072c0ad00a66024187830d06220394034829f1a2e06a46748ae91a723314689828b030a33e60548af899d30b3c16a816d00f60412574c0ad301201a468b980101ca09e4c06805b1a162ba4003804119e233e465f8ce90cc2121414581852629342e187830d06060c446bd8d0b1b9a338cbfe8d349a2f059c4174ae9b01201a4c00805b15d23584667848b05165714681d16f27c92ba6c0480693002016c5748d03105e4b7468b4d03b01201a4c0080ad00b6059c0b98d1695d31bfcc04806900b62ba43068cdd12b60a2c21f94c895d3121437f81e52b3a217c48085eb2b8a5fe2072d80d1a9e02b492b816d02ce014ca9c980900b6101c04c830f061a0c44c00806900fe01ec0d4829f2b0a132c68b81c901ca34b46818dbf2ff63362072c5eb01ca) (ReplayFast.packedGroup 6 0x58c8de86aa9a1f24cc35e8f9f01ae04e40249031003640cc68b8161020e03142658edb056706442ee85510afe2474493919710ae223447f80b9037e0accade4933803640cc81885dd0aa2345c4998e4b1a8215fc48e919711fe56f437c903b2cea10fc6879011252e126c06294511db5343e00d90330bba15442bf801b206624748cb885711fe56f4687901d1a2640e4b998ffe9a27354c6a786f920761af47cf809d27ce128c69c8eda9a1f006c819919711fe56f448e88f30bba01bc687843709361be481d4d0f803640cc68b85032a565a6a499cf47003640cc81885dd1a2e002439a924d099635d421f947920211af600d903300121af472589332062343c0268449264a107c7a384cb0e69343e00d9033126640c42ee86bd1c96343c3d5813f1a2e002480887df1a92212c4268659130e23ec76d95bd2cea026c0538d130dda10fc94b903b0d564e44ab596bf0a2215d2499c6bd1c964b74808803f003640cc2ae8d170bca06241f6896d0fbe03247a3884b10a221349d48049027213c48b988f3111623ec0b889332b16598cb0c8503087e152235ec6bd2072011c00d9033001235cc8038d9304f240c4057816d1e8e35046bbc0cb280d35ce00d90330bca16c444289871aed1af600d90330d7a23ec37f92c08d7b006c819855d1a2e002443b942f1e8e4c9435e90109a7b1834abc46bd87fe540200dc6bd1c96006c6bb4d358bb602a42cf401b9ffe006c81c8d1728fe409c37f8d349a5b127c38586e498170a5415f46bd803640e468b800904d6409c37f86bd20220134605884d11f612b4af4843f274640c2605c01b2a2e40e235ecd17007e54946b844e7abb602dc05c82bd0656017c0c796e4807309ac1458e04804b005c49d401b8072213447d9027003619b481d802520225494ad4903c883b18343564025803619b481d846f204e00e442688fb1a2e00246a98d4f004a1af481884e7083a40f434a86f5271a166235ec01b08de19646058f9f012a00e44289197109645cc42a8d170012155c47b8401002a40744bf818127ea15fc2659412804b10fc00d866d2076409c01c884d11f6558200dd0271a5a404435e901d08861af480e84990012354c6a78957080e006c012935a8d7b302c7cf803910a2465c00486bd087e013496e841f2062132c2ab857f0bd240f235ec039109a23ec4258d171a7a3b6c35e84ac9a7b00e442688fb1a2e026c250936d0ac652548184d2da04e00e442688fb1a5a511480e8d3d29fa40c235ec6ed11d6215c8bc85a30d7a0a14320903b093e1b9269ecd4f05323c0c0634d2d9e8e511402190270072213447d884f11c6345c0048d531a9e40749588d2d29b20e0c9a78415082e3b6c2ed86ed2062132c306809b0942158c2cc86970d5d34b6813901d109a23ec42788e3109623ac42b8d1700864ac4a6c950b095a5b4c20b4c0b9ffe34b469e90311b32409c6b98edb0ade027401c884d11f6345c605903b093e19b4bfa936d203a40f4bfb901098173ffc01c884b10ae214c41b8d170cce0a5c05b800f0486302c8f44d3da04e35cc76d8fff0072213447d884b10ae345ca4a8d9f1a7a40ea6cfc56f013a002424f866d27224db494b90109ae73ffc6968d73204e36648188039109a23ec68b92d52bd136662b78039109a23ec68b800902d60564813903d00664e74be3903a9b1737e4a6e4d73a00e3ffc1278d2d0072214c9338ce9204e0a14b7a903c9a5b15bc04e80391096215c0c081a11db6345c00480b928be0a5c80e9391207533d62b7809d081259da01cc03919ea392a01ccd731a5a40c400280011a2e00e47cf93c31aed00e66b98039001236640578d2d206205847a38d8b204d366669690311ae6001400080071a2e002412580a51c9602a47ff8d991db64f0c14595c51f3e21642b788a312760904121903b06961964ad6918a9b33092c05280c51c9534b66b98d2d007e010c72582991e8d35ce6b990310142302c7254d9384f254e2605cd81204e02648038d93015205a47cf8c0b207a345c00485ef07d6366444588ff095e5f1c37694c7207536660df81851aed302e2b18d170012354c6a787ab0b2a1f1c3e68999207a302c2f783eb20761bd4be38901120624144468827037e1f840c081850baa128476d4d93a00e40f41f58099204e00241fb89c30e02302c3848b5a9b0309e46bdc0472a7135cea7490271af609e47ff90070bd6345c0628edb1ae60a2c7cf856f1b023d1ca548181282e46726c0cd170bd6031476d8d731b163e7a6bdcd171b0235ec0b3816d1f3e3d1c06580c51db6547c9e14d7b9b02409c2bb90071af63d1c0bc8d8b818a3b6c68b80091aa6353ca22901d24f201848088407260e4cdc8c5903b231e361e37c885711f257a26c0c009008e02ba6bdc009009e02bc0b08f9f204e17ac68b8d731aef031476d4d73830a467444388851adb21dc42b89849ac302749f34d5b84a221fc1f78cac9ab3499c15f4d55899650326a4c03f07fe02442ab88972655335e32d86f319ad35062658d75260e404269ed4392a3134ee0d085d49a734cfc7ff4d37a58611da69ad0271a2e54bc2574d2da5ba4042692c5eb0dfe57a447d90a724924a124b2c26b014a214c4289259232e4c0c22b89649a43094c14593032b0e25ba68fd6872612504a68bcd1f1a2e407268fd4452066121c8134d17890a)) (q (ReplayFast.packedGroup 6 0x567c3ba9586acb70f3c1dc85cf03595956063807b0185593e1fb839f0736483c5ea8d072d82593c1e795e6ac9f0cec1fc563b915203842608542abcf490c2fa520f8676483a9c5c2631ce52f4e22e846d0d65109623c84248bab5b04ac78bd30ba93636930938b01dd2f0e0ad88a8966b569c1288bc295f33634b6845af95f22cbc1e185ae9667273c8da803693971194af349c596ce20545b549938e7e1d2c5b5498d938a272a2d7cb3315f22cbc5a08b3f16722cdc3a585af10061fa44c68993167a2454b29852d16692636404898cac432d0459e8809166d581e5958b23165a2c7458c8b29160e1d1c3ff879312e25932afbc7410e8e2dfaaf5d23f2c4147868f095bf866608441184bf3979a2eac5fb8bf304220cccb7e964e92f320544018b808ef31de459e82a916511de63bc833312f225cc44e89290462084459c8b2f167e591c58c5597ab2e41ea4c6c779131a5882adac6ff25f156b624086aaab53116cbeb559983a61ce2acbc5e529b9563e22d845f0ba9561e10e8e069a3b096c68e5581879e06b2abac8091705551603c849b2e5d54be7468e9f265e3a02a95c1d1040d54963a09574aa3f1184bb2551b80864c6231cd3d3086e126c31c4b05879e2c12a8cc4070d3218d25eac77107a2567a582cb0503512dc60bf8bd502e92dbe3ff8bbe960b5e140ab4b0187960fc257fc6b10c69087610e8aff16de16d45bc4aff8b5e16b45b8421d96022bfc2d58b0481ff2c94595857b164503ce07f80f28433087410c42a7843602f415347938f26233491f8571051a0f22a8ac43f2fa5543eb2d841eaa0f06144c397e0aa031b6415054f78cea11d2a7ac4cb260d53c636a909aa9d31eac9045343807e4d0c9d6410f80c2124408754dd891651fc2c954d9891606149e180b5002a216442b88f92ffd53064519455051a52e600b944ca96706446e647c383e61f0a10cc219006d180e3018036a9131e7c3fa547985d2572248dc3ff123551b626a84f8a8d31d8c105483985960b3441c51938136128c8c954618bd6523ca4a545188c252ca08ed1c307ba06ac0d88df5023a0572a27c595074a1f6aa19c8771146563a05dc0bb22de0902a15d057069e3f0261dcc3b06da317a399c7330e5a15d2304c03503aa1ccc396860928c1505e0c881891d894fd608c93e78b8e06b29f0c191030a3fa29e5c1df00112fc60b68bf0a793101ca3393c8a78315bca5493e3034633aca3653b1891635b4b3053a98bb64e8ea2f949b2ef51a4e3e386930f9a4f2a9c6c66d093e4db29c4c2270ca54dc623c9412a023140c24a9010a6b7015ca118420a3bf06248ef87dea67313c49cd532f80c24bfa996c2790152586408451b1a36256ba995c46f26e94c56245809100860284b45937b249a4b5cb9d884aa613178427c4c9f89de5032616c29d22c1309e26084bf02b92fc624082792c7522de3c687bf29ea0d523e2c1df116d1f0e19c96368e1b1f0c38687c497df0f3c0d84b93986a30b42da8b9286ef0dfc1bb8c2697132e245f78b8b0b6a2fea5c4cbf1171216ac5c74bf18b5a16bc5f84c2b86de0df41bc8c2a9937354464d8c9f18d54c0e8ac93d2a5ff598ca4d93aca5f34eb4a4d92c0a5b30134222806f011d4b5630c80089aa31f846a84d4d90163532961c3752ca94a5e20397a682771e0409d52958dfe5c1a942c0552eb5494637f96e2a47302749c4522588024dc24c0c497130147a612695f68c1718a430551dd868647fa665c0d7285515c61e28cca839f15c4bc041338cd2073a035c06b0265466e33b945aa2af1854a87503d813a4f8281dc09725f140e624995be85d75bec175503388de50ca818c25325fd409e3cf8474a03b47743ef5011a8a2574c42594c09b0f12146c3898ea00f215c475965ca003035c0b0856f03020562087c6e70dc20a14320810e9fff12540498857112e00449d64f9f8cb6124cb464f4786965dac661467fab12214c42684cb24b223ec33f4edb88824942725c03f088252226b6c8fb1ada23e2708c4812671182e0e9864b0c15382e39986369c1309dc3574e05a4060a7a6fcc6e1240637d2315c62b2669373624b944e9b8f1a64a014dbf888256626d9c26b200136b68cd928c9b43437437e90e09b3f09949884d99ae0a081a6bac6d907b61fda6b9d54521f5354e64f8c9b1943327c6504d519aa6326c64f8d509aa7201c407880118d90a9e1ec82a69943206c6504c9f9042202c64f4d51900e1ffc6344c9f902e327a6a7c80318b935363ff880918bd350619f97429a73201c4078be29a2f00fcbd080a29a2700fc99784189a1f57ac05b473785161cdcae2493380c2508235ec84b10ae4eb2004c009204d19ee36e82270c09139e9989421124e000499644ab8ae65bba00dc3e72c01002696a801b206612ac725867b0d7a3e7c0628edb0012011c0b480af0496345c6a68d512582240447c926710ae545427344ab8cf6006c81992dd2022345c2559039014e3b6c0c894f72a364b02255c67b25ba404401f94910cf64b74808801b2066179435e8f9f0ad2027468b800909564a5c9c8903b2f8e40f233dc00912664c948088d0f1c9600fc04883ff0d7a3e7c06b81390092006c81990310bba154404e8d17014247c44258851109a407444b919711f61024b38806f0cb215fc2c095bd006e132c3d5867b0dda55dc08390390672) (q (ReplayFast.packedGroup 6 0x207464b49bf8bc25a6a4dcd16d230126d639e95bf0ffe227c4be964c93271ffc4018c1c8d8b1a843ff8a7a8017122432d894b11ea1b144aa88ab10ae0a544c0918f01720afc19583bf001616cc42487912b45188e2fc8943120e188a4c6c94b114247a24bad17f249657124b7d179290a25ba45fc07f1bbd1e6e451930c8f27121c2f184af244e16ea2cec28b1a064cfa091c5cb07ba048c3fc872f0a3508061e38111118103be31693c880f725d43be401d86760fdc3c982e90b3a007410081f101de1d841ce839f00f61e6c2388889236a48a2444c40b080e11742cf85008f370e2c1748761073a0b3c26080e107f20c5c1e794ef02b614042b9925e8b3b0cec1fb879305d2007410080ef239e0e6c1ce838b0b3a0264057808b00f6117422f83f90a8648a41e78bc28b3b0cec1fb879301de473c00e839b073a0e2c1cf85d50116150c1fc83cf0b3a1e6a239c20103e21d8416784728b3b16744c689bf137226d445f8239210111ce914847308e21ca23cdc07b018e595484d8ce908ca146c26292288f27007419d813910e11ca63d4899881df02240774571880e1174358863c87774b6c5da421daa3e5832077c0ef06761752077c0ef07ee0e742b88b0907ee0e7c1ce8b3f07162cbc3c691cf167a1cf41b5833b043a25c44b988cd12520fe41dd83d106a62d0412987ff0f7d15c60778533239e0fdc1ce838b073e0cec1b583f907a20aa45898b1516162c5c2b8873d0f264a6a2b8c571162a1ffc58b45718e522d4c5b68b83047257dc2b8821c8e531cf43ff8b55043a25d48dc40efa39e0fdc1cd839d07160e7c1b5833b0baa2c645838b1d16562ca41fc83d1165a1ffc3c980ee8bab0f341fc421d86661df2080c5c70be903be4b896448107543c31d401d81de14e400e40818096364200ec0ef020254cc26580810baa0fdc1cd81290112148c29980832a562f5400e821d0f361ca47c28d0504d6567c1e785d317123e023cdcbd51cb23a6465882532b3e0f3c2e98b891d291ca616b8b4a843b00741fb839b01de040404495330676020ca9585330a46132c2ea8129241e2f541ce82d70ba61ca45a5821d1f1625947c6472997aa174c1cd839d073e087472d8ea104a6264c752401d87ee0e6c0778101011254cc19d8083040e00d40e2952b17aa21d400e9199011614cc29181d70ec602042ea839d07160e7c1f09257015e0314280845b08be2c143948c27086e17643cd8889138a2bdc7c28fe521ea546c7904af795ee2e247c090f11e3a546c7f049c5938a2ce457bcb1115ee1a1c59f4b3995ee0874b109144938b2e244e28f271fd642148a2957d161b0a2c05949c593262fcc2f5911e93271ecc2f68bf8911322245c490d720aa433486d8efb0cc23482444caf7043a588486d47799dfa1ad6a6e905681df04e407745af84ca381a07fd737205103be1fb839d0736175456c80ff01de022c6c640ef8676020c04485d507ee0e6c1ce838b073e03bc29f852d161a0f3c1e883cd0ba62bdc2d740ef81fe020c56c89c5011602042ea83f707360e741c5839f07c204a416b80ef015e116c35a839d226a448466a85eb16cd1ad603d80810baa14a421b8f8f2206448486e8441061e44d2077ce991cea38b426a804316d203bc35a88670bb622240e140ff810602244e2808107ee0e6c1ce838b073e03fc4c983cf07a20f348e7877929962ce42fa499381fe020c044899307ed35e613282531ff5264e1cd8265001254acacf82531af103fe19d808315b2271404083f707360e7407f83f9079e0f444c98b39815e116c22f95e72b1d03fe04480810baa0fdc1cd839d07160e7c1b580fe961b1dbc3ab93812b3d264e74b8e2b1ce6135459140ff81060cec09491cf07f20f3c1e883cd01fe055c0ad919908be02bc58640ff932617d407f499387c244b47f192bf1f0515c64b888cd0ae11de658889930d0e2ddc5bf8b83162a20240ee877896232c441548b38938b022c04083f707360e741cf83e10252271456c8b21164e2cac59180a508222144867888b0af6070a6c6cb21164e559c5914b6b814e031a4e2c5d507ee27141748db2938b27142ea812905ae2b641358f8f007633546c64b4b807636324e2c0810baa44d412f907a8d6b2db45a58b6b138a591cb1586b4a70354ac17a4af785522bda721c1dd0011381e1298e42961b0024b038db31c0d11ce239949888e311c423580368f370f343cd4af7962e2c2c58a8b1116122bdc58682390d0e16d4842520f879e0fe28efc5690aca0382703c2651d4d02061fb839b010214cc1cf839d2b520cec1fc83cf079a020ca9c96549bc75b44739408187ee0e741cf859d2a660e6c02580811b2308cca95408187ee0e741cf859d2a66012cafe8101073613846c8847108d6153c2b485670ac6038404082eb1972342470394051a6536461fb839d073e167408084e109da148c5ea95332bfa0e6c1c5859f08b611842e787a91b22561c0ae4d9180960fdc1cd812901c236441758dab1972378c7038d330bca477a6c8c45d08c602060258081270117561fb839b073a0e7c68385d51b2211f4299859e8bab0fdc1ce839b2c9e483c2ea564f808e597a907c33b07ee0e7c1c5839d0736483c68397bd02ba056c1e7959f0e360bd4ac3c089233117561fb839f0736483c5ea964f059e0cecb608d07073a596c2ea9655079a) (ReplayFast.packedGroup 6 0x1d1c2658a8d151e31d42a2876d0966044c49b850b2ae2176c2fd848d0aa227469b785bc840346bc3ab8c37064e0b1c38f8b0b036a320463e852718ea1db44b38201084e083c32949298222045c579852d18e91f161e6834307f10e561a4853f238231f440e8c8686cb16548f542ef8936549a07dcc4f06ca30dc4e8839517d61f141b58ae3190e0dc45b28c4501f62ad4177871d176e0abc9fc8c188f8b0e545f58c8506ca30dc6278c7d104642cc1d38b64872b27446428365186e1f144b9892912e223346278c7d10462c245718c870e7a42cc5b28395188a0ef43c691b704a61efa584c37d190e2b8ea668b6493a331f462781b915e51f166278c7d1046590a1b2cc8518fa313c411943b189e31f45b28c85065e1d0c1b28973238e0b740eb81b915e60b5c0448bb705721f140ed8c8318fe2fac34e80a904fd0d961b5837b06da2d946438c4506ca06dc5d047c387521f0a4e4d1b91889265e0f995ce8f8b30dc64287c5190a5e4461b47c58f8a321c1b68379188a2fac4cb82af183126ee3a991dc9367158c2cf497d88924a0a444d53d01491fde03b843c8f3f1d548ee46cfa79e030a2e6c3272c7902fe1fb80bf04f21c2a2e4c9b3137a077c4e740bf87a20fe418380bf018e1724b9a82a119d1172636c8cc2817f173436983d107f247141a1833f06420c2405f918707ee0e84a8786cf0ff217242e58c8d0f3e2cbc36c86d30592494c4e889c9133a26ec58489bd02260f044be479f87a20fdc1d083f90612173436787f90b9247141a18b2f13ae494a3a6c74d03be22ea367c6d70d9e1fb4a9581ac8b9b0f441fc8343230e0fdc1d183a12a1e5cd43fb954d0b9a17242e5871d0066008c44440bf95c60f441fc91c506120fdc1d0838d169a1e7c5a881b1035a02fca95cb2f25552d4657183f707420e343f689c10b992d363fc87f70b922d325a7c97329ad2d364e09253165f1a8c38545cd8f3e1e841e883f9238a5cd42e6952a95c70fdc1d0838d15c62bb45a84b0b8ed62c2a576c34323992b8e1e8918715da1fdc36983f707420e341b5950f07f20c8419f8ae2961708541004afbae1a191a576c3f7071a0f44a878afb06520cd45764afb8f3e1e8439683f707420e341b583d12a1e0fe48da8307067e54bc571cb4315c62d3c57d8b0b04261d0c16387670efa29ac4b881df04022d34597869d0db21c1a584c213042a2c22444c1051112151aa97c6d3299e195c20484992a5711d43518706aa3701146f3550f866e0e6c1f954d39bc654ba1fad24107e945be37082270dcd101674f85e103021014733919d111645ba202ce9f090e15442f08181080a16f4496916f91fe45ba202c40511f645ba202ce9f0bc2429c2a885810f0e4cc43a3848706d632cc65b86b7030245bc47c890311e622342dd81bf2d2212cc1df94d3132224a422887bf080a5692a81c479083d532e3038653081a00da8b7ce8d1d3e4b043808eaa928b38ec73385ff1c551c3e2458d6d095d13f62f696ec89d313a427e89448c4b0f9cb04403984d60a2c01c8661000e0004121916f2b891886310870f0c49526614590569b670a2c14a905a8b5f36cc2d74c079b6616bc7534c05980a301a923c545248e152aa42c66d08fa128ca458999259e464a4afc21b12bd51fe13a86aca83700fcaca421d8fa60872a02c1c52e314ffe13a97b4843b5834315821ca7e3094441953c98f921f3c9a2863109d656647f0539f89165e2a9cacc8f1922205c62d5381888e192caea5369aa0657d24b4c9692b292c5e2658b169933215c32d88970022463a3e8d3730fa21384af944358eea1dcc21a4c97992e326440b8c6098130c2418281b086c30dac1b08b48980b30145f287ff17c5301640588051809301e6048be7102e301a0ddc1bb259e11f4bc493690b414cae3e9821ca53f5e0c083529ba8ce4e3292ec16d2bc9491619b833f04114836236845d04f23c8435851e38cc2096434551cb9e4209e45e950f5880e103438e86349fcb3c8413a8bd29fc309d466c4f8d8a7e023a7c2c53b14c93c863e487cf13311a2622b86889e3b15443d993949d331bfc245947f095938b63ae82f29c0f11fc0574d91807e1f4cb0686ab04964a7a4bec8cb12fa535a6c6c3e904c20afa2fdc7450f1217ec38c4d53891602d4a4d96609a7b2394471919711fa59ac2be4d218aa21642682c56f02b1340e2ee85512ad9331614b825928352f5624f88df26562f52658c84d24b9309e2de8285183b1f843734bf3817a478a0a2c14510b12f5622088df11c650a447e85db2ef52f0e906924524b52e065e18b8110222dd25e1c80b10462de2315c46f273e4fc221cc95b0c56561203cc0790c9a10e25dac6ff1c95002e14a86ff1296255492c800b11ea22ac4808981057e2044ad74bb384a23314ad34b898f921ce22c8c09327fd161e2c8858697070f446fa4b6d8e8212cc228495f87b2257a5b4c74906f60b725b3c3ab23ad2d562c785f496970e74b5d4b418216015c02a863a867b1d5c19e4125824a54ea3e0c113025d1c4e08984b301ce142c8e5812e89bb1d1c16f88bd107e24344c584dd0e261f0259cd48923f21ac2595c4cb1a792c76083810b05d205ea58bc60d1a2d2c5604b8667091e23da589ccab300236e2588c4cb15b12c1e2a885dd2b252c163f197a495ef35446a98c70938b2ecc5e08805102e)))) (q (q (ReplayFast.packedGroup 6 0x50c74f8cb9196a1834318862f0c52000c0dd811d2b8609d47398e2b008611f4aa8835d1d52531c75586ed1d1a178c697843f1bc61444177435d8c6206ec3149551197218bc65a92cf08fa050c74f860d00060474715849306ba38ec67785990bb62c14755435d8c6206ec314955108fa32e465a860d0c5e000c08e97c32b85050e65c8cb50c1a18c43178629000606ec08e95c3028638ec597835d151a3a5a1aec60d0c62000c7158e7309aa496c472919706be11341ae435f86be38aa1aec57f0bd63a320a1ccb9196a1834318862f0c52000c0dd811d2b8615ac7158e73028606040c28e1b0942143c2e885db0be63a5cbaa925a828732e465a860d0c6218bc314800303760474ae18e2b1ce64c3c74b847d2aa21384a06411d84ea39cc7158043197232d433887c91cba050c08e8e9709aa496c46f88e510ae21a48cb95051d3e15b43d487ed0fe23aac1ae8e3b0bda15fc226840522a2585400f8031019203b416b96f104051016754818103424e8470d435d8bda5d4208ec1430f9219c413a8e2b197232d423e92cf2c1a1ea41ae8e9f080a38ec0b594ef2556595c251811c86bb19c413a960d0dda11f43e48e731c56010c6aa87ed1d563aa474684190bde1224b1441438f9219c413a8e2b1ce60d2c1ae8e3b17863a5c23e960d0dda101474f8d55019639cc0218e8d0832237c47288e322e621a447e91a7028603ac226917a880b1bb4a17887b11fe4b0474643bb8bd25bb20ddce67000638ac65c8631196a18a430681bb0f56101470d8e8d07763a5c3e38eab0bde0fac2468e3b02ea06140df8cef110a4fb44c38e9e891b32e465a95c30c6218a45978a8d039e534a202c1bb0d2a1a9434c80031c5618c4314862f0c1a026c3d58e73008632e465a8e8d07763a5c3e3909f1d56521424e85ef1d52378c37a8d2e877739cc26a835f089a160a0ddc0031c5618c473986290c5e183474680c703763a5c26a925b0bd60d7c472844d27f906ee04d8e8d197239cc65a81bb087e378c204849d2ad614446a141bb9c56010c65c8cb51a463a7c2f984a1259e11f42cc81bb0b3d0d7e7468e7324b619e44728de3232e51145a641bb82ea0274a4684db034212f48df8d4300662dc20c6c48d00c2064405a806ba76e4672001ccb51972000c5a88e97080a5cacae186311ce63a34a228e810c1a06ec70d84910272015465c8cb52cc217ac47d88f91ada4e8c470885711d638ec0c0841322f255642d180d7245a132c14285030c82042c0c6835f00d607e41dd831e837715b43c294451d02169409c80e3196e32cc2508e8d0bd61214a7e88fb11f2240c43b88e111d6223420b84130002001421784310a0606ec0c081170bb246143f686431d5106ee4bf919d1289000e3188e730c1a3a7c0dd8e97080a000c265841311c623f4b3a8e8c8007031c74f81bb1d2e10143188e730c5218bc034809b027218347468d23000a000c24394951d0223ecb38887703f22d02001c60d1a46001400180010bc2154402a80e307fe32e465b8cb3196a1234a7e88fb11f2240c853887711c2548c475888d082610bc21884d3099a140c28385fd16820ba40fc81f11cce0f9c8ce85b10b02070c0c085b51c761ec406b915111e211c401b883d099204bc8df8331141d2d065a080d727aa38ea0ddc6290c5e13c40dd8e9f027232e465a96d9275611f496785991cce38ec2ed8eab1d1a16c4380888b11fe4b020ddccb519722d4409c862f00aa18a427881bb0c6246d43e385951332570cbba80d9168248a403494d31c352d46278847d2e56589ca0644058c621014a228de2880b18c402a8b5103da08d411980c7087e32d404d80691d1a378c204956b199204948b19341080a30b25a8d6711bc52d36a828e9e965f0b5406f95c2961309447a64b01860e0bccae44af3a2de472437045838b06496a571c56b2b852a3e2b695c2951b33bc9d249c980c21af24c5cdb31dfd257e13390b292530c4c329920292174a6c23c84208c07103430148b3892a154481846bd8d7a498217ec5f91166236c17e893c8fbb039c2e647c5879a4a9a3c0c79d0fb91c369938f7a8b5b28fc40b8a3c89bf566c018813689bb0cd48f2839489b715bc2508d3a872b1d043be432386625ab216cc4b30f82242c26f4201a3ba1d5c61b875518e61d44643878105b20c8c627820106d60dd45808c4486471d5c61b82d915e60c9c3aa8c7301ce0b1c3a98c7f0ea2321c0d9837b29a222d445e883f235e2434546852718fa15ec40e84dc85b314fc63e832317420b640db8c4e85b31d546398757186e0c8c5d08751190e14fc63e857b0a5a31d439d892923ee2d94b298913119e471c2d685d30ea631fc3e28c1905b2592cb018bea85b30b64856960313910c8e3c08323241e313a191c75518e60e543a88c870eae30dc3a98c7f06462da40ef8089176d0e562968c7509661d44643853f18fa15ec3c0875318fe1d5c61b873b0e461dbc45a88bd107e2334486898b09b62d941ca940b041e1c3460c87c512be313c5db832306f61d32386c70d072b1d5c61b8751190e0f3c1ea8c4f188a0e54961470d82321e043a98c7f0eae30dc3a88c870e461dbc5478c4f06f60e543869449055e5bc45db4a8faade5bfc1b589c9871e27245f542018f8a30643ab8c37190e1d1c1a18af301ce0c9c16f88b50402483c5d04a8d95e6) (q (ReplayFast.packedGroup 6 0x238420a84cb2f9223f4752942f1c8121a601988692f32449424691f1088200fc4348091090a01fc0a1846d08ba38042538fe722ea4b5c9bd8f230dda183435780a690d3101c8709125028611b422e844123e25d843768869262a4dec30686af014e1bfc79948698dda11b422e8f871b221bfc7cb439982860e6485944a7804600cc09c816309564dfc4cc439987ee2ba21cbc33f0ba90bfe1888e928287043c75584a708d6117401982ff072e132cb1884a707320eb40a14399894e0bfc235803302ba0e640a1c4a705fe0e5c2658945028612344348441222e13547bf4869891a21a405384a705fe0e5c26589450286092caa1884f11c600fc236845d082e183435586ed1c964bda4a2c46b004600ccbde81630726043247ec45d081a102caf9968285ff0bfc7f94397891a092c1cb42ff85fe123412584cb072f050caa1884f11c636fc89242ff891a0e5c47e82ff028621a4125848d2a86213447d84a708d611744a283ad0b32176cbbd839704961234aa1884b22e6129c22e840d006637dc6f98f7f285e5f2488f494588d611742d087d3014d0bfe0a1886904961234aa1884d11f6213c471803f094e11b422e8dff1c02029c7909117090a0e0c22086ed05fe105a47ec10f0aee05dc4e384d51f250e5e011803311fa129a0a1c48d094e008c0198409072e43e40a184cb09aa3dcc47ec139253d050e204839721f21234434824b2a8621448cb84a7266244040a18fd30aae56242f590ee91e35d4443dd3af036a54320a1c1a102850e5e204887b072e13c47b9439790f6129c206840b081237446e995f304961234aa1884b22e611b4235845d08ca0e5c2cf85f3220250bc7e992ab19dd0e5e43d84a7081a102c2048dd11ba657cc434824b091a550c425917310a620dc236846b072e05ac7e9942f220233bc3d480a70fda09d4886902123d241aa43dc4a7081a102c2048dd11ba657cc125848d2a86212c8b9846b08ba00ccb4185a11fa605c47b9942f2f924402434c5831e5e092c24695431096215c01f84a722ea517c0c08ff3028711ac0a148458df235c23f8c06126851ec690e89fc894f129c33c450f8eba0822253d1250f6202c4859824b08120294428884d111623ec1fb83e71386123428788450fe202f44f284a72ef6441a253c4a7036a299404589a28fe30f9c01584650fe1211685983e7014a213447d885324ce01fc087802b08ca102472592c1057e440414280c3034205d4781817a8fe3030c5198181056246744fe84a7011a29923d8c10f1d5519e6063810f821e4492321c76305ed17469fb8a6686df0dbc50c837314890dbe1b7836d14250d7e1af8a1506fe29821afc37306ea28b2087c10f0dda101c1af85d10c8642cc1fb83e70d2e2864127905c8c87101c0118d932fd2059c86980c51f8e17ac3878f008ba31c2c087435f821e0d7c38544c98ee60c5c18d877124fd0d7e08786ed099242cc1fb83e71386190c2e88485021e1bb41c188f911d623ec47090a709920fdc85983e7088211b422e80a91432093c3d88a7b0d6619e41bf860d01c62914b538413239e1d8455a80010e8e29dc4d1835f085d1ec63d587b102c2420442293cd1f691ec6242908124f23d5a321c5d1021e1bb422084c907ee42cc1f3807f08d6117401784650c8602a40b78a19049e19e46c186928cf31214376844108da1174359860d2d4e010c7c9464387ce2994235845d004602bc35095dc8ba3043c37684c908120fdc85983e7138602a450c824f20d5132603f80230812364c5f897e902ce13248e5860d0c8617440628f0e8c87121422083832d4e010c7c38f3f018a35b476144c98cf2374a087c07f080e008c204810f0c8613246c9920d17e2374c6da86799c020c446884643821e190c5438679014e023450489d3015228a415a82a914e647bc51d4679821e132420390e30f6219e40628f008f63101c0548a2904a64172321c10f080e132432190e3018a3c0433c817302ce434c7e3877b8bd61c3a33cc409080e42fc22e95e5202e167482e464388ba102422080a722163c3c2e895e52042342c83545d1891605cc0b390f91fa635b4af444c9a1660fdc1f38a72821f101c20486ff021e132487184412215132603f86f9099248341fb90b307ce270c0548a19049e423a087c40721c21be426486ff00fe1024087910b0c861dec2e8410f8dfe043c8a586438df2132403f920d21660fdc1f38a650012023413b89fd056e2862087c10f0cf2190c3bdc07f0df2132490683f721660f9c34bc0a91385190e24286ff0df211b423286428cf3043c24286f909921bfc03f846d08ca1744321c0a7229e44ec799949526ea23e22e8d20d21660fdc1308ae8821f1be48a6804503ae043c2e89296821f1be426486ff00fe11b422e8465014e3ccc9ba8061021e237c97f8415228a132c3f6940d2aa626622e8c0450df2132403f846d081a00bc23293650c1a105c47188fd08ba1194017846b0d2e34d4bbd44c988da119426445cd8df20e0a2c1c409220d143e0538f0f176a3cca264d48b1c25123620390e08833128404d856d29ed03be23c80ee83fb07bc0fe8036880b46dcb2085cc86bf044c19a91e50ef50d76184923a85df5fbc1b6837b16a506ee04e85692fe9050e0198159072e057a08ec1431d3e18c4739860d000638ac08e8e9724b623948cb9504823b) (ReplayFast.packedGroup 6 0x188433c8abd0ffe2aea33cc809102a2b7a310cadb15ba200c55b43a794561ffc51743998732188413a8a11068a043c2038dab1b4e002479083a7148a077c537869d169e0bfa1d3ca11073218841d389c28c430e645088345045a043c2038a1905520adc5198a73117e36ac7908bd314f62a3453b87ff160a29f21ccca110732286420389ca87331a5c13d8a110cf20d1433b81d703fe29bc310893f113e0e6451989392b7e29da49cd1cf0cf10e660eb8677142219e40ff8a6f0c4224e44a0846d073211743558345131629c44b086b70e11262e20684090daa456a1ccc67914220d1433b810f081a102435386a114de29cc15886f7073228cc0eb8621127225044b0938914e119e65088345045a043c2038035004619e4104869d131519e634b827a8733043c236840d005e1194167961905fe0e6435386790ee24d9234bca110d2d0776bd581db03ba29325b4ca7b021e102417f8a7323a220645388a6d0852149c5344b6596ca2b7c4088aba96cb20744028abc96a72d9456d882315752d3e236845d081a101c35886ab04ea2982582c6d90e1129765168a530d3a09d49e58ac68f630f841cc87b114561a8456947b190161ec45174a07866a5ab2362ca77073229f43628a728f63205c4058adf0d422b5a391c10f14f629dc3ff881514fa55345364345821e1c8c3d88345140e0f841a1833f1413241c5e18a0c940f043c17f8b53141227f440d8a0c868b1ec43918b69080e369c6d5810f08da11742068023005e119401993631e42425c1f489070dee437c370879723ae4c8452e89fd148a299c1a28a0713452976203802300660cfc1a089f91402267c503c10b2435241e504833f14e51ec62038da71b56043c3d889071e421a8484b8a5d07d22862483c7b1120e2f4c5038a25ad562a32503c10f080e1c8c5038bd306421034205894506720d145a783ef14ee291450c873d0ffe20541bf8a7d14da425c1d891c3237e170c3af8a69160a299a503c3ef14f5241e3d8872316d219dc087869d140e0d1c19c88fd144a2b6c5638a530e8617e44834b65902e207455b4b4f935a205c4d14a25821e1ec45b487230d3a281c1a388fd067219dc5088a6f0bf2291453b8749120f18744838b4e94230fbc0874a078e460c845b48677021e281c4a289fd141a28148e7834907d220742fc874513f2267c501861d0a6224fc500883f24411ec6391810f06860cfc50587b1141a1ffc50780bf0e460cfc19b8407006a008c4fa82030012093482b47b18d4229744fa472396d2101c6d38dab021e1c8c790909707d21ec43508a5d13ea28645128b4d1a8247f486f8a110d8628ba52ec4071b4e36ac79089cba12e093c82b47b1821e101c6d38dab1e42425c1f487b1131729cc38090c48f63101c84b810f08da11ac23280332e860fcc37283cf0796437c0af86f728562972391cb69021e11b422e87b10e461ac435582ff07f20c4c5b2898a8f632da45da870916822ed438489cb0db2101c8628da9081242ec08783ef0bde29ec3d88a3314da08540468a650852022453489a30a3a149c2e1812314ce29dc8e189e50e8e0cd46718a569397101c5da8709218a1bb45b48da71b56043c01580331396537c10d8c3727e60fbc2f78a7d14f629b43ff8089017a29dc2938126986f0a142038409217612146d38dab08da11ac2058efd00c25504687885f0496499c5e982c12b860fa43d4909706b60a7a60cc7a92b863f925f5c9d920ad262e5038407005611941e683d1079e27dc50789cb01861b0c4c54bb596d2101c087802b08ca0fbc4fe83f9239a17541e789cb13ee030c51f4b69821e103420486410c9e4874329830706262ed45068beb0da62da41fc87b097d7043c50487231787204c5054bb58c82101c6d38dab021e3c845da909707d21ec25dbc6d30c9d2ed620684090ee6194c7908ba1860e468a3d8c40d08121ec45384b71881a102455f921d14092da65068805141d2d960fb823696a70d1c3914b518ee21e5c4cc4b4d9a8247f44e54b4188da1194597d207067e17543754b0581ce0b62574d04f04a239aa55aca8915161ffc54845ad8b5a28ca4a2c94514192a362068407006a008ca728a618ea618ea51fd0df20ae0a5c77e4a13947628f44098a3e8e4711b422e91c123fe1d4c355430386061c8c8ff48fd91fa2b3a4bfc1db001125164fe8817141523f6566881714e123be5328a89102e2a2a434c39915ae2b4c4058a728cf3043c8eb96190f2e0e6217fc2ff15aa2b4c40b8a72894f129c55b8abb10262aca2c1c9db13a6204c4eb44a7894e2b5440f8ada894f206440a8ad287330e64407882115b90e6653e880714ed0bfe17f8a7b102629da17fc82110362b6a087c10f0b05050e128803f05164e12087c10f05fe42cc0a18399091b093c7314383869e5e1a0a1c48d01224494242814308da117422092d726f61bb430686af014e19e217fd125090a043c03f814308da11742038023006621a473c8cbb08820e0c74e82ff0bd653f471888fb11f204e425390a710ee238442b8e41130a155c70f857f0b02029c26587ab0d662c743068e4f008a105a1c1d125080e043c4348e79088232ec242807f028611b422e840d081600ccbcc95f31c6223f442c88fb2ef60e0c2ed86ed11de583472080a719ce387a47ec407021e39e40218cbb00fe1174206803310ee))) (q (ReplayFast.packedGroup 6 0x1fd23eec8ef081610348df8a5705921dc416789990f0a149453482ff14ee1d9c38188fd0a7a268c19a87dd14de17e41ca8b6d12e51f7619a84072d7e075c0fc89451a1e5494118408394221e1c533810f05fe0b7453e8345081a008c21f841114de1d8404181ff03f228644a282a9160a28ca3c3c4070816040c2c78c368d2f289453783450a72299c208854114c916ae56b881915790ff61e891ec85bb284408787e107fa16ac5a786970ffe29dc3ee810f0ffe0b741fb838f13ad0b7608787ff07ee0b741d089d685bb043c3ff8a5f06ba29441ba83c50e920b1c3c387690816102451588b9147a0f344c585d5159a0c1c190833f06820b741508a0b135a22d435b8213247e1fac46085a50226146c55348b9821e1ffc5158a5f14a20dd41e287490f0e11ac2068033081246e411c88d1119e22e44c882dd07f20f3c4f7815f134e48745a08acd0d861fac0c48fb2934f28ac1548a0a85bb0c8419f82dd03b6282a3eec3fd1422043c34b87ff14ee47d408787ff13ad1a5e5088a7b0d2e47d408783fd0fc2284453d8697066e18844d387dd08d6117423285a10bea149490785d8934f1f7454e8a1114f61a5c08783fd0fc222fc1a28ab508222b1c3b08729121f4d7c4ed47dd8fc222fc5088a7b0d2e1d8cb4f872988da11ac18b83cb0e511a5e5088a7b0fba1a5c48747dd94a60ff408787e10b562d3c2038a0d19761f740eb81db07f61a7451647dd80121f74b64490f942229ec08783fd0fc216ac5a788bf08da11ac205833f046e1c2c1fc83f7062e0f2c60c469786261a5a3eeca1114f61d5eb0189da8b57201c4008ada87fb1f840878b6507fa16ac298875707161f74529883f868a1024293853b0a7e2aa454589af08220c9c56391d10f3e2b3a1c5c531059e0e2a3eec10f10020ff42d585310eae0d142048a4f0a4e14ec29f8aa5150e26ac627832723a22b2c3cfc4290e251d5e54e8801153116ae2d5880110062aca2d5cad5101a2aea1fec7e1021e11ac22e802308ca00cc3ab83fd0a8214ec29a89af0a562aec8e78a9d0b322aa42e78a53021616ac07385ed1f010ff6512875707fa2a2a3abca25117e2d943f0810f10061d5c5568531071614fc5128a4d0a7614c40118033021614c454b89a901ce2a0c204852715461e7c5b884291ed91e7e011802b045a023a3abc10f100628945b283430fc211b4235845d080e008c23280330eae150429d8535134e14ac8e78a950b322a842e78a4b0216039c7c48f830b6a1ecc66a89eb139a5c043594757821e200c5b287570fba1e7c54a47dd917e2d943f08531071614c452483430fba075c0ef921114011f762988023144a00d4004820b2c06271a3abc787021e200c5b28769068a10443ee8a8087171dbc236846b004600cc29f875713321ea41e5838b26be041c19e47dd868a10442658745144a22fc3b7810f080e008c019853f239e149c4d28a47021629fc16380e709661f7448787192ae2184c30787b719aa00247f28f5c8fbb20fc3ee8d3586d60fda5b2c7e114220d140878a7b16ca20042988a7314ce34be512853b14de10445324657953a1044563420f821e1034204820f0cae23f410a84290b5a14342d296329a230bfc35b86d90da616b447e82151279343e17f8213042223f44c585ac9977294c56380350046283465ac20927950ff68e78ac7068a00d40118411153a1d543c1820907f9321e109836d0e9932165488ac908222a7a512ca250d3a2ed2641c02300563e324f4c9ed082227a2640c40d08122a1490e89fe98ff0f749fa4c7587ba4592639c4111559313e561841115313116203840b186f1d8c2804b6596ca29f453d880314d92f4e33c8a7d101a29ca181c75106062d425dbcbb71d7524fe235803302ba24fc0ac4bc3917e33ba1a2ca1106892ed62068407176919e633c8825101e2af25dbcbb7157a202c55b4bb79046204456e467995ae20445594399955a208c5624345976e0e640878a73068a101c33c4bb7868a1c2a5dac7530c692d3e5698ad70ffe2b52546c80915a5143e01a80230eb2143a52ec1e114d528ee1cf919e946f0f34b2c4a218d02288a501ca2d1456204c51449cb9442280c1548a3692c30f3414f493f8b8e470a49cc02300660414299810c8e0710342048bb68d0f1034204921d169a1c0a33cd0dd0df643121ccc39907ed0ff65068ac72796294a1d3cac30d0e2b521ccc407068a0e646d083450e16274a1ccc407068a43741f0810f08d6117401183a1074a0e3c82b83990bb617b486795390b3239cc277825f23ba28b440a8a2a8733101c1a290dd021e431420390570cc2025c20490bb08d60ff40118033090a1bec25788fb1206231444681bf0302057c7e094a10aae39cca9c90ce868b043c236845d080e0d1411683991b56369c49c8679079a461c8628701127e3c841fc85ef06860cdc4b083a10d625b2436c800920ae09341d38a5c92c3101c8628023005600ccbf481051ce63d9ca04808e927f0fdc1cc467987320fdc2038da71b563c8449c8a11068a08b4087846d081a00d4011802b08ca102486285ef127e030c1e783f9060e0cdc32986e50dd602fc101867917a65afc2e391a8927f101c0118efd018e5264bf4816701663f0249cc939021e101c86f86f720ae0a343848a3a92730e6444fc3cd05421a5e18383f88cf328dc1548a208c43) (q (ReplayFast.packedGroup 6 0x2ccc34089d28d0b0a541468ee28d070cd41968a768c731b0c1e445cf942201ec53d42dd80f60b7456f45ad88da117420684070b5a1d4c0fb8afe874f0e9c5168a2114510e9e1d386850d062b1a2d6c40d080e2982136c56504d901ce02080728b570f44394458f8bb62f4a2c1c24f2eb90c9e19392208af7100458a4541890259b2295c06f0c710dde1be837685ff203c17f450d807e105a214c49b27010d961d68364872b0cd41ca44058be64b9a1fec04f2a610f5e3a891dc80f3126c03c407b8f5601ea1e3c36b12690f0e378968487171594b5e43418cb6455a136c72f297901ce136916880e301cc038432588923582180c46120650bfe3768ca084031224be341dbaf52448a080c4012e71020e2378dfc80f7076c03d810f010604042538621240e473418383d12a020c9440a89ca83b701ec08780830202188405f84a68203080429e807b05ba076c1fb8101071e2772080c2dd00f604040ed820105fe0fdc1b58a63078627741ce8a5506020f341a04301945e26c45208239080a14bc0738a9e85ff580c4ee41db83b601ec05f807b03b6020c180920705fe0c964d38a3c85ff01ec10081db07ee11b401a83010716473419b8023240e080c1b583210a4a040422e84070a5e1c2c35996bf2352169417f8325055229e451843259342287c50e811123f50bfe4cf89fb13ea27dc4fc8a01078208e407384048203076c03d82ff078e24fc90383f70602580c0b5810106490f1e17f820103b601ec16e834513e60f3c1fb83c70e1601ec1fb802306825fa406343c7814e0684bcb85f485ff01ec16e82ff13e60f3c4ee834185ba01ec1fc833f141e00d4011935f14aa580c517820312fd0bfe0ed807b05fe0f44903835d0602580c9f3832593be278415489e285ff01ec0ed83fd239a0fdc19b80bf076d076e1a0810f0106076c1eb8a1283b7020c03d810f05ba0c941e883f9066e29443a48409081a45745668a11067e2824109832107ee0dac45d81db078d0806041807b05ba043c011802b05fe0c941e883f9067e08021ebc08300f6043c16e832507a20fe4508833f14120aa41e3ca032c06275a1c5c3d10f460da41c7893e8683043c409807b05ba020c19283d114220fdc1fc836b066e241c5278a7914060e842c1432595ba204c56b42ff810601ec16e8345081a102445f82ff067e481c90e85d507f22b745688a41079e0f2c39487670e7a08544f98a63064a32143b18a550652338c1c54325867e4844317870a85ff01ec17f832506824732180d1cd060e0f44a8042ff85fe020c03d82dd15ba283c1808a5507ee0dac53c8a2f07422772192c0230056023a180c8bf00f60cdc3b083c685ff22fc041807b05ba0d1417f8add190a2b2450783010baa29041928a550ec60f1e39483f8864b077c192838b8a6626c2192d1e1140d0c065648a0f006a008c19b92452796295217fc023005601ec8e682018682023a041c0830a7608020eec1dd140a27e40f089f48403020c298807b05ba0d1420482ff071608046428a9f14aa5aac8e885270a7e283c5688aab13620c943cf42ff95da01ea107cc731529020e03d8343021e0b7404191cd0b55020e03d82dd021e11ac22e802308ca00cc041820f05ae2bb455e82010a8214d44d8852b0b322a7c08580e70b9e15ec2f38f80841f01ec1a1820f05ba473c52a420fa39a01ea041c07b05ba020c21f8a2506860d143aa91cd1909020e8ee807b85ba28441a2810f081a102c53e8083148a01ec1078a6d103229cc51287030d2e29bc53889a3064e0bfc2088a670eaa46fc3c18a5713fa0dd4109874c85ff284403d810f041e29b440c8a730d2e268c0418a4508d61174011803314ca14d45338599021615ec07385ef1ee9083e03d8a11010629147c28a11041e149c534853114ce0d142088a6f2d562da44fe853f064a1c4c4d1420f8a62299c697834480f728440418a450e920b1c16e8a7d021e102c20482ff14ee20541948a6d041e470c52b837500f629a4091851b0a52279428e83151346299c3fd94cf24421b6447e88b5161616b203dc10f14220b7453e8083148a1d2417f8a7706522054536820f2386295c1ba878d078e0c043918c7f0db204fc2d683c100f60d52180c3c7142229dc08782dd14fa020c522874905fe0ca440a8a6d041e470c52b8375060223bc4f2853314ce1c0c47e842912ce24443be43c7821e284416e8a7d010629143a48a7706522054536820f2386295c1ba8301270e299c2fa858f13850c0629285f514d215dc29e852f1346299c07392212ae2243445e420f9422043c53b881514da020c52283290e920b1c16e8a7d0b4a170c2e38a6913ca045c1808a5706ea1e1c4d1820f11de0f5c49b83c687af284453b83291226471c91083c78a5e299a107ca1114ee0b1c194830114ae083c48c897b29ad083e5088a77022e1d9c08782ff05ba29f4286842914e2338c369820e8603045c5088a770ece043c17f82dd14fa103420587a3237e0f5c6ba86b70da616b447e83c7042a218c1808947123224f449b8a6f0ebe299a3c3ca1105ba29f40878a77102a29b42e18a690b8e279408b85a501062914194853323f6299a041ca11021e473c53b881514da270c5088a77021e0b7453e878714ce020c477852514d21f7438e876118ea29bc4f281170a7a268c19a839523f625c42d289411a22) (ReplayFast.packedGroup 6 0xf1419f83f907ee0c5c7908634878b045c08783a710d2040c16e8759081a101c011802b0c7618d435396c914760c5400e808e874f040c08b82dd0eb21e7a1ccc9dd13ae202c4e1433586160c5c1fc432f83ba0022153c78715ba1c4c56b41e18e7e0cbc405877d155626c44bd8113107a04ba081c399074e1d6c1528117081a101c205802b081253ccaa387390f0a1e740818a5b15922b141e281e10a02038c8dd8139045a26a45b882a7100e16345618f210e150a9e19a877f12e225ec91f883d0fce18e409786b71472044415389ec8b1b1024206921d1016201c5378ac3169a1c220f0c58d155a2024087410387320e9c3ad8409054a53cc2069547022e11b422e8035004600bc23281e10d02040c2c684f126c655fc08792d50e262edc55c82090d0e1e1c56b410388120a941cc83a72a8e1a0431e875b0816045c22e8407004600ac0198501237604e408181050f8602bcb688267136d040e203875b0816140420495470d0218f401a802302061a5c10592d5256255fc08783f704c21ec450c46978d02092cab9810f07ee1ec43624681881253cc3ad840d080e00d4011840b006657cc79085012afe04e496a82e904160eb4a3741e1854a0e641d38117004600ac0f0822d011e1d9c4eb41e18eb6117401184091416078452886790f8602bc51596d104d6098c133957f001218f43e982e918890786204840d1416487456686970dda0b5c4eb874d0d0218f40f0824b01521894b68469795ba10243618ad30d76076a0f0c2d7006a008c204820b145607849584681806a008c204816d075a082c57c8a2a8c7b42a422090a0847308e43744571a9ba41121ccc117190a1fac1528399074e043c4058a6f07ee0e9443143a7822e0b721ccc11705ba0a942088117190a1fac22e8035004610240ff85d107ee0e7c1d283a3015e28741058af883ff202c0874117854a1a0408b81ff08da117435584090732276c34b957e87330a94340811703fe11b422e86ab08122dac05483a72afd07fe08b86810ee211b422e840708161e5c167839903fe1d6c2c687d50fb21c8c28041ff821e07fc08b8681054a313c41087ea87330e640ffc1ff0ae10b3e206840b059d15c608b87eb117e1ca20ffc797022e1a0415288bf0e52313c2e883d1021e207c10794e1230e152208bc63d0d0207fc3a185cf00f62b6c1fb807b08da11741b587570d6243d48d48c7513e20ca4236840d0b4a170c554811714d647ec0eb8a9d0ebe15c23abc07b0ead1d0e340873b894e043a0ffc07b0d02294c3b0840d080e1cec0ff863a8e771d84236845d081a101c57f4681917e1a0403d873b0c9e2b6c1af87a314a50d7e1e8918700f622fc32789af081a102c3a194d712e6471c05f91bf0ebe2a744cd836b064d02fe05f807b145a0d7c9038a7914191cee340807b07a2461c05f873b145a26bc56d8ac7066a281c39f8973238e1e8c5298d352c911e8e19b91cc8e771a041e89187017e22fc1528b510e521cec3ae87eb072222d445d84110fba1e8c51194d7066a039c1b992169177292454b8a1d03c20dcc5354681917e0a9434085cf16a21ca432791770eba27a43f585d1117622f45248a97138e0d9452e8a1c917b0a9445d875d08221e8c53581b30fba218c1b2808903b922ee3ae88bd082229241bc88bb143922f63d18379144622ee1b2886287330a9445f83989173518c8d29472916b29642088a5a90c7271c20889ce8d030a9445f868107330e640874681917e0a943408a7b0e52193c2e846818f56173a1cccb5316a21ca43ac839908222a544118a9a8c9f1d645a842a5854a193c34088b514ca2a0443181b713ce02244ff82af1171218e540886314c922e65f98a34916b29945408a911022043a431c1b913491a063278a65054a2a045438825021d193e15288630c9e0f448c388bf16a21d6c3a8854c8c9f218c1528a811522043c40483d7151116b60578b6a854b0a9454385ad1512193c5488807021d193e1528a87116a16b4544810f1042481c53245ad8b5a2a4403d8303151516b645a83470b5a470454545ad854a11b445a87e1150e11743d585ad15061aac340864e916b218c45a8a89054a2a1c08783031522203c1eb8a64916b27fc1528a87006a008c45a8a8300f62a2c0878821100e299454883d1147632d4523464f950e2a4432786c3150a1aec8a448b5854a2a1c087807b100e2a2c548863d8eb222fc5a842a5854a320c544807b151618f490589ff150600d401182071c86286a152c2a515124814431c07b15150a962068409243a22fc03d8a8b0c7a2a0c1528a65067e0fdc5a083f90e0e0c5c79042a58e7e01ec545810f045a320445f832f10161df4548897112e60a945a88941238e28d43ae8215148e24f48a986b714361a84383463d917e11743ac86990c7a043c5a88a9110162994a278b6b2bca0fda3f5ca9b1512104456247dd934a10444d447a38eb21d74526479f881a5462391d21512710b3e167875d0e710efe1bc8a14877b0efc1de8a628c7b103420386990c7919e608187228b1f163c33c8a6c8f1b041428047878f0e20344038ab68f0f2a34559476781fa1d363ad87228e531d6c5a84723880e102c2cb85008e27201c40f8abc8c9f103420486c30c9d1c0e928929522411b0e2368023005e00ac2328033081245bca6586e08d2f00d4011802b0066)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6cc5734365813a15cc95b435f8ebe1b421a2c55712d904660b794b1013215a408c433385b65acc96442f1ab82113427c41218f661bec09084cb05e21a342278457095e4b2c2be42f192a249648cb8901181a15f2090c6fb2b0a55e421f860d2e8a547208cc02301ae013c9f18159199606c4604811902424dfc1788104865f1c3471243298752553a193c06109224f0c00291748647526ca5942df804605942b480d7288e332c952847f009e40f42cf94710b8a3024bce81b085bb11f49b387d311ad0b3e2f296ca854f524410042a5867207e48de4229a542031a111c023044608a401b420f804637d481387f883ff1d4c27995b680db01b411541e1888a55aa011c0230689043608685370209045ea8b8e72821f196c005868a82071214a14953e817f177486a407b890a5deca498430805f440c795913d265e4482011c023005e173a01acef302da3afa019c0612ba500be03d802f004600cc56d8535041d00ce011802f0eee040c0ff808d0a6e28344d78333017e00d4563832312f620f429b89af08da117428f8aa9022604bc07189db188a07743598032806b02342068407006a102c8d6869d0ebe18ec08b85012b3657341f840bf805e13bc3bb802308d6078422e859f2c26294c0ff840d0816043c31091bf017d07fe3bb81e100461cea0f0c02f0a6214bc08141dd87424552019c4072d920fec197402f805e0f44011803300f62a740ee890f14a5077603d8023107e008c0818adb0a4a14f455489af0226039c26e4033806600bc011810f0e162bb42534033805e008c236845d15da1d5c35886b3239a01ec19b8adb06be294a017c02305b900ae9f08f14804700d401182cf005600bc0878bb70b1e481451291cf24160824197402f8c7200bc01582cf021e27744e6880d13a500be385802f041e07fc04686a1004600d434c820708ba02bc45f802b059e10fc3d58033021e2edc0459639020a07841fb81dd06c23c842f782de805f083c0ff808d0d42008c01a8699040e117445f843f0f5611ac017846500661dbc29f86931e420f5c29a91cf021e1e74045810703ba17441b7858d0a1e40120ffc02b059e07fc08783d70b1d07fe01582cf054e043a0f0cbb7054e22fc385846d08ba1034017846526c61f4c185831707e500ae0ff820f0a7600ac1d4852f0a7a0b3c0118033021e0784716810706ca0e8c43441e1821e07fc107853b00560b3c19b920b10d100ae0ff802b041e0b3c019853d004614bc08391f30a7616b2015c1ff0eba19e42ca83ab041e14f4167846b006a008c017802b08ca00cc204810f23ae17d43ed879d0a7614942ec8b4b10d216ac34c808d040e0c9c17b963701c60c1c19094cb191a0ca41de81e1135a297c5538acd0f820b2408982a483c3202c0f08ac8865329dc4d18a6902261372193ca0f1416202c4fe42e18b2a0eb48aa42df99da544c6a541ff841e02341b6853d059e14ec29785250c720b7c5228a5503fe294216fc0330046042c16f897312f6471c41e82e10652039c19343298b56043a170c595064e1a0c09782e102262a4a193c9b1135a07fc4d142e18e9e1a0c19387c106d629a48aa8379143d0b7e0198023021616542068407077e1d3c1cc868301ce0ca443691c705c20b7c0eb836b22aa5adc0ee4399936226b41cc89a2877f2a6c2d5943a86530efc53b89a314d20ca43e043bf95de0efc3e089b1073226b21dfcaab154e0e66405943a86db083c29e82cf077e17243ce852f138e26f44e1899d0e9e0db419391c712e614ec4eb8399287517461b783af2151172610785c90a7a14bc2e845fd80fe33f22e8c033004604144e389bd133a01fc0738cfc8b930efc167853f0b5b0e6408745ab953e2a6c4058a668b1b00d4011820906de07747a0453f8ede1d444cc43bf874622fc1df83f7066a3c821d1c3a307ed0efe22e80230b590dbe1b78a57077e290a1b6c36d1381143e26a934f0bd234f21b0d3991c8d0c0e03f8d44859f00cc3b88797059e083c204808b004610fc0468303117e1ca408589990a1e193c3d5800903ba092c2c680a70a7e4b548ca8361152e26a452688df0c82039c4758f6d0b463afa2c6c64f0ee21e5c16789990a1e00240ee803300461ca408587cd1e4245542e4453f83ba092c20480a7220644847958edb0b9202a475343618012011496a973f152e2b1450289a9157e196c2fe839504262bea152c21322f9083e08185ab02061d44107802300561e0c047420f821e0d8408182a50a7218d42c6853f0b561a9c3508639041e17444128c4e8b1b18d4081846d08ba16343a887530d6518e61d283f68c6b18d4081853900f61dbc152840d081622fc39c8bb50ea2195a31ac71d0b1b040c1a491fe86c322fc34081030c721d442c6876f081a102c39c83610f962ed408187510c6a0a921b0c1030c720f5c31c868102061d442c682a5006a008c3c18bb504121a1c13e83608d0f00d40118209081242a422085c920051a0608186390ea216343b782a5081a00d4011840b081222fc39c8f2107ae1a043ce87830d321a841048b4903ba42a422090028d03043c08186390ea22d441eb89d31386203c4ee46398b56040a31ac863080e008c20580330a721e322d5c2dd15da173a2c6d1cf02050f160b397e8874f093c8324117861a16aa081c103022e1034203810f05ba1d641d38869117e) (ReplayFast.packedGroup 6 0x5132332c6650c8d061e09481868c4f23e442b86268ecf007ca3d4627a87239721cdc4cb087e0e6a25bc44129fa0114b51442b893e1aec3ab43fd88f21c342a7809b25364864aad418789960ff2083c3e71e2d0216242807f010a061c3368009020e3a5c7398479009a112499295031c56132c2158e1b00c25f9c1598e3b0d163a7a215ccb9009a1124a81847924c6189c99a93251c56010426585eb090a128c20c83251cba3a7c71d8097039210ac6814107890a01fc04c8481008e041c5f897e9018a059c1dd8449260e132c3b3877d096e4cc448e877f10ae59ca3bfcebf1aee3b4225bcf251f1212dc7f447679bf644e478f8fe312164f84673912d276e5a421ddd0cf1ece3bf425b8fc0820f011c24080990012121403f83bb08924c1c99284cb09e60bdc3b380c50efa12142f583f70bea1dfc15993311de63cbc75f892507ce2364083477fa15a3e241f382db185d1df648586e919c2342425b8d328ecf011c04c8dfb215603144858f1f225a13762f2818c87771214867909721c20f9c2f587010f6e57a447d89011206429c46a8905111a03141dd810710564d342d48efd03161372215c401285e032cbd78879085620c23acc5eb0e020fbcaf489011206499c44681bf0302330c142938b2de90e5e1cb83f9079e330a3abc49f2916464423a475381522f821cdc7ab28c1061e042848500fe061c7548e97197239cc6c386f90bd601342248e1b2bd2540c47d84cb214e528c9988e3b1d3e128419241878012061c2f580090736361c678874f91f6228c8f48743818a3ba21cdd08d090a0e6c39fd5e90b1b1c048a6439b91f2215c99f81df818a3cb20c3d13720f647a441b885f018a263c78f410784c20b6c3db8388810b12142008441010a1adc00480450e7e3a5c18885eb29fa38ac47d8901120604e44709267120a223420b84150c36184c2c684cd1c36041c0c38e9f0aa2397404b88c5001239741268e970bd63aac2fa870107de5bd45fa8c5b058608fc13d838d0736077c61441879d563a5c2f5848508021c040c341078996429c71580491d2e1bb475583ef030e3a7c3a180d7020e058c9518e668e874fbc71d418791aa38ac74b86b70b4a061cbdf95cb1cba0d2c733824d08a9061e1f78877214e32cc65b8e971c7616a40df85570e7657c40c385810f121374228961b10511cfe00480450cda1adc22084810e9e1d0c18885eb29fa23ec85388e1082e105430684cb2b5a1abc13c80c50b1a1cfa3a1c66d0882031478f806125fe44b424f93750e8644e23a7c009008a1adc22084850dda0e1c6f396a711f623e426590a710ae1d3c18885eb018a163424080990cda3afc797813917e20ff43a687b71de51d3e24080c51e3e018497f8ce7225a1ba47f1473f8f5602643a6868b0e7e16dc75e474d8b02153c2ab8475093e16dc767474391f21c041c3473f87fa22c419d9636810b02140228008810b002439f844129fa23ec4708417082a02143a188a323d239723a1c74329fa23ec451831123d23d4a3a1c44129fa23ec4708415099a132c20b813907fa2fc4a7e8903111a240493388fb11aa17ac24284010a1e1be40628cdf1de63b4466d8742810b3aa41888f91099604e41fe8bf109021334a7e8903111a240493388fb0b1a031430690a70bd612142008ed50e9a155c39d86ed010a16022c6d4fd11f223ac42b844100c24bfc6a991790b461634aac474d9c1e23542f5848508023bd46728ed50e870f9c8ce95ef2bfe1cec0c38183045e0844ab288cb0bf51cfe00491370882558447d88a323d241ea39dc095290d1ca61ac815e83fb09d49e486b28047008c0fe4419804610622c3c0230b0d1c8e011931e844b008c112412580460492389c02327810866011821881e7008c079470d8046464a374c02327391b460118bc88d9f008c99946c58046350a361c02324e51aee01187988d2f008ca61469380464efa345c02323151a1e011925283f7008c0fd4475804611d20fac02303e900de0118036884b132c212468388924d4a340c0612bd919e637f8d708caf50cc42c464f8ade5dfc68246358fa6188624286210496392c91b924f26f61bb426585db1a61188699188fb070e1bb4b0e45d18052566a2e7c27b0d5d173697a929d241114de37c85368b93258c9ae414b8516052a287c48b0a1d16b623f816901be52da2d5d439293659a229bc2952991052e1a7855d032e4e0c42c8877114614dc0a54195849e199c14a80930b0620dc45088a310be230c45689591b9a463c9c18561057e0cac364819510920fa4ad1458f87d22f722c6d3b3051e474c49e453f82720ff229ec24f11f623e445188571276003c8c744538cce0a3412795d10aae114c009903a8a6f004c120451fa63a4bb2287c98f293617321b3c7a706cd11662298458894f47a4b6685cc88db228c8f4446b851a196c37c9561233623ec92488a32fb24822232c4c72b8511763d595ac8293199c2ab834f029215ea206c77326f9102e2f9942888132f54a18940c880f256c297957887e7177492643d7a7d61b3a1dfd4b109f605bca3b9166877b5a9cb858de6875b1c842ba43a9840e08140e987630e710e8e333828d2e924b7a166c2cb059a20b217ac76306720bd210fc21f23910e8643396b287334b7477d4379a616498a1b7c76315710db65cc8b9d08222e6a0dbcae5036e)) (q (ReplayFast.packedGroup 6 0x4e4c01a86f92e3a3ba2418d0df1e5a110418893b11f2205847f848079e3e44dc28790ce80b30ea42f58059018a3aa474f855119e223ec9128e5c8fd7029c73a4059890a10040628059075217ac75483c31c7634940d08e672b9638ac67482851cba1bc4ad7890112ba196c363926711f6228c432924904a65674a60877d2e42536c15f82bd0656001c0098579190e03b21d4c0c51d2d016604280c50942026c242840100fe3a5c3f580591d4e32e4754863126a64d1421f8e5d292a1be404b8667051a23ec480873b118a499c4ae8e3b0a9e5c7436481a126da399c3f0808d0ce209d42ec84bd07511fae0628e73018a3a5c2428401062253f447d890124ce3aa47158e5d0df2199cb8e873b1cce572c71d478f83a255a2344c34b22a108363de86890419085637c8fc483170c7418b81a924d90216042809503160852162c27f17e9062e25382c51d4e0024b73804508fa32cc65b84410d6e15dc24284012ef6062c47d88f91c3621dc47088f30e1a1f5c20b84150a9e15a474f861b0c2638ec0c4942f19e6562c3c785bc8faf026c36880a6842b08540428095094d085604a8009042a3aa23c6c5ef0bca3a92253d2dd1ce508562538e5c812b021404a82148ccb199499f44fb8cb205bca5884fb22ce547c12593168edb21dc451978689d3127c2b1928f08fe026434b867502de13a4a28440989d25ca204ac07f08120b143b680610012025496e95b521a90256030867708fe026420085630d2e127c14c85f3251e19cc33a8cef0b365034a5a94032af23d9c02080948edb1024162876c8e9f17942c992b90b61195e0628eee812b3d9c7e09057212e50ac04a80cb0392096441a464784ba195a204c07f0e9e1fac20486471f1e002496e878d21ae59cc42c885f10ee499ca178fef02d2011c703824b21c6578cb7a478d9b5e010423f80990d2e17cc339867520b233bc0e494b526323f0a323c0990da2201cb39885d111606442f280471b26041c0df440980c21adc03f844125fe20c441e818b008a176c2f786470dda44f4220847f01321a5c3c684090ce619d4aa98cef0b361f5a41ec06108824bfc81a8563093e17cca1488f92ef617bc820483180c2110497f86b701321b44004976f03151fae3a786b70fd620c4278939b053252c40b7804f17e24b7409c96f72f124cb428d85470bb620aa3f5c29900c2110497f913d053252c40b7804f09e204e4b7b9789265a146c2a385db031600223a7c76d0e9e110400487eb105b029c79547eb808a11fc04c86d1008e364c0628f251d7e3bccb31826107ce0b6c47d887711aa2384a178389082a3b443d584cb2b751d3e2788299273603147958f251da22fc42f28ef32e7a3ba210ac215010a1d3c3b687db001233143ee47a3818a3b223a7c215058b0b14004464788821214a8d8387105a401c47c4215810a1d3c00482150fb6263c3f58858842b143c00487a30317110403092ff008a4e8cbbd807b031623ec47c88e110ae23ac20a841722f255643098215126e474c3234831a5ba43723d8c16f274d129e24284a68e9f1d3c3d8482d890a110402296a69057435482b90972e7a3f02414c5e52e79184651f8edf1dde1844764480d9dd247a4796474f8e9e0022403d2dd21a91db606287ca8e9f1db43a788070bde179496e90da900f1f6c67888fb0fd7228c8f487dda5ba415a3edd2dd21bd1d3e3b684850e9e17bc2f287d5094e42223a7c1df0e9e5dea3eac5ef0bca451a3b6c47f0f8201fc3b6879909421f2e96e8efc8f831f3464f476d80fe11043b687c10bde558447d88a323d2423a3e0c045088211fcbbd88fb1146238420a84cb281a1f343cc84a123d23ba23b6c44100fe1db447d977b0f4717bc8a6476d808a17cc3b6829908fe23544708415099650343d587cd0f3212847608ef505b609841c483ef1e691e662f9856308fe0264136d28f08ea09b49bc476d88fe1f4c0b989b28c231be471e42cd8c1a2c42090c13901ae058c93e4085810a048424282cd0eda17ac0048cb7196634943088e5c8edb02140908e96859b021475381218f460b343cc876d001217aca6e82650242423a3cec5eb29ba3eba3b6c799059a1e8c00485eb090a1bfc692859311f623e4475876d0e851e6616687a300121e746d28da90bd61214692861120ad0b363d187b1059a1e64004479b8d26508489e4799895211ec03084851b0e45247f78799227a59cc42c9307214e4fa23ccc68b21161964ae28665849a0a2c3cd8858895317ac9d89515095112de14f86e28953339ca0e94a2859b1ec43d1879921ba0b3403085eb088212dc02294fd274601ec97f88fb11f2062c470885711d610548bc955912925942166c4852bd223e442b95db22f223ac03092f9012617ac2008441096e011403d8d7d2ab2184c166876b042a24dc8c289170aaa251c33284a88f3301842f5901308820c449d192ff276206043cc47b1818a3caa3d1c79f001244d42ce907a8caf339c0c286568667010413083328f3f031478f4611890a100437f85930c2223ea3ced2d5096d1e667a48fa1295640d23b6c8a32492099420081c922fe4b9430682c912b6184421f86178ed61db421646119146492413281c90cc245fcb9093e528aa4b9439d86110c2e1eb4144855327ad1e5e26594a28f1b127ca75928e8f0f263c14a980e8eff0f9c0e1477d851a) (q (ReplayFast.packedGroup 6 0x1ec04c809f010a57f42bc84b90ac115e685796630a6e42b43688f5e8973093c25c443188623b222b6c4850d01158603d8f528abf429ca7a94a28a134cfc7d244fb80825272274c66d0736127c359847507561f3c2b59599041511de33b807b014e3ac474c8f36881301842e443bf80f63afa04ac0430a1e01840498401267e216442d88e1003223b4a858417039207345e885a280f7101c03d843f084e027c04a94b102de13c409c974b0f6101ee203933900f50e6632c869680f701ec203847f081211ac92e80c5077e0e6476f440980f6101c04c848500c2102437f8e99299212b414a88fb11f2492442b92ff19ce10c47d68fb309f611da204c509080e52c4125847f013e102499f885910ee228c217925d215e3fbc25cc185070510be2138084881301ec284840708fe157c2049059077f457c04583be88134c94809407b8a12101c053816f08fe0264235925d00f615a408c80d7254a1c4ca2385c50b3d01ee203847f08d6497428494b1049605bc2428401081213a42b086ff0cc20e1c47d88f92492228ca2a88eb22fe5c842a7878b0c1e18543d597290b3e132c2ed8de7000e00043be92e500f610bc164876b0971158620380a7215e3b4c41482991e4d13a6203850900c24bfc74c829922791026203847f08d6497428480a7081e121420481831dd63b143a782991dcd1026203847f00fe142404c80610a1e4bfc27486ff070e23ec47c924910ae339c68d8fb31f5a1a5c24f839b0ac6196420444e9880e3ec48489085030a4ea4274455f83ae11aa1ccd2dd0532195c3d1882907311426203816f09534e4c235c09f084e0252218ce991f4910b60b682e901120422203c09f005f109c01743c3ae9a19f21cdc49f07350c4624f85d885fb15b423a423189425f3a109d09920b6191c7e240659d8211ac759405985523042017c08500b200bc17e80650bd61214109860d023a3a9cace8e5c842712142f5844915b24d4c2658ea70b2623ec853943d1d55019617e808500b200bc6f18e7329fa23e442b80651c364cfc72e4065814e397408e806929fa23ec85383111c5617ac0eb813900ca399c13a82e90bfe476c3cb8e3a80cb53f4481888d1202499c18885eb233a093c1f381c3030204448b0828505760cc4097886f113a08c4032821300f50f0613a96ae85fb021402c802f1d2d018e1428cc2805f018c01782fd0bd6537403094d90bd619dc24286ff0f3a164c97c890111f2241442b9179050a0f04847908319d61ecc1f7849f08c21c2c60e88268783349482442fd80c617ac017848505fa0f0421f895b0c1a56743a143c188f61214200949511f61d0c330873b1a4a03147798ceb1da10bf617e844107750bf6031802f0d6e1d0c17e83bb818a3bf217ec401090a525447d94550aa61554330873b11f223ac45192490bd61bfc692917f2e42094c30a85791afa001c00092e5048610c41e096350ed60bf44684183a086029c76e4063805e12143cf806100c6060c21f895b0c1a1bfc4184183805e1e7c74c907a80c7433c22086ff1d32018c37f806125fe1adc24294c9095a23ec47c88e110ae23ac8298f4f2bb655642d1828f0086542cbb996a680c7018497f8485095a23e442b907919ce517c8008faa806b1bfc1c388f911d623ec4519249090a1004330825328aa5c848bf8cf30abe15843a2860f08a2250c48994bb086210b40318508805f121403f803500c20f0c017847b0952060c7068fef077610fc4ad95850c66132c271879a877712140c1949511f2215c99f908a805f00d41e185eb01620eec86e8441062200bc9d193b11f1e0604a558fee877700d41e185eb016212142408407088216ac1dd86e919d643540c690968b574e4c5f88161212e415c7e083e71619101e9c9848100c21214a4a93b125fe23e442b84070dd205847c4831121a9101e99f8fae878744d424083c30d06433a1e1c06108824bfc89686e91fc644e40c285ef27450e6e2b6867508e900d6242879f018a00d479581838cda18c49a993450736150201ac0c50f3e17ac04c81d71e563bf4240866d27260c44a7e80351d7e23ec4818161214e23544468ee91da21d34127834f0efe46740c187bb07ce06bc1c04059810a016420383c31c363a5c75485eb0c4e56ba1e1c5ab08f60f0c03088070bd6536441a86f12b5e23ec47c90a72492215ca1c8faf19d60834824483588f612147f88ceb1a4a42c2403c5ab0786018424291370de2201c7f18ce710ae23e4b34843f12b61834418c97520f5201e378847b19d61e1c85543c388f612142008f2d1e3e1bc41e185eb2bd23b4447d8ceb214e4924779820d841a2cacbdb45ab900e01842d594d91b0e17ac03090df10623fc4220831127464bfc7c881811e2244fa2d5d0cf226e11042d5907a900f3cb478f8efd29fa23ec774844111464924378848508021df4a2a9721000e15e46f3440780b202142428407100e3a9c74b8ea91c364d4c21f86272929201e0428059080e3a5c7548e731c36189ca7e440780fe201c41a883d0bd6121413b863126a64d1421f84cb1a06518493294950f56218447c85411a0e5b04475883f109201846a994392ab206048418503080e4952424cce1266d20fe89f8f2d080e50a241ac8070d0644d2403c807106a20f68a48d871e5520d69c98831106a361c77e4835862253f448092671b0e) (ReplayFast.packedGroup 6 0x1ee03d83bd00121214220803f04c6493c6b88701085f17ac89c43bd885e0022147c441090a0e1c47c885711d645e42d1828f077910be217848500f6110401f8065006a098c6b88edb10661bb4380860d105a11f431087d3229a19b42e7442f890a01ec220803f108a098c0044199aa46066203dc42f001257d4429883700f647a482b842f001201ec96e8263090a1be4afa8853106e47a4b3c907a80f710bc004807b09521f6c89b44a9abea213447d84850e7d11de2f596ca882f00d475443bf809a59d421f93e92a05085601d806480f701ec242842f042a002477e803d2bea026c42688fb077e433c20b90d50da24374235c9690bde4382218d1bb212e08b4b934417a582101e38090e0877f10bc10a80092bea213447d8485042643821ddc6fb2f590c960e4803d04824c343ca84570cd2564c2bf8747099e236c4648989125e1efc30e980286231bfcb3c4215885e01ec96e8009090a57d4425885122e6465c10a807f009a1124188809b09460eec3369503278e4db4265854f2d1237ec7c1890b064a44b4a178fe287770024131913507335d8cb3c42b9845a0ae4af0808e86233cac78f9503278e17ac2658ebf0afe528c39a854f1da23c9404e938c842b002401e848512d217ac2f7913884271c04b47407b801201ec21795f51096215c99f87dc82031c04080407b885e01ec00495f51096215c99f907a820317bc9cf407b885e0024afa884b10ae4cfc8478263007a1c042f4939e80cb09ac33c4035806a1104203809f084e0e6403280852bfa01ec10a821302d20314080421580f6101c01a8427013e0214afe806507321104058821302d228fc20b885910be21dc451926706221be410a90990972416a188d5fd0622425cb8e90568623426482d8e3d1f89084e9c990dc80f700d4032844100f60eea080c6111dfd01ee080803508820e640328427080e027c04295fd0dfe0184058807b090a05a451f8213082e1e1c42c885f1eb2410c7db88651146499c4ae8253231a53742b6877d280225d406582bf0656001c643977882031bfc0308427080e4be40588035013e0214afe804700ca0e6422084851c0e28fc188824b016e217c933889b1b0a4264203847f0126002c4c7920910b21eac9598100873300d422084070132027c21380852bfa4b7406283990da23bf484b84dd21a90e66203803525ba110486e84411dfa1bfc2038427013e0214afe807f088211fc04c848500c24be41cc83bf0ac61a5c24f839b0cb219cc20b885910ae492447c85930862062c2ed8d1488635c8434682692085105e6738508877f3efc856864720a90e6637f806125f2110420381690ad21bfc23f8311296a167c3ad84e10f560e6499f924b2e410e666ae869320a90c462ed85f3012b537482a4035880e00d4062816908d64e4c0328095090a0efc79580c500a21bfc25688fb24923bf4a7f84cb24d219847744095880e00d40b484a9080e0c4401a816901620254151914924a21c1414a8b3a812b11ac1888417080e57f485783e708fe00d40b480471c0e092c04c86970cb20e6421884770e02424c99f828b10b2228c1218013012a438a23bc6b7080e57f40eb84768ac3217c1458d5888ef1214213945b095a0a3c14588f920b223ac02183bd0b4510c6203803508d60c44afe90af084e0f9c0b480471c0e092c03d85610516516c3808f96873311fcafe97e50ad202649198e0d0731105e997913c87331a4c69b85ac8623101c03092ff006a05a423595fd0ad2121437f8e990a6e12b447c885711d602d4aac81810a06056c4cd8311210e17cc2e943118622420a1bfc65924d10d062a885dd2bbe56f2108c58506fe03b20c1c3c5215900d601a8065a5ba101a01ac40708d657f42bc8677006a01940c18fb7014e3b1c74c8fa2830703142bc84310af21bfc24284ad1202499c44d9727042223ec47080432a1613642688ed1090a1bfc25688fb11c2105c13488f911d6492448184010126018474c850f0b4620e468c83410f5e2f5a032c035080e15e424286ff095a23ec92488f910ae11acafe88e110ee50bc6738065215a0314afe86ff0cee11fc777950b099650343d597210305019624285790dfe12b447c885719ce23ec43b8035285e101c92488a311aa2404933846b11c20f9cb93822d018a09a437f8efd00a211fc04c80432a16105c265860d00ca3b9ca0687ab2e2a1a341cc8eec80cb0d3c2e440358af201ec01a84771e7100d62038579090a1bfc25688f910ae11acafe807b19ce00d40628eb4806b03142bc86ff090a12b4213826911f2215c673840708d657f403d806500f6121437f84ad11f2215c6738cbd19823adc35b80350b5517269729289070115e620392dd0af23fbc0628ed1080e17247f8850f1f81172604c86d11da24cbc7f44579880e4b742bc45c58cda5e6c3864579818a15e42e2846b1e563bf413b84072bfa01fc23f848500863ba42e483872d4e23ec3068877114650bc31386570f821e64234936a8caf3ca42c190ac8c4f02643688f248b931c0479745c58af201ec0628ebe8b5703147594579884e101c04c809f090a0184673885910ae21dc47c8579285e0214afe8537095a1c042d5806119ce216443b8537285e032c45184b9012a42bc84c86d1215916ae849809921061b448464579884e339c42b88f910b2228c43b8061080e)))) (q (q (ReplayFast.packedGroup 6 0x42a489285ed1bb211543db8df122320d2cbdf8fd88cdf11e433684a30e1a021ca458af30f42519ca1385748caf0294429885124ce222c31d460784ea181a31dc3ef057e4f7c0df461d8496099c12890a920a2231c9bd968b1612183426581390c0f0ba48ed45e984ea0fda218c6ed00ca00bc8888f15224a18ec032802f224a3c5488886ed086200fc83882510c3a569a218c431087e1bb4032802f26a6430477c90cb0bd217b482883ef10fe0a144288607198510c63768065005e444478a912508621a0c31d4431805e444486288c71ef244943768139086218ee00482632bea1876429885124ce222c304c5ed07de18740df443180d200bc88890c5118e3de401f84a3224a1bb4213860920e21834128887f07de48dc4298431166a132c46c90a9045a557c3db82d70711185e1778b5d239e2d12308c19b033e020430892d08bd317a486541a5834e069404093eb0c235bc4b624609a6f6430486585ed20a217a443f83ef050a21440618607911638ca2f4cd5b20a1169e185876f1ad237dca9b85d50a5f0944602450f811a0224923446bad7e11aa27fcc05056a31b46a78c6e89d70e741e695c9053d12ce2ba8609098e00da258c75b26422fc428044858f421dc4ae1862f0ad612fc26187f90bea0c148ff96e90a8511ae39985750e4218ea220c09d01ae00da1e1ce050dc901ee03d8df4875b1aec1d687d881eb026413b844117ba127c2fa40f3813a509c23a407183a6015404d80710ab6082407980f501f20f0a220cbe517b6476434f86bb23ae0234102443184ea19b47f083c10c0e2cbc0468bda885f182401b80e1898e03821ddc24f04c23fe21ccc02f1d190e56251809b0db2083c1ee8228842b1c3420c8ae2810b4a6c284407b862647249014065805e3c5401793d0806b3b8c12790a8805f019401780850dfe09ac7258395090a085421f807b006a1cc413580a50dfe214c9339259073213d496e8ad90c1a45fc83d4399a19e3bf4b37806908610e56242802f010a09ac188432b86b61ea2032c065010a1214017826b014a213447d859307764b74217428f909a228c5d942158dfe09ac4444065810a00bc242806508823d9c01d846a80cb00bc2428065042a3d9a032c03f00c902161478085005e01ec0eb848508020cac845428f810a0a3c1cc807b072a4e5c01781d7090a10041959056851f0a3c258432b8df202443338251051a0294429884b109a499c4ae8837112e23ec15e832b057e500436494db19e2539c40885a72bd62262258c0850962110486786f920ae00bc24282512cf112c6042802f090a0e642584395872a12cc017807b26a610fc04286f92b0512ce03d839526a610fc042802f090a105c7a944b1a0ae105e1288cc6872b00bc1ca803b005e02141cc82a721c10e56042802f072a3d9a1ccc02f072b1be4bb0402180425732042c08525ba0214147802f090a44d4845825107310cc625592eb05f50a3e341807a83fb4d1427f84eb26f211e431881fc82072e045ac4085810a4374042810300fe437c03d828f072a3bf2147c66d1b5611f404d870d0da2159c2b2856921aa570c2f2864710550216081802f066202140a1908a810b00bc0428edb12be00bc01f807b03ae0a3a198c103066200bc0428417005e4534858870104ce392a20bc441005e5d843ef8701109a3cbc47d87d72cc645021cacbeb005d0e1e128908c866320b486e4103805e121408190cf20ae0944203967880c7060403182ba820700bc8f8810305231c0489c426d90fe416a081d761005f040c96e802e8207105c08180b10a1d040e01792dd006a386c08185e90cee029a081c5e904da040a089d71d1cb5040e01a87eb020600d408986f91d51044e20b84b1090a11041c388f911d6185c481888d12022574017810300f600d40eb878d0e12173c08383f718b63134631808d0116149429d852f17622bc462c8c6718a60cc408984b30e820e548fd8cb31d56198c4b896f325be0a4446045cf8fa651fa258c07b006a047220bc103082d102e23e969c84db00d413686770b9e386a136c035020600bc03f8e1b0be6158c04d87eb094211f43e0826c820700bc01a8103081e129a081c035084e378c08180350cae018497f8e9e820700d42138de30962127c32b840b006a184424f81030cad102e0178563006a39d475785ef2ef6102c47c4657806a386c25880350b9d040e01785630be6040a258c0350e6219b4017847d00f600d408e84b10dda1aac32b87011c3d195e23e811d0cda191c1fb81070136128c38686d10b0e162c74f85e516b112c603d802f006a04743368647020e109c32b8e1b1d3e19bc33885e503124e5c0df888b11fe378c258467180f600bc3368035023a191c74f85e50cde19c4bbd84a68ce3062447d890310ee2234a17919d1c4119be23e870d0ad238ea32bc47d0ac61c3470d464784ea5a4a31ac56f2719189e27a8ad88c431c64421887313061efc1f785a9037e0444097461d8302018c15f46118df63aaa147c701051d17a601a8e728ba717749ab45cf814e39ca287c0351c36143c73945c9803e557217ec67105f916b633797248b57199cb0b457f8446532a2bcc24d1cc115b68f48e5a8a1311e495444bb9d364b7473b40cd819a12ea26ec3dd185905160a2945e810b110431a407b884e01ec04244a9819610221dec7e128e9) (q (ReplayFast.packedGroup 6 0x240c853888d2e9e5a240e181871f111ebe24086e9042645023abc5eb049a031c2038725093601bc0c887af2cc210fcaea9665110a24748ce95050eae3d723d7c7af11f112ce13c84b28f7f1e7428187bb888e43b23d7c24d09361e8e22396648f43111caea4407849a031c20387cb00fe10bc77e4407849a031c04c8047080e06ec6c986d125ba3f0484b90d527c21e7e2f28987110a4672203c0c700fe093421790cf0bd61e7c7e084070e1d1e7e2f58dab090201fc24d866d027e1c94374877f212e06448ce88851116599447f843f2cc112ce33692e9093611ac35986bb09651e7624581910bca16ea217c66d09020264974804709361e64217879b8936111421a890a885f19b4240809925d2011c24d806f088a43b403c98070a2e10ba3ccd687088a10d4a134797890e1794b31958b087e140c87641438dda50443c58f8904f6050a3c5c04908811d5e02487568eff43543a78fe88eaf5044220474f88f203ccb4342b985720aea3a6c2db16891d1e0c8919d110a215c4c3952105163e9a3a1cca304251cfe2f785e52201093601a90e9006a1cfc784800920ca09343a18e81008e1c946c991071f9a43cc2f787010e1d1d0e01e8101220d1cfe01a8f09006a1c64336848b2142419414583e7018e0264240873f21e61b4487d81912c021d0638091068e7f0f9c2f580b31f9a1a2c87d8191233a4edca90414389aa050c9c74635813a43c431a90b68e6b0a2ca9688f88e67098c1268e548e4b011c1e247198e32400c1278ff68e33098412690448d870a2c0c89600896712cc2ba84c32a891a4e92d89232e9d1a0674b974f1c5519f62ee8551259a56f233cc0351d0119d6026844909c6540a2efc5df0aa2363a1d0c8fb214e174a06ed2db01ba00da039c2db2aaa01cc1d0884e8433086411b461d84ea5b122b0c6bb23ad10ae3e485748733155cac842d388fa15a43864143ad621612031c5e7269101062488061028500d6017866d00820e6404c9393090209dc02880632bf654e434b90a905a600d46958fd71fbe15842f3818d1d9900d6020839905a6018c02882772a720fdc0178107296219b404c84810d2e57ec215803485a7014404c82d300fa1b0a215d0a90eea0c7418583170e361c943b88ddb035a0bcc4a6818917262e1c1b98b94806b01041cc939300c6014413b953907ee00bc08390a90cda026424086972bf610ac01a85618e1a56ac2e240359e2606ac01a8189170d10ae05881ab005e339c0c2885d170e222c127842b20dd0e662b083988083010403143bb903e2d72032c47d05ee1d8c3e685a0808301042b08064828f0eec30e40bb820e0fdc0548b86808311f42b081470dd200bc96e93ab0732011c0b483c521520eec0049119005e02ec02280411ec502ee0308093005e10040c8945f10b22174445842b03920a2c00c80bb0ce30324a53442bad2241da0a3c47d0ac200bc33681470d2e026474641478ac200bc0a38fd71d16011c2158d9310b242a443b88a3097241ba0a3c561028e36041cc4147805e15848548e8d008e0644a2f885d1116109c338964f028e13c409c9789265a5bdc28d97130a8d051e0c881468ce305bc0a3461d8c3a3e6a0a3c02f1fb2517c42c88770aba10240a380cb069e3d4a337c2792c1918760a58ff88c1311f43558b170b31169e8618fbd20a2432c2f3973c8ac3018c2b0802f25ba43122b0c09f018e018c2b0802f001211f438687d70d9e15a430485a721521f7c425885122e6222c7ec888317fe254a2d3c47d0e1a159c2b2809f0cda1f4c13a86470d62570c1ca85a68c13018c01787d7223115862b095f510a2222c131806308fa00bc3f88f150e1a15a47ec8bff224917b623e87d308162c5c355456180c600bc88c809f0fae031a26cd21f2fa1134626884d908a1147e1cd875688630fbc2f681be877b128c0c080bd077a16f2215c061005e4eb46738fd68287061428f4063805e44440a18063005e10ac304800920e200bc248806100a610c42b090a88c131a0c0a1442b80c600bc1cc89d920e1050e031802f08560e640a190c48a1b00bc0a1c14320e110ae0318061092200bc21591110012143485490710ac3098424095c50516072442c885d1146222c120834f1fb21ba488c81910bc24672286c02f00c21244023843197e20f147bc97e71fb110ae240809900c60184336802f04ee10c435794c70c5e18a43d591111bbe10ac88c941f0b6d11561f785ed18b510c60318061092200bc3769111224a0fbc218822f20e110c689283ef0bda41c4028828b049e02cc85483c51fb108be2b095c480c710c4017842700c6115478a4063845e10fc032802f22223c54862850d001233dcafa885310a2499c41b888b224a0fbc2f68063037e01240c08f791986135483882852f665622286c03f005e012c83882512b4e214c428926711164494031c0690c120fbc2f681bf0572018a117c431005e109c78a822f08ab013422485092a06138c337422f805e019488890c5118e3c5430e800919ee57d491b884f09a61334471850d0012184cafa885311b200bc67b8f79007e41c422a95f510a2222c429883724ce00bc33b836b224a37846ee83ef0bda06fc0c08cc3050a0aec986822f08ae19ac31095928c3b00bc0329111218a231c7bc81391e2a00fc838861d26f6569c91b860d10a6132c30388d908ab) (ReplayFast.packedGroup 6 0x4444b7095f510a2465ca828f788297021474641338286021405a809b0296061c0c9830320463e6c806855702664dc49e2902509964c247a141938296061c0a1808503264f1486082b10b4a098c47485e12b12132c9b890c48327052c131803d030e050c04280a3109621448b99197032651140429118832748c499884cb26e23ef4a178f62830f050c04280b50cda128c0c390c4829702d40a18d95010a01a4251809b0cda32ac7448e6d08f2504cb4384450e9e4db40f081330a46138c28e942300f24a0c74593c70d761e9c11b82f5067e17840bb83b3020e2d620a1c03521d20216042800881df32c43ef40cd81de1422042c0b5018a02d403484a3019a02140a194452bea098c429884b10a2213493388f3111623ec0a5879722821c042f7863a82975114afa884d11f63fa496087011fe5050e0429445028602d40428d95019a01fc034809b02963a7c71d8e97090e17940c497f50ace111c21490ed00f233bc281958b2f5e24c4715888d2ce2467411b82e51ccd052e034809b0bd63a7c71d84870312542471584470852012487680790a06562c495887703aa4f54064803682870214a228085019a02d40a184a71d2a39bc71b84870bca11140f08503278e5ebc71341438bd639cc74f8e3b088a07842438503278e5ebc7154133809a1e6a042c0b5006a021409987d721e6021433c80b5019a04ccafa8851232e222c429883700fe17ac0a141478bd61c0432b414384c6019c02280350cee372c7e68dc91be25d44a518f6d09a613346b2814720ca07240a14147806a330c0c08431220d050e14293f30482347412183210f2a19a43104133816a19e40428045019a00d4afa884b10a245cc445814b21f643cc7e685e507da50bc2d880c91eda5e648504085816a01fc04d803502661b440a190b70dbe02120a1c0351d0257d4428919700fe17ac85d8dcb07f904ce01a80b5019a3a04afa884d11f6212c8b9807f0946026c336813321763f346e590fb21e611e49b6942f2cc6159c2b28f6d087e4d6a099d5f510a221348cb88fb21760efc87d40cd816a00d406681a11986511414287331d0257d442992672dea441a066c147016a0b4c12680cd225a3a5cafa884d11f60a4496040cd808a01a425185eb019a019cafa885310962144426919711f604cc22384292baa01e4afa884d11f621448cb8853106e098c09f867703aa420c3c581c91f124e3c26a974f0c36220417884570e02050c986824706d60a2445b413391e602442f583ff00d2128c35b84870aa22c1ca8293312cc6225c109878909a61334208843f2baa43b403c95b10c82140c0ea89bf0b721e2c0c987690fce3d4c4c8813308a1033616980690d6e3a7c223842921da01e42818551090e32dc65985eb07fe39740ea80970f1638ac34084d50d262474490867d0c36184c47988970e0226fc2dc866b03261f9c4c880cd08a1093605a82d3028e19e401a90f3029757d442688fb10a2465c131803500d243ec83295052cc64cc40e48f6d087e1044b4a916a828f02d401a81470342330c14294450cda1a2c23c85a505a619dc31a8733209e39ac6cd8d970bd602940e4885310a2499c4498837232e5bd419282412f823d820a3c0b505a604fc33b807f00d2128c33681471b2a061c739877f219e36946d4803d2bea098c24385e50aa2214c4258851297e59e43ac8893106e23cc8cb843f0dda57541de90572822330c3c58285064a3d9a0a3c2d3094600d4336807f1b963a0487990fb2176098c2f5855108f2013407984252b1102d612680b5080e06ec0638099008e364c36890a902963b640a39024829702d40638407049a06ec7ec80990da2011c6c990a91e2a4464130814b20e1101e05a9111049a10540238407081e02d40378f1508ba51147ec866d01321204974854f223212cc1b690a888bb120424d87250dd242a488c81910bc21602217d4452049105605a9111080e02d4126849b00123c5474680450142212c3d196e0880f02d412680c7300210bc862436d830a12542f082ad0b610ac6a2290c2830f027403784792f621e649b640b5849a031c04c8047016a061c0dd8d930da23b447798f2510523ba20c3c0b5080e103c126866d018e120404c92e90a9e011c0378f1f0bd6061c7689445088e12cc79290ed1de6121c0c485030b625f6c2dd418789021c943748ef31e4a3cbc3db8701068102d6203824d0cda031c240809925d2153c023848b030e06ec6c986d1035600249f080b5215a3fa4156976f23390ab6443888510ee215c94840b5808a122c03f849b00de19b41b6843f2baa43b421a864b0a061e744958931125a223c43088ff2a4202d4960800f0dda0ab4158930126c90db6b318d2311f618344708415020e0fdc265844706d9061e20380c7049a061ca22840f0cda120404c92e90a9e011c24d806f08d64f84259845d215644b43cf8fe28967120404c84b288bb17ac9f0845d215a3fa41f380b30516420a22ec5eb08ba3eec2c0d19d088e5994442445d8bd6261c387891d0dda11742c04187849a19b4063848101324ba42a7806f0dd2061c89681910bca1d5caab843f21da140c3ce893110c25484145907a8eaf031c24086e9049a061c896866d01324ba42a7806f11f223cc3df4187849a031c336848101324ba42a784070e4a1ba424585eb0eae42b41f387af11f6))) (q (ReplayFast.packedGroup 6 0x22c87642158902026433683ad0a8105f636c82aa8287111c21b402d87ee00b2093c49b00de0b540259305006e11949c8402d824e01bc042804b005a050c0fc93d90481050e0938085009600b4317860b0936085434d833b02fa050cb5594ec842b126c03782d5010a00b433680c701361b3c098844700f207dea058151893601bc16a804b011e43b40f681252de1049e1fb8127010a00b40fc967081b3012c06c4127810a049c037802d02f61e2c0f69670824f0214016862f024e1a7426f91ff02870214305862f093601bc16a869b117e050c34e80c70e1a08541b083670bea2d240a84127805a02140fb95c909be049c168807f06932d248544127810a049c24d806f05aa19b418f8131018d0cee24d806f05aa0274982814283ef02140fb96708523007cb6d41f58ffe324a0a1c09d028507ae5968b2910122c920c9c6a10d3e158410240e5988230c41ba8c6881ab01e4148402d81aa02140168193011203943508205067638b2072c02d01aa064c037808b21da14b4294849b2baa1b4c36a8079010a022416a817f018e08a40f589d507ee0fcc8598ff301ca423a0f5c8bf02820cec1a4852303e9064e0168089010a012cb7d808b0cda01e424d948b018e04c4a05402d8cda07ac203869f0d4202141be804b01aa08d4716820b005a4ba4046849b2baa22fc1fe83ad0326031a1fec3fd080f0df4063806f011a43b424d95d5010a08d433686cf026254a2190c03f2b250bce26184bf0a8d07ae06a817f03d50aae62582ab182d07d604e88bf0c1619b410287650d460be497441ef915200da070c08503de031c114809b0e4603820f5c3f701aa101c19e81f5093602149aa837d132e0ce404682f32baa1d8c36a86d303d63014190841596c22d7c3ff8b5c86430aac59e8817167d07ae85981eb164e2c8c91183208827122c7924407810a07d445f849b07ee031c1fe837d046a0234aea86d50da6064c11485f513aa0bbc85490b30bde5e3a1fec0c7117e126c03782d5010a0df411a808d04664b44a7895d486fb0214025806f048107d6356806f010a012c06a817f018e0df433681f50263126c09896ce86fb07cc120c447011d07d604286ad009601bc355927508be118c24d82d50c160904223806f199e55ac45481f484830ff44cd82410dce1b8438e80bd06fa172406d855887fb056c0ae819b2de217221f9c0fd2f1d038604d86a30046038438643eda72a0fb464a882118bd0fb640d8819102631721b8c80110323182177c2ef16862d1c1b88b4487732fe45fb881717b90ece60f899318410dce5e08b6f17750d8624d86d30f410b9e5878b7716ea2de44da8b3683d742cc4af848c81fb25e4aba8b7e81f3067c61640d581aa021407e82ed00aa59c40f5806f018e022404d96d7006e17d407c97748373325c6a68c95100a317206ac49b00de0b5407e808505ce22fc0dc849b018e08a404d93f301aa0d8216ac7751abd06e604282e7117e59c4119808d052103f607e83b901fa06e40bd819f018d06e607e83b32ce2021402a83d507ba0fdc063808d01125b5cab5946f021217d4290803104161a840a882ef06f62d140dc8ae082a30dcc85440fd8cda021402a83ed00de22fc16a817b013a035c3c592ef05ca03f40a8967126525bc20a8c3b3117e0214336805507da0b540bd809d01ae4bbc0a892e90d46081411a844705210fb624d8d9509910efe3889124876701bc336849b077e04c41d943bf810a126c336948b00de59c41198235011a43b428b88bf063d0dee1bd8c3b18910dee1df837b06ea30fa1dfcc2906e230ba1dec3bd2d16435468190ce877b3a7c6818e9685ab01541de8233046a049c18f82d52d49049e0378126877b0154b7d820900620744082813727690ee603783b3985a031a098c3dd07b21b9a093c0d50a2e04c438a812687434dec2098e89287e3a2a1bec2f902b1036606c84e502150dde66e8c9d191e202c62d4373a15a42cc2f1810286c30154977831f00ee145c9de812685630ac45e7837718660dcc6214325890e0fca190cb6316420df45ab42ff9aa22bdc64d82ff102631ba172d5772b8e4a4a158c3e118562f3a148c3b900ee43b2144c3b7076a0cdc438424d8f4e0d8a121c3a12ce909064cd962f06c5070626a82b2827704ec5d74193adae365424d864d0daa0f5a0c3c6af23ce37520a5c04f02c2597a0a1c2f9272104ee5de8805177d018e0c880628267140c2dc40b58916215c4798c272a41021605a80c5010a02d4251809b0286365409982d30da2052c0c3803f03260c0c7cd902507da032c09d8f42832702d404d81330da2021488c814b04c602d404d81330da20b4c0a18d95010a128c6ef8fd9031204ec0e0418782664b7404290c482775fd42b28447085259c409c80790d8a08dc19c813b0b1232fa099c143010a04cc0a58241030e090c8118f9b0fbe212c4289173232e51140c9902484870214888808502865b840a5808502860904afa8851232e212c8b981871fb2064e0c980c927a909060a581330286021405a818701ae090481187df10a2465c0c9842e848301a43c581c501ae098cafa885310a220dc8cb9111032644640d097bf1e8e41c20c9c0492662132c22396710272042c03c8339046d061e0a581330286021405a8069030e408c7a183610fbe10fc42890ed232e144ca829024830f) (q (ReplayFast.packedGroup 6 0x8143aa808923b60394078cbfb17ba20145fc40e595d2039473f96d11cfa177c71140e584a24192070cbad00b1022e0dd8e6504a24112001c0850c6200ac01a82e7000500761f480e4800700748e18771010a18bc31886290c1a012c01580350cda022c06384a300d217d411c910701c21ac449483ed0ff20fe41fb918706ba1cbc1838235066e146c8e4808f05220edc372843f017a151c00180d881c31a6c1ca40d5a39219b422d869b0785022e8e791ff23ba03c4114836101c10076042802b006a19b406a801d04ea1a748838af305fe128c5d091c912c21b8a00ec0d5003a022c04680850c6200ac21f830d0c1a00d4a6386ed018e1c342fa82390a9e0bcc093818706ba146c2a384cb043e39ac85b8ae92b11087e68983a11cfe340c73e41bb849e099c72a40d5810a18bc015866d23a247fc183830501aa1a7457986e309460a7a06ac0850c5e47748e7803500561834318801d087e035418686290cda038415880c6803b00ac18680850c6200d4336802906ea531c06386ed094617d411c81bb220e00740dc821f165d06ee0dd8127a1de43e474380ef217d007603480850096023c015830d0bea1c3401a802906ea18bc31886290cda441c19d818705f246ec09a83f7003a05dc09383b686eb18c417343618c7a4252092c4c502490d6e74090f321764e3c7b6433baa8e3672186c66d08b61a6c57940298c5e012c8e891cf2d5647fc1838305027a023c014806904061a7425b42eb8bde43a2173c24b04ea441c74090f321f642ec6ec90a085c72e0c34342b18e1a0be4093422985c60ec20ddcc7d18f61ffc63c41278946470c3d3836906260a7460740d5995236746de8dc101aa370a070c3b105620382092c1250a3503c68e791dd056103868548e65213a42b484a80d5807e5ad2015d445117e038424d806f05aa0214015847d0c1619b406a83f681c346d433680850936182c01581bb01e211f403782d526c64ba42b385652b861aac09386b306ce1bb41258541259e153c9aa844719de575487686d50a06426c0c080e1045a07cc3b2852704520dec175830d1d26041c173430d8c4a1e32175c5ef020e0b9c2f38e8a85cf169c16191a12a8508a685490ad0f2642ca070c66d005611f4355849b088e575436a86b3010a1504037804b037653b48dd80e10ec9049e2b3806f05aa1594ae180f78a82031a078c49b00de0b54042802b08fa182c33680d58c8e57f431792cf0e1a031a015d445005500b613a9133090213a49c9402b8cda0214016802b01e2049c15582390bea126c2ea80f701aa050e1e78228824f4e4c1d2854081ef0aac13a81d7040a0f048e791f3073a473417340f1805a00ac07880f7010a01bc13a849b011a575487681430986049c175869f27221c348d942eb8cda1abc09881f98902031a093c08504ea1ab436a81268287021402582752266126c03782d50c160dd436a8361024f021402582752266126c03782d50cda150406382290c2207c41d89623076903de24d802d01e200ac0378143010a09d4025849b226601bc16a860b0cda111caea851106ea0bac36987c906b6341c3d440f1810a00b4015804b04ea44cc040849b077a08d41d640d5810a012c13a9133093601bc16a96f1046a182c336808d2baa43b406a851906ea1b541148099090233ac2a0842b272100aea2280850c1618bc025837d067600b413a849b0cda17d409391dd005607e411a81ed06ba0fe418683cb07a228dc34c83b70c5e126c03782d5009619b422390ed0a22570c3d484712c7603c407b9774805719b424d8127077a28dc34c86ed079e5b3c1e683d1079600b4042827506fa08e431791dd07c217d4305804b067601bc1b586b7088e023c094802a84730efc38885e72f2500ae0158ba917222e5c5c583df047100ae01583f30386222c47f8413095d0fce24392bb095d0f7e5d48ba70ffe2e921dec085005a09d402595a10777126c03782d5088e01e4b3e4127810a00b413a837d077607e40f683bd07aa46d409343d58f920d6c1d843bd810a0ef4119823509360eb21ded8010d9e031a1ddc085005a0df4305862f00960cec04282750096568424d806f05aa111cb38807921da023c28888a92816570c3e487ef06b646d423983b0875b01bc16a844700ed0e3e0d0864e83eb323c0fa8c9086fb0214016837d009601bc93a86a508be126c16a866d088e01e403b90ed0a22570c3f7832a86fb07dc04242b598b62fd415a8bb883ef0c14183804b00de49d4231849b05aa111c0fb43758cda522c35683618f9e2e22176c56b151d0aae19f861c848309041558b7d10462d6a155c825077509065ba8b7310422d6210ad1cf0f0608120f8c3d52d9d061e60281b9138a13fc15a8d4d102a31c20bccc931922201462d40d982ee0e3c8a8407780ee517418f40038996183423c848100060ef49bd90c4805b0214305849b0cda00b404c8481272609dc9c8806f30020b5406c86e90ad60e6c0bc81872b861ce42a082ed0eb6064c04491da81b300b40429393090202649c8805104ee182c24d866d01b205e42fa833b0ae618bc0c3854103261d6c3a881518112480206cc085018a60042408099272209dc24d814b06ce06ac10a80d9298e0d841fb8447093601bc16a95d500f24a1c36a83df276a054206cc49b00de0b549c886bb024e570c0f880d90986) (ReplayFast.packedGroup 6 0xdc263857501b605546618dcb27e503ee01a802b0046000c042920503a603be04680dd01a9038611c80f106ed0376044808d06761ce428784bd0a99035663c8c4b101603ea02cc0850d060162038d353087e5f5406a4059810a01f401a802b0046000c03886a1040a1a7c06e809927260eac02c84a30b8a064a02cc035010a00ac011800300fa01c43508205239e0374028809927260eac34f866d01de57ec2c5859503561a1c23a86db00b203840f180f50e7e43ba07ac3e917c620245f340e19ae62e2a02cc05903c6093c07040ef810a01f401a802b0046000c03886a1040a03749c994cd10ea0144047843f0f5602641d585f50472064c36d805901ea2eac1578bcc80b32eb402c8bae81bb021403e80350056008c00180710d4208148e7869f0cda031c04d84a3072a03740458193220e17142c381ea81bb08148e786470756441c2fa82390205035687490fb1d0243cc1928f6c80e301f401a802b0046000c042866d01ca037404d84a329160354077910701e245bca3a86e10ca60a7438f872d00e21f64169858702ea0902078d4c507ba0f6c66140ef84ea191c3e48205220e17d45b3824081ab128c04d866d010a00d401580230006473c8e085c92ac60c1406a40dd8cda021403e80e501de00d401580dd0496441c87490bb1e123a0401f810081df00d40158023000602143d59353087e4d1426592e321e643a412190fa81cb120470440dd809619b499e86af233221d423180810afe0f0a06ad4c50dc2012c2bf407d8cda00d4015802300061a6435280850c5218bc03e851f0136037203ec0350056008c00186a50d320214025807b01ca48140f680ef018e02649c9807d011a02240fd80d5024a16542a540ef83da4814025843f236a031c9c9807d011207ec092854b0b2a17d2072c085005600d401180030d321a9403d86a70d32039488390e921f61c042f182b50b2a4e4c06340e58bea08e488390e90e020ad203dc66d09461c3403d8af281ab17d411c8c4b18ee31e44109106804701fc6dc4003810a19b406a800301de0392001c0e50006021401181f901b301a4b54802987ee0aac1fc402388fa1204231808500960394001849f005619b4314862f061a1aa434d87710fe61fb4ae180232d3e00a414880690afe0fdc372838f06d20edc05e972b01b103be2f486b281cb000c07780692d52026c368808501fa1bb433680d50a8200ac01a8683220e045407886e90d6610641b4827503e605ec17780e481e3117c35181270ede1dc40784127846608d403496a9093e5bc41eb93eb0a2a1b642ec4115806a00ac00180ef010a19b406a8541220e01a424f81150d66092c07b4115806a00ac00180ef010a19b406a854101fa441c03496a9093e117c35181152a6a02f4936411580d2045404580f6822b0204a05919900d2069430e94a5063d03f601a802b0006127c042866d01aa1504356824b01de01a488380f79d020bac093865681df021433680f701ab035434d91b501dd035600180850c5218bc33680d50d5246d428f40d5810a000c0158035298e11f424f866d29162bcc3f695c32e5618a431780d50c6218341ad40f19ac614bc65440ef810a000c24f802b006a19b423a8dcb05d9037606380d58cda0264240851e8053572406a4023809608d40f680dd2de1000e0158085006a012c00180232bfa09dcafd80fd006a00ac0018085004609dcafe809907ee00a42ed81e301de0fa4070824f01e1038639f905e805300d40158003010a008c13b804b2bf619b42a095fd013211f4a63862f0c524e4c1fb80c501c216243438029180a0454127905f1dc21d1c8314115a08a3ee4778828b07de02ca014c53b0051038623e94c701de038207ed0ef220241ac85988291fa5008e01a802b022a441c001847d0cda021406381870d561c342b282d300d2026c13a83f703720e5409d85db01fa04e4278896b0a8e023428d811f0046557a07ec17501f9061e23e870d0ace18a4317869d290904ee01a802b022a441c001808504ea031c03481b9024e176c23e870d0aca159c16984a30136012c336876f239e570c09d8395030e1724104857f0ab62f643758cef26e60a741728174837300d4015910705a611f43868367024e42841f481b90b122d6c1ca84150eee185a0dccc5b06f60e548e781b8830f012c03e81e90f06143c39087550a36047c23885988277078c1f4801d18d2470c4018c6a824f1c048744115800611f40158085006a19b4359860d0c5218c431780c70e1a4b3c6548d9d2a8e4fc46b140f197ca20545f140ef88fa19b4359862f0c52531c3b792cf0b321a1c29a802881c320ec0dc8771259e1a1a001c02b010a00d43368003013212049c982770a8203142fa94c70472441c07089bb07ee0d746758bf109d60b8c1d980ef06e60aa45fc8bfb0ffe2fda077c08d00fa58ec0fd40e18006021411c866d0a8218bc13b8481298e17d4062809901c206e4242868681c3473cb5591ff2b920c1414f80e10dae083a070c0f101c204ea072d0952152399484e836101dd000e07280030a1200d401582e70109039606380690006021407283f7055617541fc83cf22c1039601a802b000619b43598479018e441c11c85f5010a01a435680e50ee2470c36c916107ba1fe438e82150772022c08a83b50c22588a072d107047217d40dc91cf042a))))) (q (q (q (ReplayFast.packedGroup 6 0x40745ff41f98bce2ffc2ae81892d3222120dbccaf1c6a01ecbd28e2482af15740c489d0810700b486240638bce00b400185f5010642a41f5815703fe0fdc0fc87b7036e4a8c62f892723f2223463087e300c6031478c41f98dee44520dbc3eb0bce15443db8c5f23f231843f183211d21055e01685f5000607e2041c02d0bea000c0fc80830fc6179c0f585f50dee020e2f38003222a15441f780831d220c84a3687df0f563df4428888b17fe10c42d48fdd030204a40b180d72c2206dc0ab838d1ba9020e2a880031bde12045f882791efa5414349891d0c1a45cc35686af285e1f3c7ee816701060e445ac41f98bce432437b81f587de1f8c0aa412592365f8a016c00300fe1c0401683ef005e04943f181fd0bea07d40fc83f702f631ac3fe96332a9a426c5cf94f903123e9a0fcc66f042a5224185831707f231aa0fac5f5000636041fb817b18d61ff4aa68b9f29f2505a0c9cd951b9d049609280c5005904961f7802d0e02178c00181250bea36041fb92c1120622340df818903223b540bec16916b5049600181ff18b60d743928bef174606240c88ed4805b1c04243821f005e031c01692c111f62404426895d024a1f8c09987df0b563952092c7012582240c44688f911e60fbc063809b005e11f424385e3000605f4742849d032607d41fb8e690b6238fc22385692ad6313423a85270a3a0494a44869505fd07d623e80030fa6111cab585030a3a562cb418e3e832705540ff8c5b0fc21f4cbca81f51c7e0d0c0c483f9079e2e8a016c701043e000c063802f00fe00b40fc802f0e024b0447d8133032500b604d802f08fa1c0424385e31cee42f46d89369093a4b0480a88fb12062134446926117fe3da47e2856902ca00b43158474843f1c0424385e3000617d45578ab107de4b040ff81fd18b623ec3f1884d214e087c3ef8e9b03325414717822904960e343a18e61047e311a114cab1155e06645fa82290af23932114cbf505d23984ae4823b047a306cab48c46843f09b473b421da306142a0fec5e303f90856337817304f252bc99541f9890e178c0fc8e6a841f55345cf41ff87ee041c62d41fd992605543fd87fd2e6a1fd48fc83eb07ca0f74623878507da2e8c0c481b306aa00bc57a88d10a5a14e448a8c8b12ce32220fcc4af0267127403a87e3090e178c47c8133207223cc1428641213616fc21e41ed807e0a9a0f5cc932e6a47e407dc0fb07d9078e04f80c6837700bcadc90d920aa42e420b828f00ea127421f89592e3d061e8fc8305003a515c355417b851a05ecb198c6b1742078a09dc0910dee124c3f18003051a09440dd813b030e157413a8f9a83d30a3409d41e3851a5d0461241bb8dee124c1d141b9851e25620d2ce5523d23912099c49d00ea1bd42f184930fc6240447c903912ba23cc32092df087a115c0994193851e413a0c3cb39180505f601f84af11f62134ad3908c82f73094b9a8c1482e3011416d80cb09a203b209dc667027647a20a0c4890dea000c14a814104c657d49b4885324ce363415f81e3103a1f4c1518c2282830504807415599265cd462d415185462cea0a0c9771ff904eeaeb86c8824f036c8ee41038e02040a092cc630822314a08ac80b17c1040e37b91228203113438b8d8928da5e7a07ec24d0c7e027423a40fb8ff61fd4182871d23fd03de6ca814081eb119c6fc40f18aae0db2077c09709f5039612c85cc80f7210403d40e190360dc2056c0ad03f903763ba835e81b711240ff40d98c5216b206ac04311e102160498c9880fb015458e407b82e20872038c6770b5d01661338624806b000c696402d9b2a4aba015c00326d500a604e871280470c6c18b829f0819000e01a802b0046000c042802d005218e49c94029806a00ac0118003005a00a43e983f6805300b401a802b0046000c04280c7013600a402c80d88053021401a802b0046000c01680c70946026c038802900f60cfc1cb4029894619b451b802880f71a84102839f032501c634c86a500f5016633686290c5e1a64352851e805b00d401580230006021403e8059093e01c404c8481272609dc36882fd16ce081406a8071018a016403884810cda127c04c84750ad600d4015802300060bf436884b1010a014403e827727262d9c1058031040a1ba4264802d01124b1a038c059093e00d401580c700d2441c8328e8104a203da02cc08500b201c406ac08d26a501c60428071272600d401580230006016490280d50b2e16540a840d5806a00ac01180030f560214038866d00fa039437680db0bea09dc02c9205011a08e406e80ef01c20352077c36107d20e9c5ee40dd810a01c411c8059011a00d4015802300061eac9c9866d00fa039437680db0bea014413b92050f9e1f241d5820b03a6037407780e182fa2fa206dd0ef22020d0487c4071810a036c971808501b600d4015807081b700d4015802300060164902807d0cda036c23e80c70136128c3868587220e162c07086a10481038601a802b0046000c3e9808b013619b4251858708fa19b43578085006a00ac01180030fa642842c780f507d21dc436b86d3142e5c949b140db806a00ac04282e7006a00ac011800300b24814063910701b6022c2fa823901e246aa06dc5f5018e01a402c8085046a012c01a802b0046000c3e487cf220e026c90280e10d3e1c3411c80f101f6) (ReplayFast.packedGroup 6 0x18dc2fb84290c02180ca29810f27a6032409d85510ba6140c28e8521187205043d685b90806323c163943b0ed25c22093c5e5090e164c47c885708f65a1c306959d2826132c37f9453047e09041348d25236235bc093907e848319f4823423f88f6504c2659687018a1114037809919d6047433e90ed1dca52cc83f423d805e419211dc269214108d67848227a9ba41920f0c5dd21e505f64c085b31b99043e37f8ee51ad635e4087907e80e3449411a807100ef00bc7404071809a505403882351d2d01c60639141224a177403b84450dfe121cade890111f2499c479820f00e2078414282bd045a4b6429482c480ef08d4892914102fa031c0269415090e17942c9890112ba1114664864100fe1bfc20780770976500472c417d818e15442ee844500fe1bfc24381e11992140c32095bd120223e493388f302fa083c14282270476094c730807f00ed08ee2228cc903c20af411692d90a46175c03b9340846b4494119c26b0dfe4504114d61f2581087e70d8215a9ba3972107d56b2ea6426a0fec06f098212f4295803683f3154433088b3002216420fbcf15092a00e483841eb8e42382a0bdce191cf60184744817b1c31049e23d941309c61114c0396873002014c04c8429024e0de20eec19127b506ee33d843c836f15442f09588830f0ebc1a440ef91460724077867125c905f624988f311ea16ecb6e8f9e82f722cc72b4179923e4cc20b5c85f0171055e12582691af642a20aac04d2826108c22d923d2501050e7498f1b092a00e483b41418e921cf461e413baa660bd4047413184fe3002093d25f00de1d7c8768365023b01bc29188a903f64b62089d6f929ba420a080c251210901de037844921da145c288849b086a01dc2798523256a4b6409896f080ef112424d843500f2504c56c846103ee04c403b40fba62651a428040838c320114041940f058e0b2c44a40838dfe099430c810e80f7407c9b48e8480c719d4a118508805b32440f5802d0ffe049c647402d81f605e200ec003003a00b403190c3223a1bdc1f7807b01060fdc0be8003223a3f5c856906f051a0d3c080407b847217d488781ff18b62fc413c8f7716e6059c1d288e90d5a18343494063805a018c04183f7020e044c37a817d005a018c2f781130dea020c083801d215a33c448092672e3a3eb403d80c51dcd044e01680630106041c1fb801d215a000c380908716b6093c3a940638bde00b400e80030bea044c37a81ff00c6044c37a85ef090207fc13c8b39192612241f78c5b040223ec558889f18360a3436090790e763eb2089c5ef22621c040ff80c50e4a3ca43bd8fec82033104b078c14805b0074001802d223a3a2c37b83ef20de01961468251051e3f2a016c01d0006040437a802d215a031c0aa82011202499c0f68112805b000c00e8101005a019410088fb109a228c3ef8e5b23d2392408e85ce80cb0074016800302021bd47388065037609d40a08efa820300bc2f790d91d4643fc380803f0fbe5b2c42988510906122c933888b1e5201d431d8251210d00b62fa85ef0006007409d81010dea031c24481ff005a080447d884d11c2055c0b180d728e253543ef8e9508aa0fe42ea814282af1bd42f781ed16e63a54714845524b607741d2841c820317bc86c8ea30e0200fc0ff96cb16e6058c080413b8006007409d86f5018e05540f68e9e82ab06ec738413b8bea436475191310e0211548f880c706ba43fc24e80752b02227c06140e184b60e0a03dc5ef030a304c10040659ce2368c86c807b1eca00ec153406382ce2dca016ce71219a5f347b2816316e50076001802d00c611f400e808321520fdc08380e10ad205a49c980e705be019409d902b0e9a3df2073c1692c9d038608390a908fa179c00180e101ce04ee3f1816a81cf3f74b9e907481c311f40018b39296203843f1813a81c3179c7ee8f7d257a50ba041c7d3288208543b78154803b020c031847d005a000c00e87e30926038407390a907ee041c0ab816b8dee31ac3fd87fd2912061a0abc47d00062ce409dc6f718d5039e3e9840b2f2a14c4073824b04ea055409d97ed0451055618583170ee20fe417f40e7af2a102c29897ed0fa611f40018b3902d60cd417f40e1805a018c041801d0fc6179c00180e701c20fdc08381571c6a1bdc0c48155041e31aa0abc02d00c6020c00e80e701c2041c12584930fc6179c001803f0146212c47997310dee05ec7d440e189261f8c23e827501c204ee72b8e470dee07a2070c4930fc6038433381f91f51039e00e87e308fa000c59c80e707ee041c0818c6a81cf124c3f1847d0bce583432c81b701c3124c3f183ff0bce02440ab813b1f51007623e85e7000637b46f78e9107de07f47ee856901c2087c12595430452214485483f7111606fc0e18181254a3df411980e70ff61ff4a4491f9060a1aaca2b81030039039e5b082e116aa0bfc62a833d01ce30d2119cc61291247e4304421f88fa000c59c816b21520fdc1338be681c3000c0fe8fdd07de37bc6f685e70fc2087c125954310a6214446c888b045242a41fb81bf038606042da92a51efa03840818b5b18b20b842938d5081c30fdc0ff80e119ba315c1c4852101ce3142114c40b295e17b210fc3ef02d642a41fb826717ba2c7c5f0859510022f920b5c47d0fa6102c0b5960d0d5a0e2c3af937883fb)) (q (ReplayFast.packedGroup 6 0x44fa03ac4432ad614449e2847900ea127404d80f308410dd6afe816906e9055e24486f9082e055ca004375a13220a47e24373850a083a1b8d4b12bf622a21b6d5f3293d0da61bf923886cf1be424485370002379a1b1c24b2e290d86856971d1dcd0a1e14a80930df200bc24483ff2ac214dc9a382871202000402f895d2d4e379c4c086150c1e56cc25a8e0286bf0fdc5a242df82d24e4c16f435dad725002153c3e9054d096612c90f686b70f9cb6f435586aa198c46286c90d8e1e442fc861e86ab1da43b586ca86a3000c89f4247869e06143b68859292e003c0068d0d048d0d3648d92fa84df09bca1643498e0a00e20ddc4a100ea144c0dd909a861f000c7544301a0fa000c83f4259805e0c3c7b8425784ae072499d954281e703cc0f7418b826600e2013c0270315095612a93b8835311fc04c8697073617cc3398cef296903be12c80ee804f05a42b481cf08fe126428985f319ea009c94794350601062e23f80990932144c2b1818b080a0d2423a924107ba1fdc0d483190c090d262f9957a86871224bb640538eea014a1a0c4cb2689080637686f5007104ce10086f502650cf637686fb00710cee376870100710c5e42b8191062e5a5ca9040f3886a03ca19bd227064503ce23c862d01e503f61b187a501f90cd67f797e71f1d0c967fe9353210903ce9bc80f2864300bc1904323890e1774b4d43218006440a18dcf0d00063c2a18bc5511ffd0c3612e845881db4ab4076430ba81e492c6e6402185d205b42168020860f01149ee42ff84e6011c0b682e919b208140188089020902ee05d961085f34b541fd82f901522c0a17cc3fb25aa2e3217ad811178d0bce3798cd7052a2554455889a85df01a40d097bf0f161e3c674406b8bc201aa176c6f30f0d0bae1e583cf24590b9e2b78d8a80d7064403594b285cb429c9248f1d059a4c42171cea30ada3922170c02f1cf904b629e812c80e700ec03942718aae09c43ef423f890e08fa169cee9051a3cb2165c26720950b1e0019104832b06547e642c581720a2c14a8e60856b00bc87942b18e16000c38442af8c1a344a155c267195a0292154c80d001109060178e8521ee09041788f70854f099c01d960a853f0a541459068834b23ec45181a4853b00bc7224115822a300a148ce9920c10a3e145829520fd09e637c8f2c84db00bc88242638df2441212dd44500ed07be21b95d903dd08ce0228232848700bc7424241895e23ec426802f1b9e01ecafc80ad214908fe245975883c31be486f41cb89aa49ea0e3c02f217506c6a3e80a482cb05940d8417b8a0605c603787ba822f53a42cf40538ee610ea01cc0530072045c86e4157887e19046644117822e03140ab91410072014c2f28f0129ba41720b5d6f10775045e0ab803900a6450437f92c111f6213408b415780a6431401cc0392295050e2f2817a8073029c797803922821794a6e908e825b00bc72a40398072448205dcccb2d4217fa01cc0a70072450478d8191025a050c0ab95fd07ee041c05d95fd020e0fdc78d816920ee0a2c59881e115f9050e8a080a7028504b68a080a71e3612540c8902d008a18640969076817706ac05d8afc825b0a2c0f2816a8257032c30c82db259203a41c081c7039604b40958351069a05c442342338c32239ca31421f8cb622e20d8d18919965bdc0d841f792ea252c007970282f70c8c67840b58516424201cd14b00a607dc86781f702f6014c01c9141016a121c37f95bd11f634942a8909704e6415c1298a2728a907e677b94dd209d02d68a0817b03ee014c01c85510dfe121c05a80c503f102d637f95bd11f200bc2a885dd090e5374042904f20b606447ff849b0cb202d20fcc3fb1dbe552c560946483ef05ec8a080a703ee565c78f41f782f6450401c81f7014e07e42a883ff090e1bfcade88fb28aa21dc85388f9088e087ca828ee910ae15440429665130a116c24d8ceb24ba3cf210fc447090e1bfcade88fb1a4a15441ff94551dba1bfcade88f90aa2121c0429665093642c20fcc02f0bba08d20fbc17b00a600e437f83fb25aa00241328bfd01522dea0bdc053218a05ec88841e1a43e0f64a2c417b814e450478a84950aa2064483892fd0516049e42c80b8807305ec01c80532282049c0f0802f1cd5078637f848704d600bcb3c90b6824f05ec8a08039014e07841ff802f1cfa385c2ee8093024e39520f0c487007e00bc0f0896882f700e48a081f7014e05ec88881f7228209acaa1803907fe029c048884b10aa49c40fc41f78072014c8a090c11cda42d4135809103ee02920fcc5512cce4b1447b41f79096599c3309050807300e474b803903f2029c0fb91410bba087a01cc1f903ee4504243803f12d217740538f1f007241ea0fcc1f70dfe450402982331cde56f447c823f1c2a07e4729423f8dfe39bcade88f911e623ec2ee84871ca6228c2a89455002e51341428447041d08ce11981f682fb05f404241f780a6450486280a703ee3a320a0c02f2205014e029914a821f397cae08f5480a74b7402940719dae53747fb405380a601c4892810f2281049e01786ff0cc253740cc8f04821f1bfc2438449260e256c265860d0bca5674017867d20c1014e0388053282a01c48929141090e17942c988f911e623ec853847b2d0e1834ace94130ebe132c062844500de014c04c86ff024e) (q (ReplayFast.packedGroup 6 0x1fc01680030d6e387405a831a811701ec06d802d0d6e022c18d407b81ba02b40168003025a0374135833d045200b400180c7025a01ec08e80dd04d60cf403f92dd09364a04325806f088a014c876804d20f2145c0b584dd03e20294429925922fe5c8430687ab2d0e2b6422f84610f524cd208ec0dd015a0472099c3372b79047609680dd25ba047481784870bca3fec4b4959d007618343138f44823b03740168003025a0cf496e95f5109a23ec960912c81bb01ec06380c500de111401690ed0a06014c03f804d0dfe037408e85eb025a04cc47d88f9214e4924479851702d630b407c81810646396c71c917f059a528a099c0c7018a04b4b6140dd8dfe01ec06380c5005a126c940864b088a000c08e812d0bd63a7c00484872582099447d88f905ca23cc06e8038825b511403d411d818e4b741d44101888a01340f581fd2b6d0376a71820e818f031c03dc0dd015a01ea06ec077018a00bc78480db8162036c063c08b005a01fc06380b589364a04325806f088a014c876804d0169036e06d83210059036e01680db09364a0432580b1011601bc222805321da01fc0268731016b026423d895b2b0a18cc0fe80dd06ca02d206dc07b0bd600bc11340b5b00e0472045c02d09364a043258445000601341bc847b018d01ee01792dd21e501c606d8782805b4b74016406384ca09a4801402d805e00b4879802f00e2031401680b5011601c40c98479010e026c03d848311ba0bf4031407b816a00b404582630bd601ea05ac02f011600b40389109015a031474240ad8dfe09ac109408b805e02b4244802d0df202d404586f90bd6399467883e71202499cb878e54816b031403840ad805e00b405686f9020212242f584af11f6213423b803d2b8221fc05a4101891217ac25788fb109a59e4135887f20cd02b6038802d020204b406280ac825b031424485eb1d061be467888fb12024924451895d081e073472a4101805a01c40eb80c500eb17ac0d28cf080e300b415a807100e901ee120834100f502b63418e4480e301c401680ad020200bc2f58ef10df233c448092672e3a3b82080c0ad091200bc37c8101013e022e04596788203122401786f92bd2240493388fb11461dec0568101026604b40c5829507ce14f415f8f4b049638440a58f988317400c7088f5a825b00bc0968e64826700bc0794101891200bc37c95e911f2215c480926711f6219485380ad0bd6031c080868320060a548c783e7260e000400682bf09960842080c489005e1be4af4890124ce23ec45180ad01e7075c38c92f5208a0a54aff40ad8bd61224079802f19a61be408093692f9a3b5c0568eb88203385c678872511f6157c76540f389121be4af488f910ae03cc03b84770002463a079c6f90e4a00bc3bd8fcc816b3d2c7fb8d63015901c62f5802d005e01c4786910929ba41a2038c02f0bd600b424480711e161be46788143052a35b447d890111f243f47e7884d10ca499c42b8dcd231e060402d8001001a028474194ab1ede112498384cb01d604a40d99283045a0b02038c02f005a02d478486f10bd656bc47d9249214e083423d8489005e35b4038857119d603ca038c5eb2b5e23ec2448d6d114600bc03881330496040492b4133a5ea4192080c71902ce03cea6e8fa6816b1bc4244802d2cf601da03ac26d005b013403f80b500ea00b489b9445005a44b40a18f1e816b0c44016c07f009a03cc2f580b5013e51140168343067659e423b95c12bd2001401e80c711f61c148538877007217d40ff810126624f5409984cb1fea40fc17d8f94816b01fc02680b501e701d49b884cb288a062c079823f04f20acc89f418b8df217ac9b884cb288a08fc25788fb214e528c451844508f2498c02680c706d2062c306935504021a7433e833302960dfa199c90124ce23ec451837f078a42b41b083330a7a3d421bfcf9d23d23eb2199c90124ce23ec4478865215a0d84199853d1ff908062c28b730f5602a4693418b888a11e4931937100de14cc28e9303250502d6a22802d03163ab48a1833b018a4b0479888f90322215c05a9520831751140168201018a1c140c58ea0840351141009445005a0d0c2f58445095e031c47d95850e0a429c26594a30bea07fc33e8b7302ce3faa1b4c4452b0a256c0379281086e45641b4437399b24564ae64311805a44d2109c0a5109a23ec2f584af089a113c1bf402d8622031c1888213288a08fc37f8677088a256c382860d00721c442fa859311f649249dd87ab0059084e18880c7288a0c4411f8677088a256cac2860d09961c1401c87112b3a41fc3d9948f04250da6291928286230314a2286ff06221134227979f1b1209ac2f5837e86231114062944506d209ac2229445018a0da433b831106e6055c83c813306910dcea228445018a0da418886ff045244c21b4ccc90c821bfc1b48e9b1cb25f741ae95ae86d3332432086ff0bd6164c48088f912ba23cc1b4865b28021b1c1b98e5a86d3164c47c88f311f6228c37f8e611d46025c330819906d2083a1bfc04d0cfe02921b4c285297105f642b817c83ef0a2c0fb917e846b17ac11a41cfa472073c1b484ef25690df696090d4839b45fcb9087450efa50040e686232b650d6e86895bd21b106e6127835a82af06e40ab42d385a60a541bdc28b21190dde753913d1f1e121cae040f38cfa) (ReplayFast.packedGroup 6 0x17940c892c12572018a05fc075015b511405640758162078c06d848b001602fc0a18075018e037439296f9095e23ec47c88a310ae47a46e681851f5903760a18295091642b4aff88af24ce228c48091e92bd241e2063c0db028601d4245800b00065f7c25788fb11460b8a03ac0bf005e122c005944500ea031c39280dd095e23ec47c88a310ae47a46e681851f4d0376a2280db0bd60ad2063d445052a02fc06d802f0916037406384ae81bb511401785eb213a57fc457846d20c101d606d802f00ea0b8205fc0db0916002c05f8047052a050c06e806f288a111c81785eb0ef657a47ce890112060f14933888d215a0f9c16091d50385037602380db005e122c005901b0ef657a47cc8901078a499c801971d1fed036e05881e30916002c14a8143001201dc0238d9301b642b41f382612bfe580445788ad24ce219442b8901231e12bc00681b501d23e2416f93e081b7002c03b80471b260024017944505324284a228295005e122c1f382612bfe580445788ad24ce219442b8901231e12bc00681b501d23db203bc14300ed02fe14e9445017d031e47d89011146499c07940bf8286392203bc077288a3a7a056c02f058e002a041c30f0017020c05694450676002c89e908b2582064439a40ad80160502041c083014e002c79540ab849e1b0a041c00b005a4372005c6ff001602aca0d884d11f64b0401780a701065dc2055c6ff005a01eca2280ab2a2e002a055c84d11f60df204ac02d1df9020e005807d8162078a031d19d2011002e005807d07fe029c041833d012a018c24392c111f602ac0568f1f0aa2515477440ad805e3c2467092c112062234480926711f649242f2807f008e57f4779889b0b623b440e782d28157002c03e8083067a018c01785e5032202ac0a194dd20ca41ec099850302e24232055c33d00c64b04481888d0bca0254afe94dd209206448ce402184e60082031c095014e3c940898f252bfa42b413480632105025619e80a725aa02ac00492c111f649248f18ee900120cf405592c111f62384a3192d5249223e447988570bca121c01783ff01260644aed9521012a154418b8199026613342de865f0a1624644ca8d9f0791025605592d5067a0024960809511f649248f1907a812b0024053833d01564b0447d88e128c6132c47c88f324921794017848725aa11fc13291b10d221eacadd81ab012a3c247968ed12e4605c2055c33d014e00247928d0b21050256016819105f1020e03e80a700163a7c70d85e5042901f6005808b00fa031404a85e5010502560168efb0156433405f8094815700b477d95fd215a09a4031905480fb031401680ab00fa1794056954b2b3a3b7a056c5e5005a1ad2055c02d21a9022e0168e72810700b43bc407d805a121c2458efa8017002c05580a7288a01f4017823480fb35fc01782911e09002e03f800b093e096c04c847f0d2e19cc03e81730ac617cc94787d080fb020c053807f00fa511437f802f013211fc34b86730cb20e6c7788cd31dc209a41f38cef0352503476587ab246901f603f94450dfe026423f86970ce6158c24f839b0be64a3c677940d0f5608f4129828b2e4201f44a54083813211fc34b8673010605cc062802f00fe51140168d9d03f2176c3e84083a88a00bc0169549212a413c03180c51ded018e37f828b018d002e04594450016018c053802f0dfe02b4afe90a501063c3414f9069018f226c03e88ac815b002c03180a7288a1bfc031802f203e3c34685906880c700b401794452179002ea22800b0156029c01795fd0de211fc2b180830be602b47788ee12e3a5c6c4578ecb2492018a056c02f0de24194850971d290222b2041c02f2bfa08ea031c169022d002e23f806302e6031404194451af6092c23f8173018a00bc37885f30b3626cc26587ab043e482469f800b1dad020e0179445005a402c0fc904f1dee176c07287ab1365018e05580a7288a00bc378865b0ac6018c2f9829901063bc476b8ccd19a23ae41f3826f043e253c4a884cb10ce224478394b502563b2a041c083052a00bc378848908fe400c69f83e70016580490481850f563e640b4859e8157511403d408ba88a00b4121802f1cd6329465380a71c2e5b44143407d90ae2284baf954080f7071c016c07d020200b400180ad01b6022c0558069018e111487685032b62014c06e833b00f601fc24381332cf20624165825106623ec203ec0ab018e1114056806902024a1c016800301b6022c04f81d701ba56c4251928100f215dc19d807b00fe0c9443f825110a2051cb3c919700721134b4494e30996426c07b8139030201f42528fea820300b400180db0116027c06e85eb067601ec08084872cf209440874101805a000c05680db011602ac0eb80dd0bd6128c063928100d2111402990ed067601ec03f804d1f160c9493095c105e209444298851089a132c0a38dad24ce222ca0995b70a2e144401c87ab0372117c230925f02d61b4c19590ae815703742f5802d0006036c19d808b013e01ec1bb80ad00d2031c222802d21da000c06d851701360404251928100f203742bb9671027213d411b83470bea02aa06ec02d0006036c19d808b00f61adc96e912f258223ec426887f060102b60f1808b80f600b4001808b018a3a9a045c02f015a022a06dd445018f00b4001802f00f6440a056c07b01b6)))) (q (q (ReplayFast.packedGroup 6 0xd3e90f963f02bd0d1e12782468687089c08e8211051625ba1a0c16704e62c8a19ed45f0285063e93b943c80830d3c020417d87ce0c6a02fc6f30cb60a5424b83e704d20bb444d9601115e22b40c8818f2492215c47a868d25e246048c7817d1302183c02f87e92532192219dc8591146394215cd2db0f150aae1f3826705560294429885124ce222c15c416391ea058a126c6b70e05087e4c7821f1b9905660b080d702b209345f6433782ce0b32199c73b10b2525a18bc31700110cc605691e9022d0cbe376921300710c36089830d037105f632d968c82c7125c0be40bb82c602ea0d4d7e5035102d6c0080b481eb11bc07a42df97e20b7a195c01f06e1035626a80d4810b125c042420b840e4d2c1054325a4ee5ee2191c8d306ad0c861f3826105750bde23f82f70eba1d8cadd431b86d6061403a83f505e90c5e8f48112843f06140a141658ad205920c3c6f3043d002e00581868623002c474430f80160cba180c00b0d090bf60058b1281ff002c07f42f1801637a2172c00b224d0b8e005912285c3002c69542d3801637aa167c00b1bad0b3600590a88597002c74842c980163a3a163c00b1b750b160058dec8583002c6f242bf801636da15ac00b1c690ace0058e568553002c749429f80163de214ec00b1bed0a460058dee851f002c6ed42878016448213cc00b205109be00590ea84db002c83942638016446a12dc00b225109660058f7a8487002c74442418016444a11fc00b222108f600591168477002c887423580163a2a114c00b218d089e00590b4842b002c86042138016430a108c00b2195083e00590c4841b002c67f420180163d320fcc00b1eed07c60058f7c83db002c7ba41e3801638920f0c00b1efd077e0058d00839f002c67d41cd801643220e3c00b22390706005912a8373002c7ec41a5801635a20ccc00b1f7906560058f3a8327002c7d4418b80163f6a0c1c00b1fb905ae0058f9a82af002c694414b80163f5a0a3c00b1fa9050e0058fc88283002c88c413380164492096c00b20d904ae005905e823b002c8284117801641ba089c00b20e1043e00590768203002c83a40f78016359a079c00b21cd03c60058f6a81d3002c80c40e5801643a206ec00b1cf5036e00590e4818f002c6de40bf80164032056c00b20490256005902c8117002c7fc40838016408a03fc00b1e8501ee0058e4680ef002c81540638016351a029c00b1cd901260058e8c805f002c657402d80163c52007c3ef00c9002e024800b0006003c754802f220a00b486f80532a862134a2288fb227e163496040538092002c001800f070e3aa2007c0490016000c00781de8093018c0248053007e00bc37c848900ee055c167962c80ef012401780bf00a5018e0f1804880a70124007802d1dfa01ec0ab90568093012406286f900a6018c244800f1e3e57a401788f91e125114792891b1dd1012637c805300c61224005800300ee01a474b85eb005e57a474088fb11f25114223849d214e23cc74f956b2bb254142818e2b2b1601242208e3a80a7014c06286f900a612240178e5d1d0251142238e9f19924b04320835c80a7003c00586f900ee011c6c9802f00fe4e4c0b4816f00a63bc4765971b1dc101fe00586f9001e000c03f94451e4a4b0447d88a3055101fe017800f1e1101de0078e1a80c7018c062808a80c70254007c07d005e003c031800b0006020c13b807729622fc40a580db00fe511489f9137216203c47f8407f801e002c00197a9018d01de041800f00c6002c00180db00ee51140298f91227e02b489b405380de111c029800b04ee0264025807f000635ecafd81ef08d200ac3178629160219449e985110e721f1c1588d2680ef002c0318277005e003c025848b00061d04bd48077095a35ecafd88fb214a3f4443b88a3097241a206dc00b00c6020c9c9802f001e000c01690bd03c2511486c80db06ea416a041c00f0105031e87b93b11fa101de017800b00060962007c0b103c600bc031804b0916002c03b80c70df2050cb16800f288a44b4af4877b0a7a060c7f4400f81ba00bc063800b00c601dc0a1962d001e1be4025848b1afe57a43bd853d1f9a0f1485040c78016018c03b827701ba00bc025848b016235ecafd82950df2050c072800f01d251140638fe881d30ffc6e28dc9032a18f2072c00b00fe000c83280272105003e33386f9052a0ffc03181d70916024c00586772ac20d9c29b88fb1202003c00088a3118a257412496a7096a0b243a5835481bb00b403d944502864352063ce3d215902fe0f69106815b122c0e0407599f22e12031c06300ea02b4016800b0dda0074001914c815b02b403ac6f900c701f403a8063017e0374245800b0006036c06384af11f623e448190a7111a03943bd80e9032254148ce80f317e21c9479e40f38016000c85840e986a2002a072c8570916002c001913103220a3c05c40dd8016000c2f585e52261036e0058003005a43442f5800b000600b48688e7721b20d6c3bd80470322240c7e2888d078a467484c40638162078c05f80750916002c0018063018e011c6c980db095e240447c890324ce215c44680dd032202e4145919d2099037600580471b26000c856837b2bfd036e00580030fa9031e03a848b0016000c7518191258223e442b82c480c702fc03a800b0006393481b80471b26) (q (ReplayFast.packedGroup 6 0x574a014c02900060064214804108f602d468f404182e2140c0208003046a0b2412195d300220e0a014c0410032011498384cb005202a418880ab284200340309407028502ae0fc80f30156052a054c1ed01b608ec25481468053006498384cb000600a4131826f12660902014c4cb015e00a4166823f03ba0502014c01908f600a4001836b06ae02a42a893312842247400880612e8e04aa057c01908f6000c67582390bea0ac41ba81fe81530d44079406f86aa03c2022c0dd080200a411a80410486154400180cb0591010696e801980fa0062014c0b109224b12010c2130162046410a83650239006600c820e8037117c05d4019800600640248287288a0084014801b00820b341f380a925aa0fec058827d06b62f7c0c283f505f10106a22829902da013c1ab835b00de0392010c02900360a64058944500420b34022818b048201041374045a88a0a64166823f008a0392010c49f04e6008492e82ff28f2117c23091c9006a0f0c36c84d88053006c058802907f615bc06b816102ba20bc027829902724dfc08280af05d61e0414392d5059a041c11e8c64815f52ac0d1856f01ae05840ae804f093e53541c980af08c20d3c26482b88053006c0b080b1105e127c0148461295606740d180d702c2013c04c81370562522cb78831f25b6089411188a7045502a613482cc80df0184248818519ce4f0c1b08859012a223c470861904ca0c1a02ac13900aa5bc48dd85d108650106020826c808b1244186403387fe4bca00cc003015203bc00c93e10066098c0c584950aba0ab4037825a8067050411f83650225006600d80b102c214fc41784cb01ea098c12081910bc200641668179233900662a885e1092a0b0417882d302c204e402780d7020a0b5c29f84e509964dfc09f83ff01c6024c2ff84ab04f203fc1368739008a07241458429290640ec137885900c200cc853888f0032141c282857d03ce034c2fd40f58282006c07a82cd03ba08fa07ac1610272013c06b80990bfe53ec10c967106fa0d5a077c0a9048608d42a8849505920ffc065d5a50322125442c892b28be26fc0bd80dc81531c2c058801b09e205940248139019610fc22381b9007252c4125847f02de03bc13783ef015103be08482d70496339c42c885b11aa23b42d1864101ea16843d58329059a041c1c440cb82de04e4278810929621ec40f983390f865c44b0280f48037000c00d40ab819606140a2401b841e02ac00d850d01c902ae00d804901560a1c14f801b01de063406d80e909aa08cc095418d81de0d5c26a92d524b6237c4728857232e4cfca1e810e81df03bc0728047031a0b341f3811304d201842488661267e1cdc11f8859045a1ef492488a311aa1a3ca2583890c1a4a220c6c061092206340d490310372155c11f41a980c2124409697e703250636023856f0226059c1398253231a08fc1a584d502ba0d0401880df01f503be07780db01e60d9409540ef808e01842488375031a094c11780ef07ce09cc166418d825a045c26a942081df01842488253267e0dc40fb8859045a18344518207038a512a055c04901de09bc03080ab04f206341bb86590cca09b20c6c26303224eb442e888b2d22096a055c49105a657f416680ab06ee06a432c826d068e062a055d5fd059a0f9c2488263031a55f401c86ed015609b2077c04901de03c41aa849103be57f4166826907ce07541bb81a90cb20804123819483ab12440fc83750d860802077c04901de075419582cc81df0b540778047059a09a413e80b12bf64f840d582f881df0dac0b980ee85ab57f416682d5065703941bb86590ac6127c13485f3251e06a40898491048e06e216ad5fd01620ac41fb810705aa4f840d58375173d0b560b4837516b5075623f8099093e158c2f983770b360e6c9478673178503be07780e902560dd468540ef81de0d6c9f080cb028a102422b81170cca02b2077c06108fe0ffc1a88191275a216442e80ef11165a42054c0b106ea4b1407986c3025501e6b68934e80df0644b48401b841e006c04f8b6a8037006c107849b00de0b5421382fd088e5114214817100f2144428b81d5059209641318099008e0dfc054824083ab05c428b8511088e10a4a22842705fa0de403c806f008e126c16a81d509360e0411f41d5a36a02a623f81d5006e0cac8ef80a906da09f21bcd2d506f20aca1c1c49501260acc1218661032251aa00dc07d0936006c2239445070208a408e836504250e061be825904c60dfeb3292fa86fb044c1b2814080370a7c24d84472baa511400d82c904da090413195fd05160b3494583e7031648e40b486dd07ee2cc200dd44506fa08fc02481412bfa0dd41458253092a064400d82cc86fb05c4281849b088e5754a22806f00960acc08b812d092a0dd4afe82cd04d20f9c1be8193130e4afcbd788ad24d50df691c81690d9a0fdc5ad437b8dda07da1bcc23506ea12540fb4377813211fc34b43758dda1bf401c423d8f6a1ef411e437184a657b212fc66104be49ba077c09501de043a1b4c09d0ad211d21b3c867275d0bae02780d705d6058496943658516064424a855101724bf442c4361af76247c218435d856a0acc330833286af09041ab80da86b7050c0c9859d02d50d5e096859d01050d3e2b79411006a08841a7435580fe16741004351859a33ac08b859d0159) (ReplayFast.packedGroup 6 0x1dc0808619065e07da00dc015092a16940118677059a006c19783e704d21b0c080401b859a00541f3802080334b7400c801b0421008613480150de6302c0b188ac803752cc14a801a802b1cc40108001009e08fc023802303ae3604166801505be039c17b824b00a207c41f382db06bd01460588d8100460a8c18083f7020e0bd200acd81002a0b32023c173059a05a400ac02300a200540c1866704aa19940c88046802b0054028c0b100460a8c0808301032609840be404f809e098c0c8826d00460b9401081d701fe4ee2027c02305ca09b43338021288a199413740218046002401082e504da01f41648001048257f416680a910be499c126971c80431cc40108033800208fa010c05104ee57ec0dc805104ee57f416695fb02260056058802305460f9c145801480371bdc42e892d10be257424b87e30bce0644bd192de802b093c18d4011864a50f2006c65b015d00063988099052a003402784970022035c0b08001002a15bca5580b702ba060405c88592492335c1668061021a0ba41c9808b24ae0c2c08e40158002004400680b101660b340108015003633aa010c011001a000405982cd013200cc08b81211aae0082019c0010aa2021200ac0ad06ca022a000c011001a00040b080d701320a5424b8093002a098c13680a10272199c430927d006608a200ac011001a00040b0809917e24e4c16680c7002a01ac08b4015859a058406b804f04aa06040ac830502724dda008c0110002005400880b100460a8c04c8295001a098c08b93e103562fc4166824f00e9004600680b3059a0264379865b002a0a5424b80110296064c0fb860d288a0bfc1ad40158132125c2a894b310b2005405a818b2982064a05ac023002a169404c94b310ba24b424b8197016a0d2200ac099001a2fc403582cc801b005433b8099001a0b3403583e70162008c15182950002045c12783f705e9031e04c806b000202b205dc0f70645005600682cd002a252c42b80a901670bcc04c40158132335c035800104c500360638099052a008c0588001001a059c1518725065e0052006c0c70002026414a836b092e0c449f08dcd10b221748538877114624b406581cf041a06540fc917110fa17844df8013001a03440679507016616f419683e30fca02ec435812e8177373442d8859052a125c46691af11820d4c28586450cce510c05d82b7042d032e063800127c20c4404c931b0316052ca8281990d0605ac8f48192818f0264379865b0cee0a5424b80110372008c05880c6810b099404c8677004602144a593fb0691031e0b3870502a100563828b3a8023036c0088015278502de145856f29564f8c0c0834b067602e2030c11300c22164a22943901c9018614b80010cb61cc4451806127ca15bc02794ab27c6035c0b081a305a20d2c1248245038a097422082cd29f65b5403192da80c30a7c000806105e60b32030c00104a61cc405881670002492414b88a327ca01844708023016e09cc1518b18816f02fc96a925a80c3256c30691810496097419b925680030a1c0008112808f02ac0a1400181961cc404c94450002011c42c898f01c9011e13b9393008e199c14b84970162008c15188a311c2018411383ff01b6050c3928161059a03c412784d524b624ec5e5860d038a082a030c0610802228c0238667092e02dc1e280d2816f01849c98277008e0a5c24b80b100460a8c166824f0b060f9c49d873705ea07141168203040e1d84b0981b90a7e2ae2000d44501320a5c24b8731018e216405b898f0172087c000800d044e03a40c0856f0e4a47a4a5482cd114a03c443381ca81b7061439d812681a70ccc0dc40cb8132511434180e528722164063c8a3062d02ee14b8667283250e205ac5512a2102be37792de815751140a540a980460b9414a80a1a90645e4bbe82628133008c171401980320732037c00305c501760528853051a1bcc92c9267106e460415e893b0c1a501202dc16b01d2015e2ab857a808b064c009893a800b0a34ae880051a39010643d94a2806b0f9c02c802905761afc6a4402985761ae4161402380fa00a4a2280e5004600642248029288a01140208019300e01842488057006a17f4bf3815680af0b84bf381de806b000c24880610032601c19a958509e6138c04c802908f60e6c4ad849f08724cd495a860108ea00d42a7828500c2124405b8859080215dca2a81a900dd010603084910802008c00180570089008e01494450032008c17e80dd018e11ec020402389221cc4014801908f611244ad860d004622fc0204023800602c4169802306f6069202bc35d05910106224804d013a1a2c20f839b284900a60a0805d0052015c020801925ba000c0c58241064e02ac137404180324b740c880e3081e016c2f084e7015602a44258885123a02840de81bf0b6e000419687b9008102a642b89870679016e0a389871096545a02bc01900ba13d456c8449027200a402b80d70242042c16682a52376016c9d68859109a57e202ec029008a050400180ab00ba09644e4826e80bb02a402e40ab8032013422484e70996107c22d901102e1017627385e10aa2064424a80f1058e0afc01d92610d7a135c26795931096004402e87ad11e634844df865d043902a60c8809f000601840d886bd061d011600c92dd047d00a600c802909ea4c1c024404185b2))) (q (ReplayFast.packedGroup 6 0x3c42bd820080a3083c35b80070996013c021c0430aae1f7c4b684f9007b213c0da8366806703140244025806e130407d401d85ae5aca00bc1a70185003e33b837480030004796400b8016005401e80078226001c0058015001e0734053847d002e0074be582cc803b001c00b80150016003c0e680a7009e0944aa1884b22e6214c41b803f038201a4023818305ba08c40f8828500360a9a00bc015001e002c0e680a703820ac400e400f8266013c37b800e802701949a886f70129001e01c8049000e4d441714007847e005401c800b000a0b340198017009e09440038025014e00fc43f88531096213c41b891b10ce24ec1988013038a012c17d827500a207e2012c2510cce025c109887f0aa2124c429884b112e20dc0124007809e094400580150342572c2b780a510a6213c41b886729b60d2c0af820f04a224ec0e28013000e0c5c00a80a7003e094413a829f00a31354076922a809f00e40244017807201240198667001600e400282cd047e005404b8251009e0c4443f88531096213c4288855106e45cc43391970af624ec00b81c526c2052c10980ad01e60354053844703f209d41b98cc8809f5114005887f10aa016c027822700ae0662027c015014e094443f8853106e24ec0e29267051a00e413a804f02ee2c8c26a829e809f005405382750d9e511448482e90272181cb9595cd0c1a08b441982bb087e551c1f0805507aa570a019c00b00720014166823f002a073403b82cb10fe029c02582511096213c428917310ce465c027818301aa07c417481390c0e042c30680c910664f54019404f802a002c0e68039059608fc17d81f1118e5414019c43f038e56340ed4005802a08fc034836b049e001414882c5039a01dc16583e710fe00fc429884b10a220dc8b9888b232e011c0c18033038e17840db95050386467426981f1025204440c0878b01ae06bc0e992850d121702019c2cb058a0a4411f801500d212840d0823105de0b9ca1b81f102fe0f4c4cd96f1118e341407e843f00661d9a023c01501c23474b968181050a33a40e34005847e011c00281410926114c0cc812505690016127823f288a013c00281b8809f03740a482b4808f0dac11f801500d2011c0a084a1034208c42b782e707a655a44cd80fd0896088426d85d900661e2c292817f0ece5f12023c28d0cce093c04b801500d21784023804b009e014c43f884b0556599c22380e4809f124c2a8828d0cce005403483ff069a246c81d884b038a21fc3c581e2808f01ec09280be807b000c053820e8073031400a400b802a031400592dd047e01249a2828712ca04ca016d6f1010217c410240278bc2098a011c60d00320a1c024811310fe09ac4dc401985960b94080887f252a00b2005d2dd002a0134034809b0032002c9838ad90892183420f950308b6118401180bd0dd61b9c30094110dda371c01b823f180e18340138279011601ec052802da2da45fa013cc0704fe012406481812c4a00f4051885324b20a1c306869123c61ef40c982cd024205340a982888047301c0118009007a028c01388528047301c011807a804f20dc013826d23d20b92013d25923020794080402385960b24159898d2301002e00c804d15b21124a81800b011207ac01185c7245d008e02684492a06008c96e85f50a8a15340aa851a8017005400c87710892021c026841f017a4c1ca81827f08be2b641ee802325ba01a44be91bb281604f4438800b035a009c2fa854307ba1fec1dd8122804f301c13f83dd247a5314576806d029e00c4166817f078d002e1ee80150342171c2e591ed02ee150c576800a803300540268069004e4c1c56c84490c1a107ca81845b018600b44ab8019043625f401987e105c61c0c07280090226123c0f4403388be116c921958e8033005422d80690186301c13f845f2e820a841ed958f0bb2149c294870712fa08b4019801917ce2bac0d98b8e806702541548a75021d0066603827f1a72301c13f8115003100b600a8069009a4b740138449083e116c06193072a06301c13f803306261c1444f87fb005900ce00a8069009a4b740138449083e116c06193072a06301c13f974105420f6c382802d807217d411c8bfb17ba203c5fa402795b20054062800304fe301c224801500d201340138087011e00540349161053630b4001940b0e361c9c31b4027802a01a48b0829b00064b74044808d26b20ac40138039003617d411c8bf4804f1524026841f08c2108c00a84a300d215344ab85c315e5008e0118319061200540348135046e25f2011c015010e01a404d8449026a25f401180710a91008e08d811f063a0c54184804d084607ec2194021a6a2044a00dc10300061bf41434019980e04c200ac0010059003635b85a50bce07d2000c0330e62006400680010ac617cc00a82cd02e657f485180bf04ca51141a14019801a026400092dd002a51141768226801b02640008015004602c40068019059a57f42cd84cb030e03a41818026801b026400680190599003600a80990de600042f9847f02e626cc4c787ab10b249241b18d7a80030004011800d038d006602f8014801b000400a92dd0426003402f90ac801b000496e8213002a57f40568d57022d0006000823f0e62005400c80b10322006cafe80210602373442f895d001a0c2c04a4021802a12542d280230cee) (q (ReplayFast.packedGroup 6 0x4b74001823f00160124265800505220b4c135800f053900160248003002a0004053820f25ba08fc00584f50892012c2658005059a004c00680a5036e214c427883710ce008c931845f0022098c0e3811703f201743be803b0039004602586cf00d2068411894370542112c01682211b3208241c9815a801b001416680150002029c10792dd000608fc00584490996067c1ac801f08b6119c250926302b6183400c87050692004400d8b55001a098a00fc015009200040098003014e083c96e823f0016112426581b7003e008c931401f802a01a40cf80c307b6000c053820f25ba08fc005845f2fa2098c003c96506910006024804b002a000c00584cb013601a400282cd0d0609d4107801f047e00a400396d50002009422d845f00620744689860d0056067c394402b8d9e01a401682a10336030a003c0490d06007c11f820f0016132c3ef8851232e4cc40039445015608e413840078d06012400f823f0052001c00282cd04ea1a0c10780030016132c689860d0102195406c80150d9e139427b87390f920ac43564029841e002c26580290029007e341820f0092002c2658015003e00a66ca95472d15007e00282cd001613bc2708683041e005436784cb055e4ffa007c18f27f5000e00a8033001e005400180a7041e002c27a829e801f005400180a7041e4b7411f800b24c2213c4338851232e003c01d84cb03724ebca5181b50689003e00580150006029c10792dd24c221448cb885324ce132c00f800f04824cc4131400f802a003c135800b0996000c053820f25ba498442891970056213c433885324ce00ec04f8005059a00bc12f92e10f561834014402f825a4cc408b402b859e4cc41474029802a000c053820f0892498c230806901f2002c27a804d0e56128c265809b005225f4094940b01d6032401b82b1114d00a600a806901f2000c39580a7041e0134005822d057a0b0c14283e11986066cb78827f0276053a00fc01500d203e400180a7041e1cac251856f034208c4009926d050a0a6ca05897d045a0aec1f78132802f00ec00584cb0026028c429884f106e219c9d780eb008a060a009c26b2ecd001600f80150016001401a80130072012c00a86cf0056005c21f9353041e00a4017843f08fa000c00a809b00d2002cb68849d03fa07bca5683688053004c08983e70052019437b81328053002c00a8003002e13bc270843f26a6083c3ef884b22e6214c41b803f08fa1b3c148804726f2060c1b4849d03b5005e00b800b008600a200bc039002d010e01c800b099648dc0244035814e00a2009c015018a022c1f3800b002600a6276820e802701ec00a80a70006004c03b4005800a002c27a8015003e03140278014800b00540628005002f099c12782b2800b0054062804906d60054062817f003e00a400b800506d60f9c1fb8b1e800b005406280050d060dac1404005802a031400584cb003e083c0538003047e00140db8116802f005406280a510a6499c1f3836b02fe007c01480430096002c265801500d22c7c1b78035002e081421f841b246e083a021c015018a007c014836b0086013e10780a7000600140894043818a1a0c14040298016132c00a809b06d601fc031830301060f9c062817f00f6099c94681b710a602b493384a10052013422484e3002e2c7c0668282802f12840348035011e1f1400b92a6806b1284116833f0576010c1f84029802a083c0538003000a022a00fc01f005200ae278800a805322fc00a80c5002a007c96e820f014e002c27784e1006a00ac014403580064de414881a526a200ba014c00b0052165c1b58175002a098496e820f014e11f400181d70c86132c1b480c104f61acc5e2860d1a260b2c14682b280530dac0eb827b005100ae16d829e8053005413092dd041e029c1b581d70016190c27784e109962c6c16d81df03c64de468b860d0055007e11f81d706d6007c014804f013e09ea014c015018a012400a800b09ea083c053826100d2132c68b92370c1a186c309843f237608b4028955510a62364933885500ce02441ff83e7006a0c8402c935100520a4c35f86ed11ee1ab42a985550f5602ec1c24051802a002c27a820f00de029a021c285002d007e00584cb002a075c1b580c504c205fc00f955510a2465c27e86430086083c028828316360b6c0f040518016132c284860d00e60a7a021c01f0016132caaa8853106e0dac0bf801504c2075c0538d17000609ec1b581d70016190c58d82db03b207c449d8200803f0dac0bf82610016075c0f183e705b6007c58d836f163d007e1b5827a80030054062820f053e135400f80012d020502000c20f00020a7c00f8235069a0aca00fc20f000e0a7c2bb809d094215bc0d084750376010c00f884b11be498403c401f9142007c9308048803f083c0538113109e238c0d081bb00f215dc0d086590ade002c674828504ae01440af8009003e00c406f827501f50146142834b04a20912021c1a109420b9c07e83d319d1000614f820f00a2010c0008053018a0b2a029c1db118d014610784d500a20004062944505965a040e34051841e010e00180a70029001e1078007002a0a7c26a81b9014e000c06280430595001e0dc86b7041e005400384cb018a01442f093310312249ca8488550fbe078a028c015041e03142ab805103c607e43ef944510aa) (ReplayFast.packedGroup 3 0x540628003000201241718021001100060248001000a00340058015014e083c27a800325ba08fc18880070016132c12c802709f100360028049002a0004053820f25ba08fc00584f50996003412c818b00764984425884f10a245cc43391970081003600a8001014e083c00292dd000608fc00584f50092132c00681f1030609ac01d9261068a00f41cc400d802a0124000800b014e083c27a92dd047e0014a22826b0de6029442a800d032a080402b80f0801b000c00a80a7041e4b7411f80a510a6499c224804b0016132c034803b002e49ac1cc81b8800b005400080a7041e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39305 : (runProg 6 (evenMask 217) (s39305,get4 s39305 0) p39305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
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
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6243 := (m.poolC false [12, 20] [58] 0 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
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
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h24 h38 h52 h68 h72 h80 h85 h88 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3266,(R Z7498 u85 85),(R u1 Z3 1)⟩,⟨Z929,Z4280,Z929,Z929⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5503,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2516 121),(R Z6672 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u68 Z175 68),Z3463,(R (R Z7622 u85 85) u128 128),(R u68 Z175 68)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4564,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u101 Z1941 101),Z5782,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2764,(R (R Z7005 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z501,Z3694,(R Z7790 u128 128),Z501⟩,⟨(R u27 Z1377 27),(R Z5066 u14 14),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2168,(R Z6204 u104 104),Z2168,Z2168⟩,⟨(R u24 Z2879 24),(R Z7136 u128 128),(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨(R Z1521 u14 14),(R Z5191 u14 14),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z6446 u85 85) u128 128),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u108 Z3094 108),Z7278,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3282,(R Z7538 u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z4344,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1761,Z5571,Z1761,Z1761⟩,⟨(R Z2564 u52 52),Z6906,(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3517,(R (R Z7701 u52 52) u116 116),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4624,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),Z5872,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2794,Z7028,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z555 91),Z3745,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u91 Z555 91)⟩,⟨Z1394,(R Z5092 u14 14),Z1394,Z1394⟩,⟨(R u108 Z2252 108),Z6254,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2933 121),Z7160,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z765,Z4064,Z765,Z765⟩,⟨Z1540,Z5276,Z1540,Z1540⟩,⟨Z2380,Z6550,Z2380,Z2380⟩,⟨(R u121 Z3143 121),Z7317,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3340,(R Z7565 u128 128),(R u1 Z43 1)⟩,⟨Z1063,Z4420,Z1063,Z1063⟩,⟨Z1819,Z5659,Z1819,Z1819⟩,⟨Z2594,(R Z6931 u128 128),Z2594,Z2594⟩⟩,⟨⟨(R u72 Z336 72),Z3572,(R Z7742 u104 104),(R u72 Z336 72)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z4679,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u121 Z2100 121),Z6103,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2821,Z7051,Z2821,Z2821⟩⟩,⟨⟨Z634,Z3784,(R (R (R Z7845 u52 52) u116 116) u128 128),Z634⟩,⟨(R u91 Z1426 91),(R Z5114 u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2269 108),Z6366,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2949 57),Z7204,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4144 u14 14),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u27 Z1564 27),Z5415,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2408,Z6580,Z2408,Z2408⟩,⟨Z3181,(R (R Z7358 u52 52) u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,(R Z7599 u85 85),(R u1 Z101 1)⟩,⟨(R u24 Z1106 24),Z4508,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u101 Z1892 101),Z5737,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2710 37),(R Z6969 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨Z455,Z3633,(R (R (R Z7765 u52 52) u116 116) u128 128),Z455⟩,⟨Z1331,(R Z4908 u14 14),Z1331,Z1331⟩,⟨(R u108 Z2144 108),(R (R Z6156 u52 52) u116 116),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2853,(R Z7098 u85 85),Z2853,Z2853⟩⟩,⟨⟨Z702,Z3830,Z702,Z702⟩,⟨(R Z1494 u85 85),(R Z5147 u14 14),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2296 37),(R Z6414 u85 85),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2981 121),Z7248,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z901,Z4196,Z901,Z901⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u16 Z2439 16),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3211,Z7383,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3270,Z7520,(R u1 Z7 1)⟩,⟨Z933,Z4300,Z933,Z933⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5508,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2532 121),(R Z6686 u128 128),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 (R u68 Z184 68) 72),Z3471,(R (R Z7626 u85 85) u128 128),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u24 Z1150 24),Z4580,(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨(R u37 Z1961 37),Z5798,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2774 u38 38),(R Z7010 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z508,Z3707,Z7794,Z508⟩,⟨(R u91 Z1381 91),(R Z5074 u14 14),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2193 u44 44),(R (R Z6220 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R Z7141 u52 52) u116 116),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u16 Z728 16),Z3876,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R Z1526 u14 14),Z5214,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2359,Z6497,Z2359,Z2359⟩,⟨(R u57 Z3110 57),(R (R Z7283 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3289,(R Z7543 u104 104),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z4356,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1773,Z5591,Z1773,Z1773⟩,⟨Z2574,Z6912,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z287 72),Z3525,(R (R (R Z7708 u52 52) u104 104) u116 116),(R u72 Z287 72)⟩,⟨(R u24 Z1202 24),Z4644,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2032 u38 38),Z6068,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2798,(R (R Z7032 u52 52) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z565,Z3750,(R (R Z7816 u104 104) u128 128),Z565⟩,⟨(R u27 Z1398 27),(R Z5099 u14 14),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2256 108),(R Z6262 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2937 121),Z7165,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4100,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1544,Z5297,Z1544,Z1544⟩,⟨Z2386,(R (R Z6555 u52 52) u116 116),Z2386,Z2386⟩,⟨Z3155,(R (R Z7324 u85 85) u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3349,(R (R (R Z7584 u52 52) u85 85) u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1068,Z4436,Z1068,Z1068⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5691,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R Z2618 u52 52),Z6954,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z406,Z3578,(R Z7746 u104 104),Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4692,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,Z6126,Z2112,Z2112⟩,⟨Z2830,Z7058,Z2830,Z2830⟩⟩,⟨⟨(R Z643 u14 14),Z3791,(R (R Z7849 u52 52) u116 116),(R Z643 u14 14)⟩,⟨(R u91 Z1430 91),(R Z5127 u14 14),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2273 108),Z6378,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2953 57),Z7212,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4160 u14 14),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1571 27),Z5421,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2424,(R (R Z6587 u52 52) u116 116),Z2424,Z2424⟩,⟨Z3193,(R Z7362 u104 104),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3417,(R Z7603 u85 85),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1110 24),Z4524,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1896 101),Z5748,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2719 37),Z6990,(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R Z480 u14 14),Z3641,(R (R (R Z7772 u52 52) u104 104) u116 116),(R Z480 u14 14)⟩,⟨Z1350,Z4952,Z1350,Z1350⟩,⟨Z2150,Z6170,Z2150,Z2150⟩,⟨Z2857,(R (R (R Z7103 u52 52) u85 85) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z706,Z3839,Z706,Z706⟩,⟨(R Z1499 u85 85),(R Z5159 u14 14),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2311 101),(R (R Z6420 u85 85) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7255,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z910,Z4220,Z910,Z910⟩,⟨(R u24 Z1621 24),Z5466,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2449,(R Z6619 u104 104),Z2449,Z2449⟩,⟨Z3234,(R (R Z7388 u52 52) u116 116),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3274,(R (R Z7527 u52 52) u116 116),(R u1 Z11 1)⟩,⟨(R u27 Z941 27),Z4316,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,Z5535,Z1726,Z1726⟩,⟨Z2548,(R (R (R Z6698 u52 52) u116 116) u128 128),Z2548,Z2548⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3491,(R Z7630 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u24 Z1155 24),Z4588,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u37 Z1971 37),Z5848,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2779 u38 38),(R Z7014 u104 104),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u27 Z518 27),Z3716,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),(R Z5082 u14 14),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2198 108),(R Z6232 u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2918 57),(R Z7146 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z733 16),Z3882,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1530,Z5228,Z1530,Z1530⟩,⟨Z2369,(R (R Z6517 u52 52) u116 116),Z2369,Z2369⟩,⟨(R u57 Z3117 57),(R (R Z7288 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3321,(R (R Z7553 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4372,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1788,Z5604,Z1788,Z1788⟩,⟨Z2586,(R Z6916 u128 128),Z2586,Z2586⟩⟩,⟨⟨Z300,Z3550,(R (R Z7728 u52 52) u116 116),Z300⟩,⟨(R u24 Z1208 24),Z4659,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6080,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2803,Z7037,Z2803,Z2803⟩⟩,⟨⟨(R u68 Z593 68),Z3757,Z7835,(R u68 Z593 68)⟩,⟨(R u27 Z1402 27),(R Z5104 u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2261 108),(R (R Z6277 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2941 121),Z7170,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4120,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1548,Z5369,Z1548,Z1548⟩,⟨Z2394,Z6564,Z2394,Z2394⟩,⟨Z3168,(R Z7329 u85 85),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,(R (R Z7589 u85 85) u104 104),(R u65 Z67 65)⟩,⟨(R u24 Z1098 24),Z4460,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u37 Z1881 37),Z5718,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2642 u116 116),(R Z6960 u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3593,Z7757,(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4708,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2126,Z6135,Z2126,Z2126⟩,⟨Z2836,(R (R Z7064 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨Z648,Z3814,Z648,Z648⟩,⟨Z1457,(R Z5135 u14 14),Z1457,Z1457⟩,⟨(R u37 Z2278 37),(R (R Z6387 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R Z7222 u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4172 u14 14),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1586 91),Z5432,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2430,(R Z6598 u128 128),Z2430,Z2430⟩,⟨Z3203,Z7368,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3437,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R u65 Z125 65)⟩,⟨Z1115,Z4536,Z1115,Z1115⟩,⟨(R u101 Z1902 101),Z5752,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2734 101),Z6996,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z486,Z3663,Z7782,Z486⟩,⟨Z1355,Z5008,Z1355,Z1355⟩,⟨(R u108 Z2156 108),(R Z6182 u85 85),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2862,Z7119,Z2862,Z2862⟩⟩,⟨⟨Z716,Z3858,Z716,Z716⟩,⟨Z1504,(R Z5171 u14 14),Z1504,Z1504⟩,⟨(R u101 Z2320 101),(R Z6429 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7263,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z918,Z4248,Z918,Z918⟩,⟨(R (R Z1653 u80 80) u88 88),Z5487,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2456 u44 44),(R (R Z6625 u104 104) u128 128),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3253,(R (R Z7393 u52 52) u116 116),Z3253,Z3253⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3278,(R Z7531 u104 104),(R u1 Z18 1)⟩,⟨(R u91 Z964 91),Z4328,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),Z5550,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2560,(R Z6893 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3508,Z7695,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1174,Z4608,Z1174,Z1174⟩,⟨(R u101 Z1995 101),Z5852,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2790,Z7024,Z2790,Z2790⟩⟩,⟨⟨(R u91 Z544 91),Z3722,(R (R (R Z7808 u52 52) u104 104) u116 116),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R Z5088 u14 14),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2211,(R Z6243 u85 85),Z2211,Z2211⟩,⟨(R u57 Z2929 57),(R Z7150 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z750,Z3888,Z750,Z750⟩,⟨Z1535,Z5258,Z1535,Z1535⟩,⟨Z2376,Z6534,Z2376,Z2376⟩,⟨(R u121 Z3136 121),Z7311,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z35,Z3327,(R (R Z7561 u52 52) u116 116),Z35⟩,⟨Z1044,Z4400,Z1044,Z1044⟩,⟨Z1814,Z5634,Z1814,Z1814⟩,⟨(R Z2590 u116 116),Z6927,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3566,Z7736,(R Z324 u8 8)⟩,⟨(R u24 Z1219 24),Z4666,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u57 Z2076 57),(R (R Z6088 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2810,Z7044,Z2810,Z2810⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z3775,(R (R (R Z7839 u52 52) u116 116) u128 128),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u91 Z1422 91),(R Z5109 u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2265 108),(R Z6350 u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2945 121),Z7178,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4134 u14 14),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1552,Z5399,Z1552,Z1552⟩,⟨Z2403,(R Z6570 u104 104),Z2403,Z2403⟩,⟨Z3175,Z7344,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,(R Z7594 u85 85),(R u65 Z71 65)⟩,⟨Z1102,Z4480,Z1102,Z1102⟩,⟨(R (R u37 Z1888 37) u38 38),Z5728,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2700,(R Z6965 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3603,Z7761,(R u65 Z441 65)⟩,⟨Z1319,Z4722,Z1319,Z1319⟩,⟨Z2137,Z6146,Z2137,Z2137⟩,⟨Z2841,(R Z7087 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z666,Z3820,Z666,Z666⟩,⟨Z1476,(R Z5141 u14 14),Z1476,Z1476⟩,⟨(R u37 Z2287 37),(R Z6406 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2977 121),Z7238,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z892,(R Z4182 u14 14),Z892,Z892⟩,⟨(R u91 Z1596 91),Z5452,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2434,(R Z6609 u104 104),Z2434,Z2434⟩,⟨(R Z3207 u128 128),(R (R (R Z7373 u52 52) u104 104) u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3445,(R Z7618 u85 85),(R u65 Z130 65)⟩,⟨Z1141,Z4546,Z1141,Z1141⟩,⟨(R u101 Z1937 101),Z5771,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2754,(R Z7000 u128 128),Z2754,Z2754⟩⟩,⟨⟨Z495,Z3689,(R Z7786 u128 128),Z495⟩,⟨(R u27 Z1362 27),(R Z5059 u14 14),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2160,Z6198,Z2160,Z2160⟩,⟨(R u24 Z2869 24),(R Z7129 u104 104),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R Z720 u80 80),Z3862,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1511,(R Z5177 u14 14),Z1511,Z1511⟩,⟨Z2335,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2335,Z2335⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R (R Z7268 u52 52) u104 104) u116 116),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z924,Z4264,Z924,Z924⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5492,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2490 57),(R (R Z6657 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3260 u128 128),(R (R Z7493 u85 85) u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3267,Z7513,(R u1 Z4 1)⟩,⟨Z930,Z4288,Z930,Z930⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5505,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2523 121),(R (R Z6673 u52 52) u116 116),(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u72 (R u68 Z178 68) 72),Z3464,(R (R (R Z7623 u52 52) u85 85) u116 116),(R u72 (R u68 Z178 68) 72)⟩,⟨(R Z1147 u88 88),Z4568,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1958,Z5785,Z1958,Z1958⟩,⟨Z2766,Z7006,Z2766,Z2766⟩⟩,⟨⟨Z504,Z3696,(R (R Z7791 u52 52) u116 116),Z504⟩,⟨(R u91 Z1378 91),(R Z5067 u14 14),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2170,Z6210,Z2170,Z2170⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z7137 u104 104),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨(R u16 Z725 16),Z3873,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1522,(R Z5192 u14 14),Z1522,Z1522⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z6448 u85 85) u128 128),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7279 u52 52) u116 116),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3283,(R Z7540 u104 104),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),Z4348,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1762,Z5582,Z1762,Z1762⟩,⟨(R Z2565 u52 52),Z6908,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3519,Z7702,(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4628,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2000 101),Z5943,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2795,Z7029,Z2795,Z2795⟩⟩,⟨⟨(R u91 Z557 91),Z3746,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u91 Z557 91)⟩,⟨(R u27 Z1395 27),(R Z5093 u14 14),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2253 108),Z6257,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2934 121),(R Z7162 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z766,Z4080,Z766,Z766⟩,⟨Z1541,Z5294,Z1541,Z1541⟩,⟨Z2381,Z6552,Z2381,Z2381⟩,⟨(R u121 Z3144 121),(R Z7321 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,(R Z7578 u85 85),(R u1 Z44 1)⟩,⟨Z1065,Z4424,Z1065,Z1065⟩,⟨(R u108 Z1846 108),Z5661,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2606,(R Z6946 u85 85),Z2606,Z2606⟩⟩,⟨⟨Z352,Z3574,(R Z7743 u104 104),Z352⟩,⟨(R u24 (R Z1227 u8 8) 24),Z4680,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u121 Z2102 121),Z6106,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2824,(R Z7052 u128 128),Z2824,Z2824⟩⟩,⟨⟨(R Z639 u14 14),Z3786,Z7846,(R Z639 u14 14)⟩,⟨(R u91 Z1427 91),(R Z5115 u14 14),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2270 108),(R Z6369 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2950 57),(R Z7207 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4148 u14 14),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u27 Z1565 27),Z5417,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2414,Z6584,Z2414,Z2414⟩,⟨Z3182,Z7359,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3410,(R Z7600 u85 85),(R u1 Z103 1)⟩,⟨(R u24 Z1107 24),Z4512,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z1893 101),Z5739,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2712 37),(R (R Z6970 u85 85) u128 128),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z459,Z3635,(R Z7767 u128 128),Z459⟩,⟨Z1344,(R Z4909 u14 14),Z1344,Z1344⟩,⟨(R u108 Z2145 108),Z6158,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2854,(R (R Z7099 u85 85) u104 104),Z2854,Z2854⟩⟩,⟨⟨Z703,Z3833,Z703,Z703⟩,⟨(R Z1495 u85 85),(R Z5155 u14 14),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u101 Z2304 101),(R Z6416 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2982 121),(R Z7249 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z904,Z4200,Z904,Z904⟩,⟨(R u24 (R u16 Z1614 16) 24),Z5461,(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,⟨Z2443,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2443,Z2443⟩,⟨Z3219,(R (R Z7384 u52 52) u116 116),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3271,Z7522,(R u1 Z8 1)⟩,⟨Z934,Z4304,Z934,Z934⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5510,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2537,(R (R Z6690 u52 52) u116 116),Z2537,Z2537⟩⟩,⟨⟨(R u72 (R u68 Z185 68) 72),Z3472,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u24 Z1151 24),Z4584,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u37 Z1962 37),Z5819,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2776 u38 38),(R Z7011 u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z509,Z3708,(R Z7795 u128 128),Z509⟩,⟨(R u91 Z1382 91),(R Z5076 u14 14),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2194 u44 44),Z6222,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),Z7142,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u16 Z729 16),Z3879,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1527,Z5215,Z1527,Z1527⟩,⟨Z2365,Z6498,Z2365,Z2365⟩,⟨(R u57 Z3111 57),Z7284,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3290,(R Z7544 u104 104),(R u65 Z27 65)⟩,⟨Z985,Z4360,Z985,Z985⟩,⟨Z1774,Z5596,Z1774,Z1774⟩,⟨Z2577,(R (R Z6913 u52 52) u116 116),Z2577,Z2577⟩⟩,⟨⟨(R u72 Z288 72),Z3539,(R (R Z7719 u52 52) u116 116),(R u72 Z288 72)⟩,⟨(R u24 Z1203 24),Z4648,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6070 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2800,(R (R (R Z7033 u52 52) u116 116) u128 128),Z2800,Z2800⟩⟩,⟨⟨(R u16 Z566 16),Z3752,(R (R Z7817 u104 104) u128 128),(R u16 Z566 16)⟩,⟨(R u27 Z1399 27),(R Z5100 u14 14),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2257 108),(R Z6264 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2938 121),(R (R Z7167 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4108,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1545,Z5320,Z1545,Z1545⟩,⟨Z2388,(R (R Z6556 u52 52) u116 116),Z2388,Z2388⟩,⟨Z3158,(R Z7326 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3372,(R Z7585 u85 85),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1095,Z4444,Z1095,Z1095⟩,⟨(R u37 Z1878 37),Z5710,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2632,(R (R Z6955 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u1 Z411 1),Z3579,(R (R Z7747 u104 104) u128 128),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4696,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,Z6130,Z2117,Z2117⟩,⟨Z2831,Z7059,Z2831,Z2831⟩⟩,⟨⟨Z644,Z3810,(R (R (R Z7850 u52 52) u116 116) u128 128),Z644⟩,⟨Z1447,(R Z5129 u14 14),Z1447,Z1447⟩,⟨(R u108 Z2274 108),Z6380,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2954 57),(R Z7218 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z840 1),(R Z4162 u14 14),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u91 Z1580 91),Z5422,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2427,(R (R Z6588 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3194,Z7364,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3432,(R (R Z7604 u85 85) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1111 24),Z4526,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1898 101),Z5749,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2720 37),Z6992,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R Z481 u14 14),Z3642,(R Z7773 u104 104),(R Z481 u14 14)⟩,⟨Z1351,Z4965,Z1351,Z1351⟩,⟨Z2152,Z6178,Z2152,Z2152⟩,⟨Z2858,(R Z7104 u85 85),Z2858,Z2858⟩⟩,⟨⟨Z707,Z3840,Z707,Z707⟩,⟨Z1500,(R Z5162 u14 14),Z1500,Z1500⟩,⟨(R u101 Z2313 101),(R Z6425 u85 85),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7257 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z911,Z4228,Z911,Z911⟩,⟨(R u16 Z1622 16),Z5472,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u16 Z2450 16),(R Z6620 u104 104),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3237,Z7389,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3275,Z7528,(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z4320,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1733 u38 38),Z5536,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2551,(R Z6712 u128 128),Z2551,Z2551⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3495,(R (R Z7631 u85 85) u128 128),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1157 24),Z4592,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u37 Z1972 37),Z5849,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2781,(R (R Z7015 u104 104) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u27 Z522 27),Z3718,(R Z7805 u104 104),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),(R Z5085 u14 14),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2201 108),Z6238,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2924 57),(R Z7147 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u16 Z734 16),Z3883,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1531,Z5236,Z1531,Z1531⟩,⟨Z2370,(R (R Z6518 u52 52) u116 116),Z2370,Z2370⟩,⟨(R u57 Z3118 57),(R (R (R Z7289 u52 52) u116 116) u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3322,(R (R Z7557 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u68 Z1018 68),Z4380,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1799,Z5606,Z1799,Z1799⟩,⟨Z2587,Z6923,Z2587,Z2587⟩⟩,⟨⟨(R Z321 u8 8),Z3551,(R (R (R Z7729 u52 52) u116 116) u128 128),(R Z321 u8 8)⟩,⟨(R u24 Z1210 24),Z4660,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u57 Z2067 57),(R (R Z6085 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2804,(R Z7040 u85 85),Z2804,Z2804⟩⟩,⟨⟨(R u108 Z595 108),Z3759,(R Z7836 u128 128),(R u108 Z595 108)⟩,⟨(R u27 Z1403 27),(R Z5106 u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2262 108),(R (R Z6280 u52 52) u116 116),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2942 121),(R Z7171 u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4128 u14 14),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1549,Z5370,Z1549,Z1549⟩,⟨Z2398,(R Z6566 u128 128),Z2398,Z2398⟩,⟨Z3172,(R Z7330 u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,(R Z7591 u85 85),(R u65 Z68 65)⟩,⟨(R u24 Z1099 24),Z4464,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1882 37),Z5721,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2644 u116 116),(R Z6961 u85 85),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z429,Z3596,(R Z7758 u128 128),Z429⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4712,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2134,Z6136,Z2134,Z2134⟩,⟨Z2837,Z7065,Z2837,Z2837⟩⟩,⟨⟨Z656,Z3816,Z656,Z656⟩,⟨Z1469,(R Z5136 u14 14),Z1469,Z1469⟩,⟨(R u37 Z2281 37),(R (R Z6388 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2974 121),(R (R (R Z7223 u52 52) u85 85) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4176 u14 14),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),Z5439,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R Z6600 u128 128),Z2431,Z2431⟩,⟨Z3204,(R Z7369 u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R (R Z7609 u85 85) u104 104),(R u65 Z126 65)⟩,⟨Z1138,Z4540,Z1138,Z1138⟩,⟨(R u101 Z1903 101),Z5760,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2738 101),(R (R Z6997 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z488,Z3666,(R (R Z7783 u52 52) u116 116),Z488⟩,⟨Z1356,Z5020,Z1356,Z1356⟩,⟨(R u108 Z2157 108),Z6189,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u24 Z2863 24),(R (R Z7124 u52 52) u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z717,Z3859,Z717,Z717⟩,⟨Z1505,(R Z5174 u14 14),Z1505,Z1505⟩,⟨(R u101 Z2322 101),(R Z6430 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7264 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z920,Z4252,Z920,Z920⟩,⟨(R (R Z1654 u88 88) u128 128),Z5488,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u108 Z2462 108),(R (R Z6626 u104 104) u128 128),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3257,(R (R (R Z7394 u52 52) u116 116) u128 128),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3279,Z7533,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4332,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1752,Z5568,Z1752,Z1752⟩,⟨Z2561,(R (R Z6897 u52 52) u116 116),Z2561,Z2561⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3509,(R Z7697 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1193,Z4612,Z1193,Z1193⟩,⟨(R u101 Z1996 101),Z5869,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2791,Z7025,Z2791,Z2791⟩⟩,⟨⟨(R u91 Z548 91),Z3724,(R Z7809 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R Z5089 u14 14),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2222,(R Z6244 u85 85),Z2222,Z2222⟩,⟨(R u121 Z2930 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z761,Z3891,Z761,Z761⟩,⟨Z1537,Z5259,Z1537,Z1537⟩,⟨Z2377,Z6535,Z2377,Z2377⟩,⟨(R u121 Z3137 121),(R Z7312 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,(R (R Z7562 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1046,Z4408,Z1046,Z1046⟩,⟨Z1815,Z5636,Z1815,Z1815⟩,⟨(R Z2591 u116 116),(R (R Z6928 u52 52) u116 116),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z326,Z3568,(R (R Z7737 u52 52) u116 116),Z326⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4668,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2086,(R Z6100 u128 128),Z2086,Z2086⟩,⟨Z2811,(R Z7045 u104 104),Z2811,Z2811⟩⟩,⟨⟨(R u108 Z607 108),Z3776,(R Z7841 u128 128),(R u108 Z607 108)⟩,⟨(R u91 Z1423 91),(R Z5111 u14 14),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2266 108),Z6358,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨Z2946,(R Z7180 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z4136 u14 14),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1553,Z5400,Z1553,Z1553⟩,⟨Z2404,(R Z6571 u104 104),Z2404,Z2404⟩,⟨Z3177,(R (R Z7349 u52 52) u116 116),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7595 u85 85),Z88⟩,⟨Z1103,Z4492,Z1103,Z1103⟩,⟨(R u101 Z1889 101),Z5734,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),(R Z6966 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3613,(R Z7762 u128 128),(R u65 Z443 65)⟩,⟨Z1324,Z4724,Z1324,Z1324⟩,⟨(R Z2138 u44 44),(R (R Z6153 u52 52) u116 116),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2842,(R (R Z7091 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z668,Z3823,Z668,Z668⟩,⟨Z1477,(R Z5144 u14 14),Z1477,Z1477⟩,⟨(R u37 Z2290 37),(R Z6410 u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),Z7239,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z894,(R Z4184 u14 14),Z894,Z894⟩,⟨(R u91 Z1597 91),Z5454,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2435,(R Z6612 u104 104),Z2435,Z2435⟩,⟨(R Z3208 u128 128),(R Z7374 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z3446,(R (R (R Z7619 u52 52) u85 85) u116 116),(R u72 (R u68 Z172 68) 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4548,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u101 Z1938 101),Z5772,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2755,(R Z7001 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z497,Z3690,(R (R Z7787 u52 52) u116 116),Z497⟩,⟨(R u27 Z1367 27),(R Z5061 u14 14),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2161,(R Z6201 u104 104),Z2161,Z2161⟩,⟨Z2873,Z7132,Z2873,Z2873⟩⟩,⟨⟨(R Z721 u80 80),Z3863,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1513,(R Z5179 u14 14),Z1513,Z1513⟩,⟨Z2341,(R Z6438 u85 85),Z2341,Z2341⟩,⟨(R Z3074 u52 52),(R Z7269 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z925,Z4268,Z925,Z925⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5493,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z2493 57),(R (R Z6660 u52 52) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3262 u128 128),(R Z7495 u85 85),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3268,Z7516,(R u1 Z5 1)⟩,⟨Z931,Z4292,Z931,Z931⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5506,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2525 121),(R (R Z6675 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u72 (R u68 Z179 68) 72),Z3469,(R Z7624 u85 85),(R u72 (R u68 Z179 68) 72)⟩,⟨Z1148,Z4572,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z5787,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2768,Z7007,Z2768,Z2768⟩⟩,⟨⟨Z506,Z3697,(R (R Z7792 u52 52) u116 116),Z506⟩,⟨(R u91 Z1379 91),(R Z5072 u14 14),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2181,Z6212,Z2181,Z2181⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7139,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u16 Z726 16),Z3874,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R Z1524 u14 14),Z5208,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨(R (R Z2355 u14 14) u38 38),Z6493,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨Z3105,Z7280,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3284,(R Z7541 u104 104),(R u65 Z24 65)⟩,⟨(R u91 Z979 91),Z4352,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1763,Z5583,Z1763,Z1763⟩,⟨(R Z2567 u52 52),(R Z6909 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3521,Z7703,(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4636,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2016,Z6065,Z2016,Z2016⟩,⟨Z2796,(R Z7030 u128 128),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z558 91),Z3747,(R (R (R (R Z7814 u52 52) u104 104) u116 116) u128 128),(R u91 Z558 91)⟩,⟨(R u27 Z1396 27),(R Z5095 u14 14),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2254 108),Z6258,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2935 121),(R (R Z7163 u52 52) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z768,Z4084,Z768,Z768⟩,⟨Z1542,Z5295,Z1542,Z1542⟩,⟨Z2382,(R (R Z6553 u52 52) u116 116),Z2382,Z2382⟩,⟨(R u121 Z3149 121),(R Z7322 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3343,(R Z7579 u85 85),(R u1 Z45 1)⟩,⟨Z1066,Z4428,Z1066,Z1066⟩,⟨(R u68 Z1848 68),Z5671,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2613,Z6950,Z2613,Z2613⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3575,(R (R (R Z7744 u52 52) u104 104) u116 116),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1254,Z4684,Z1254,Z1254⟩,⟨(R u121 Z2106 121),Z6114,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2827,(R Z7055 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R Z640 u14 14),Z3787,(R Z7847 u128 128),(R Z640 u14 14)⟩,⟨(R u91 Z1428 91),(R Z5116 u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2271 108),(R Z6370 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2951 57),Z7209,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z830,(R Z4154 u14 14),Z830,Z830⟩,⟨(R u27 Z1566 27),Z5418,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2417,(R (R Z6585 u52 52) u116 116),Z2417,Z2417⟩,⟨Z3184,Z7360,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3413,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u1 Z104 1)⟩,⟨(R u24 Z1108 24),Z4516,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1894 101),Z5741,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2714 37),Z6983,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z462,Z3637,(R Z7770 u104 104),Z462⟩,⟨Z1345,(R Z4910 u14 14),Z1345,Z1345⟩,⟨(R u108 Z2147 108),Z6163,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2855,(R Z7101 u85 85),Z2855,Z2855⟩⟩,⟨⟨Z704,Z3835,Z704,Z704⟩,⟨Z1496,(R Z5156 u14 14),Z1496,Z1496⟩,⟨(R u101 Z2307 101),(R (R Z6417 u85 85) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z2998,Z7252,Z2998,Z2998⟩⟩,⟨⟨Z906,Z4212,Z906,Z906⟩,⟨(R u16 Z1616 16),Z5462,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2444 16),(R Z6617 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3225,Z7385,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3272,(R Z7523 u104 104),(R u1 Z9 1)⟩,⟨Z935,Z4308,Z935,Z935⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5521,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2541,(R (R Z6692 u52 52) u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u72 (R u68 Z186 68) 72),Z3475,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u24 Z1152 24),Z4585,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u37 Z1969 37),Z5829,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2777 u38 38),(R (R (R Z7012 u52 52) u104 104) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z510,Z3713,(R Z7796 u128 128),Z510⟩,⟨(R u91 Z1383 91),(R Z5080 u14 14),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2195 u44 44),Z6224,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 Z2915 57),Z7143,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u16 Z731 16),Z3880,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1528,Z5216,Z1528,Z1528⟩,⟨Z2367,Z6509,Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R Z7286 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3317,(R (R Z7545 u104 104) u128 128),(R u65 Z29 65)⟩,⟨Z989,Z4364,Z989,Z989⟩,⟨Z1786,Z5600,Z1786,Z1786⟩,⟨Z2584,Z6914,Z2584,Z2584⟩⟩,⟨⟨(R u72 Z289 72),Z3545,(R (R Z7723 u52 52) u116 116),(R u72 Z289 72)⟩,⟨(R u24 Z1205 24),Z4652,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6071 u104 104),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2801,Z7034,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z577 16),Z3754,(R (R Z7833 u52 52) u116 116),(R u16 Z577 16)⟩,⟨(R u27 Z1400 27),(R Z5101 u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2259 108),Z6270,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2939 121),(R (R Z7168 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4112,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1546,Z5333,Z1546,Z1546⟩,⟨Z2389,Z6558,Z2389,Z2389⟩,⟨Z3166,(R Z7327 u85 85),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,(R Z7586 u85 85),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1096 24),Z4448,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1879 37),Z5713,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2639,Z6957,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z415 1),Z3589,Z7754,(R u1 Z415 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4700,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2122,Z6133,Z2122,Z2122⟩,⟨Z2833,(R Z7060 u104 104),Z2833,Z2833⟩⟩,⟨⟨Z645,Z3811,(R (R (R Z7851 u52 52) u116 116) u128 128),Z645⟩,⟨Z1450,(R Z5132 u14 14),Z1450,Z1450⟩,⟨(R u108 Z2275 108),(R (R Z6385 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2955 57),(R (R Z7219 u85 85) u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z842 1),(R Z4164 u14 14),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u91 Z1584 91),Z5424,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2428,Z6590,Z2428,Z2428⟩,⟨Z3201,(R (R Z7366 u52 52) u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3433,(R (R Z7606 u85 85) u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1112,Z4528,Z1112,Z1112⟩,⟨(R u101 Z1899 101),Z5750,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2729 101),(R Z6993 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z484 u14 14),Z3645,(R Z7774 u104 104),(R Z484 u14 14)⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨(R u108 Z2154 108),Z6180,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2859,(R Z7105 u85 85),Z2859,Z2859⟩⟩,⟨⟨Z714,Z3841,Z714,Z714⟩,⟨Z1501,(R Z5163 u14 14),Z1501,Z1501⟩,⟨(R u101 Z2316 101),(R Z6426 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7261 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z913,Z4232,Z913,Z913⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5477,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u16 Z2451 16),(R Z6622 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3251,Z7390,Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3276,Z7529,(R u1 Z16 1)⟩,⟨(R u27 Z954 27),Z4324,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1734 u38 38),Z5538,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2558,Z6891,Z2558,Z2558⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3496,Z7688,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u24 Z1158 24),Z4596,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z1973 37),Z5850,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2784,Z7022,Z2784,Z2784⟩⟩,⟨⟨(R u27 Z528 27),Z3719,(R Z7806 u104 104),(R u27 Z528 27)⟩,⟨(R u91 Z1388 91),(R Z5086 u14 14),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2203 108),(R Z6241 u85 85),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2925 57),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z738,Z3885,Z738,Z738⟩,⟨Z1532,Z5247,Z1532,Z1532⟩,⟨Z2371,Z6525,Z2371,Z2371⟩,⟨(R u57 Z3123 57),Z7290,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3325,Z7558,(R u65 Z33 65)⟩,⟨(R u68 Z1029 68),Z4384,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨Z1812,Z5607,Z1812,Z1812⟩,⟨(R Z2588 u116 116),(R Z6924 u104 104),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3563,(R Z7733 u104 104),(R Z322 u8 8)⟩,⟨(R u24 Z1212 24),Z4662,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u57 Z2070 57),(R (R Z6086 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2805,Z7042,Z2805,Z2805⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z3763,(R (R Z7837 u52 52) u116 116),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u27 Z1404 27),(R Z5107 u14 14),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2263 108),Z6282,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2943 121),(R Z7172 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4130 u14 14),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1550,Z5372,Z1550,Z1550⟩,⟨Z2401,(R Z6568 u128 128),Z2401,Z2401⟩,⟨Z3173,(R (R Z7331 u85 85) u128 128),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,(R Z7592 u85 85),(R u65 Z69 65)⟩,⟨Z1100,Z4468,Z1100,Z1100⟩,⟨(R u37 Z1883 37),Z5724,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2645 u116 116),(R Z6962 u85 85),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3599,(R (R Z7759 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4716,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2135,(R Z6138 u104 104),Z2135,Z2135⟩,⟨Z2839,Z7066,Z2839,Z2839⟩⟩,⟨⟨Z657,Z3817,Z657,Z657⟩,⟨Z1470,(R Z5137 u14 14),Z1470,Z1470⟩,⟨(R u37 Z2284 37),Z6390,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2975 121),(R Z7224 u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4178 u14 14),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1591 91),Z5441,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2432,(R Z6605 u104 104),Z2432,Z2432⟩,⟨(R Z3205 u128 128),(R Z7371 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3441,(R (R Z7610 u85 85) u104 104),(R u65 Z127 65)⟩,⟨Z1139,Z4542,Z1139,Z1139⟩,⟨(R u101 Z1904 101),Z5767,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u101 Z2740 101),Z6998,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z491,Z3668,Z7784,Z491⟩,⟨Z1357,Z5038,Z1357,Z1357⟩,⟨(R u108 Z2158 108),Z6194,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2867,Z7126,Z2867,Z2867⟩⟩,⟨⟨(R Z718 u80 80),Z3860,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1507,(R Z5175 u14 14),Z1507,Z1507⟩,⟨Z2325,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7266 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z921,Z4256,Z921,Z921⟩,⟨(R (R Z1655 u80 80) u128 128),Z5490,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R Z6627 u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,⟨(R Z3258 u128 128),Z7395,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3280,(R (R Z7535 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u91 Z970 91),Z4336,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1759,Z5569,Z1759,Z1759⟩,⟨(R Z2562 u52 52),Z6898,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3512,Z7699,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1194,Z4616,Z1194,Z1194⟩,⟨(R u101 Z1997 101),Z5870,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2792,(R Z7026 u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u91 Z550 91),Z3742,(R Z7810 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1392 91),(R Z5090 u14 14),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),Z6249,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2931 121),Z7158,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z763,(R Z4052 u14 14),Z763,Z763⟩,⟨Z1538,Z5262,Z1538,Z1538⟩,⟨Z2378,Z6536,Z2378,Z2378⟩,⟨(R u121 Z3138 121),Z7315,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R (R (R Z7563 u52 52) u116 116) u128 128),(R u1 Z41 1)⟩,⟨Z1051,Z4412,Z1051,Z1051⟩,⟨Z1817,Z5647,Z1817,Z1817⟩,⟨Z2592,Z6929,Z2592,Z2592⟩⟩,⟨⟨(R u72 Z334 72),Z3569,Z7739,(R u72 Z334 72)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4672,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u121 Z2093 121),Z6101,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,Z7048,Z2813,Z2813⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z3780,(R (R Z7843 u52 52) u116 116),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u91 Z1424 91),(R Z5112 u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2267 108),Z6362,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2947 57),Z7186,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z4140 u14 14),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨(R u27 Z1554 27),Z5401,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2406,(R Z6572 u104 104),Z2406,Z2406⟩,⟨Z3178,(R Z7354 u104 104),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3386,(R (R Z7596 u85 85) u128 128),(R u1 Z99 1)⟩,⟨Z1104,Z4500,Z1104,Z1104⟩,⟨(R u101 Z1890 101),Z5735,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2706 37),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,(R (R Z7763 u52 52) u116 116),(R u65 Z447 65)⟩,⟨Z1329,Z4728,Z1329,Z1329⟩,⟨(R Z2140 u44 44),(R (R Z6154 u52 52) u116 116),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2845,(R Z7096 u85 85),Z2845,Z2845⟩⟩,⟨⟨Z669,Z3824,Z669,Z669⟩,⟨Z1483,(R Z5145 u14 14),Z1483,Z1483⟩,⟨(R u37 Z2291 37),(R Z6412 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),(R (R Z7244 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z896,(R Z4188 u14 14),Z896,Z896⟩,⟨(R u91 Z1598 91),Z5457,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2437,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2437,Z2437⟩,⟨Z3209,(R Z7375 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3447,(R Z7620 u85 85),(R u72 (R u68 Z173 68) 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4552,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1939 101),Z5773,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2757,Z7003,Z2757,Z2757⟩⟩,⟨⟨Z498,Z3691,Z7788,Z498⟩,⟨(R u27 Z1368 27),(R Z5062 u14 14),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2162,(R Z6202 u104 104),Z2162,Z2162⟩,⟨(R u24 Z2874 24),(R (R Z7133 u52 52) u116 116),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z722,Z3864,Z722,Z722⟩,⟨Z1515,(R Z5187 u14 14),Z1515,Z1515⟩,⟨(R Z2350 u38 38),(R Z6441 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7270 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z926,Z4272,Z926,Z926⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u57 Z2499 57),(R Z6669 u128 128),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3263,(R Z7496 u85 85),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3269,(R (R Z7518 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z932,Z4296,Z932,Z932⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5507,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2529 121),(R (R Z6676 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 (R u68 Z180 68) 72),Z3470,(R Z7625 u85 85),(R u72 (R u68 Z180 68) 72)⟩,⟨(R u24 Z1149 24),Z4576,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u37 Z1960 37),Z5788,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2771,(R Z7008 u128 128),Z2771,Z2771⟩⟩,⟨⟨Z507,Z3701,(R (R (R Z7793 u52 52) u116 116) u128 128),Z507⟩,⟨(R u91 Z1380 91),(R Z5073 u14 14),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2188,Z6213,Z2188,Z2188⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7140,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u16 Z727 16),Z3875,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1525 u14 14),Z5211,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2358,Z6494,Z2358,Z2358⟩,⟨(R u57 Z3106 57),(R Z7282 u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3288,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z4355,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,Z5587,Z1765,Z1765⟩,⟨Z2573,Z6911,Z2573,Z2573⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3524,(R Z7704 u128 128),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1199 u88 88),Z4640,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2028,Z6067,Z2028,Z2028⟩,⟨Z2797,(R (R Z7031 u52 52) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z560,Z3749,(R Z7815 u104 104),Z560⟩,⟨(R u27 Z1397 27),(R Z5096 u14 14),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2255 108),(R Z6261 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2936 121),Z7164,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z770,Z4096,Z770,Z770⟩,⟨Z1543,Z5296,Z1543,Z1543⟩,⟨Z2385,(R (R Z6554 u52 52) u116 116),Z2385,Z2385⟩,⟨(R u121 Z3150 121),(R Z7323 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3345,(R Z7582 u85 85),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1067,Z4432,Z1067,Z1067⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5689,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2616 u52 52),(R Z6951 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3577,(R Z7745 u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4688,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2109 121),(R Z6118 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2829,Z7057,Z2829,Z2829⟩⟩,⟨⟨(R Z642 u14 14),Z3789,(R Z7848 u128 128),(R Z642 u14 14)⟩,⟨(R u91 Z1429 91),(R Z5125 u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2272 108),(R Z6372 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2952 57),(R (R Z7211 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z833 1),(R Z4156 u14 14),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1570 27),Z5420,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2418,(R (R Z6586 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3192,(R Z7361 u128 128),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3415,(R Z7602 u85 85),(R Z113 u4 4)⟩,⟨(R u24 Z1109 24),Z4520,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1895 101),Z5747,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2716 37),(R (R Z6988 u52 52) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨Z475,Z3639,(R Z7771 u104 104),Z475⟩,⟨Z1347,(R Z4914 u14 14),Z1347,Z1347⟩,⟨Z2148,(R Z6166 u128 128),Z2148,Z2148⟩,⟨Z2856,(R Z7102 u85 85),Z2856,Z2856⟩⟩,⟨⟨Z705,Z3837,Z705,Z705⟩,⟨(R Z1498 u85 85),(R Z5158 u14 14),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z6419 u85 85) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7253 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z908,Z4216,Z908,Z908⟩,⟨(R u24 (R u16 Z1620 16) 24),Z5463,(R u24 (R u16 Z1620 16) 24),(R u24 (R u16 Z1620 16) 24)⟩,⟨(R u16 Z2445 16),(R Z6618 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3233,(R Z7387 u128 128),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3273,Z7526,(R u1 Z10 1)⟩,⟨Z936,Z4312,Z936,Z936⟩,⟨Z1712,Z5532,Z1712,Z1712⟩,⟨Z2547,(R (R Z6693 u52 52) u116 116),Z2547,Z2547⟩⟩,⟨⟨(R u68 Z191 68),Z3489,(R (R (R (R Z7629 u52 52) u85 85) u116 116) u128 128),(R u68 Z191 68)⟩,⟨(R u24 Z1154 24),Z4587,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u37 Z1970 37),Z5847,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2778 u38 38),(R Z7013 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z511,Z3715,(R Z7803 u104 104),Z511⟩,⟨(R u91 Z1384 91),(R Z5081 u14 14),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2197 108),(R Z6230 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2916 57),(R Z7144 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z732 16),Z3881,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1529,Z5221,Z1529,Z1529⟩,⟨Z2368,Z6513,Z2368,Z2368⟩,⟨(R u57 Z3116 57),(R (R Z7287 u52 52) u116 116),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z7552,(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),Z4368,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1787,Z5601,Z1787,Z1787⟩,⟨Z2585,Z6915,Z2585,Z2585⟩⟩,⟨⟨Z298,Z3546,(R (R Z7727 u52 52) u116 116),Z298⟩,⟨(R u24 Z1206 24),Z4657,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6072 u104 104),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2802,(R Z7035 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3756,Z7834,(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1401 27),(R Z5103 u14 14),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2260 108),Z6273,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2940 121),(R (R (R Z7169 u52 52) u116 116) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1547,Z5366,Z1547,Z1547⟩,⟨Z2392,Z6560,Z2392,Z2392⟩,⟨Z3167,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z7588 u85 85),(R u65 Z66 65)⟩,⟨(R u24 Z1097 24),Z4456,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u37 Z1880 37),Z5716,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2641 u116 116),(R Z6958 u128 128),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3591,(R (R Z7755 u52 52) u116 116),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4704,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2124,Z6134,Z2124,Z2124⟩,⟨Z2834,Z7063,Z2834,Z2834⟩⟩,⟨⟨Z647,Z3813,(R Z7852 u128 128),Z647⟩,⟨Z1455,(R Z5133 u14 14),Z1455,Z1455⟩,⟨Z2276,(R (R Z6386 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R Z7221 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u1 Z849 1),(R Z4168 u14 14),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u91 Z1585 91),Z5431,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2429,Z6596,Z2429,Z2429⟩,⟨Z3202,Z7367,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3436,(R (R Z7607 u85 85) u104 104),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,Z4532,Z1113,Z1113⟩,⟨(R u101 Z1901 101),Z5751,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2732 101),Z6995,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z485 u14 14),Z3661,(R (R Z7775 u104 104) u128 128),(R Z485 u14 14)⟩,⟨Z1354,Z4988,Z1354,Z1354⟩,⟨(R u108 Z2155 108),(R Z6181 u85 85),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2861,Z7118,Z2861,Z2861⟩⟩,⟨⟨Z715,Z3854,Z715,Z715⟩,⟨Z1502,(R Z5165 u14 14),Z1502,Z1502⟩,⟨(R u101 Z2317 101),(R Z6428 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7262,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z914,Z4244,Z914,Z914⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5481,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u16 Z2455 16),(R Z6624 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3252,(R (R Z7392 u52 52) u116 116),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3277,(R Z7530 u128 128),(R u1 Z17 1)⟩,⟨Z959,Z4326,Z959,Z959⟩,⟨(R Z1735 u38 38),Z5544,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2559,Z6892,Z2559,Z2559⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3501,(R (R Z7693 u52 52) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1164,Z4600,Z1164,Z1164⟩,⟨(R u37 Z1974 37),Z5851,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2788,(R (R Z7023 u52 52) u116 116),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z531 27),Z3721,(R (R Z7807 u104 104) u128 128),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),(R Z5087 u14 14),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2205 108),(R Z6242 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2928 57),(R Z7149 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,⟨Z1534,Z5251,Z1534,Z1534⟩,⟨Z2374,Z6533,Z2374,Z2374⟩,⟨(R u121 Z3132 121),(R Z7291 u128 128),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,Z7559,(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u116 116),Z4396,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R Z2589 u116 116),Z6926,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3564,Z7735,(R Z323 u8 8)⟩,⟨(R u24 Z1214 24),Z4664,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u57 Z2074 57),(R (R Z6087 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2806,Z7043,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z605 68),Z3773,(R (R Z7838 u52 52) u116 116),(R u68 Z605 68)⟩,⟨(R u91 Z1421 91),(R Z5108 u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2264 108),(R Z6290 u128 128),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2944 121),(R Z7175 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4132 u14 14),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1551,Z5381,Z1551,Z1551⟩,⟨Z2402,(R Z6569 u104 104),Z2402,Z2402⟩,⟨Z3174,Z7343,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R (R (R Z7593 u52 52) u85 85) u116 116),(R u65 Z70 65)⟩,⟨Z1101,Z4472,Z1101,Z1101⟩,⟨(R u37 Z1885 37),Z5725,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,(R (R Z6963 u85 85) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z437 65),Z3602,Z7760,(R u65 Z437 65)⟩,⟨Z1307,Z4720,Z1307,Z1307⟩,⟨Z2136,(R Z6140 u104 104),Z2136,Z2136⟩,⟨Z2840,Z7086,Z2840,Z2840⟩⟩,⟨⟨Z665,Z3818,Z665,Z665⟩,⟨Z1473,(R Z5138 u14 14),Z1473,Z1473⟩,⟨(R u37 Z2285 37),(R Z6405 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2976 121),(R (R Z7226 u85 85) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z883,(R Z4180 u14 14),Z883,Z883⟩,⟨(R u91 Z1592 91),Z5443,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2433,(R Z6608 u104 104),Z2433,Z2433⟩,⟨(R Z3206 u128 128),(R Z7372 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3443,(R (R (R Z7611 u85 85) u104 104) u128 128),(R u65 Z129 65)⟩,⟨Z1140,Z4544,Z1140,Z1140⟩,⟨(R u101 Z1936 101),Z5770,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2753,Z6999,Z2753,Z2753⟩⟩,⟨⟨Z492,Z3670,Z7785,Z492⟩,⟨Z1358,(R Z5057 u14 14),Z1358,Z1358⟩,⟨(R u108 Z2159 108),Z6197,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u24 Z2868 24),Z7128,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨(R Z719 u80 80),Z3861,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1509,(R Z5176 u14 14),Z1509,Z1509⟩,⟨Z2329,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2329,Z2329⟩,⟨Z3052,(R Z7267 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z922,Z4260,Z922,Z922⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5491,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2488,(R (R Z6628 u104 104) u128 128),Z2488,Z2488⟩,⟨(R Z3259 u128 128),(R Z7492 u85 85),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3281,Z7537,(R u65 Z21 65)⟩,⟨(R u91 Z971 91),Z4340,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1760,Z5570,Z1760,Z1760⟩,⟨(R Z2563 u52 52),(R Z6900 u128 128),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z247,Z3515,Z7700,Z247⟩,⟨(R (R Z1195 u85 85) u88 88),Z4620,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1998 101),Z5871,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2793,(R (R Z7027 u52 52) u116 116),Z2793,Z2793⟩⟩,⟨⟨(R u91 Z554 91),Z3743,(R (R Z7811 u104 104) u128 128),(R u91 Z554 91)⟩,⟨(R u91 Z1393 91),(R Z5091 u14 14),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2251 108),Z6250,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2932 121),(R (R Z7159 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,⟨Z1539,Z5264,Z1539,Z1539⟩,⟨Z2379,Z6546,Z2379,Z2379⟩,⟨(R u121 Z3142 121),(R (R Z7316 u52 52) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z7564,(R u1 Z42 1)⟩,⟨Z1057,Z4416,Z1057,Z1057⟩,⟨Z1818,Z5656,Z1818,Z1818⟩,⟨(R Z2593 u116 116),Z6930,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R u72 Z335 72),Z3570,(R Z7740 u128 128),(R u72 Z335 72)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4676,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R u121 Z2096 121),Z6102,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2816,(R (R Z7049 u52 52) u116 116),Z2816,Z2816⟩⟩,⟨⟨Z618,Z3783,(R (R Z7844 u52 52) u116 116),Z618⟩,⟨(R u91 Z1425 91),(R Z5113 u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2268 108),Z6365,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2948 57),(R Z7187 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R Z4142 u14 14),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨(R u27 Z1560 27),Z5402,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2407,Z6578,Z2407,Z2407⟩,⟨Z3180,Z7357,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R (R Z7597 u85 85) u104 104),(R u1 Z100 1)⟩,⟨Z1105,Z4504,Z1105,Z1105⟩,⟨(R u101 Z1891 101),Z5736,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2708 37),(R Z6968 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3632,(R (R Z7764 u52 52) u116 116),(R u65 Z450 65)⟩,⟨Z1330,Z4732,Z1330,Z1330⟩,⟨(R Z2141 u44 44),(R (R Z6155 u52 52) u116 116),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2850,(R Z7097 u85 85),Z2850,Z2850⟩⟩,⟨⟨Z670,Z3825,Z670,Z670⟩,⟨Z1489,(R Z5146 u14 14),Z1489,Z1489⟩,⟨(R u37 Z2294 37),(R Z6413 u85 85),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2980 121),Z7246,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z898,Z4192,Z898,Z898⟩,⟨Z1603,Z5458,Z1603,Z1603⟩,⟨Z2438,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2438,Z2438⟩,⟨(R Z3210 u128 128),(R (R Z7376 u104 104) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z3449,(R Z7621 u85 85),(R u72 (R u68 Z174 68) 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4560,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u101 Z1940 101),Z5778,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2762,Z7004,Z2762,Z2762⟩⟩,⟨⟨Z499,Z3692,Z7789,Z499⟩,⟨(R u27 Z1369 27),(R Z5065 u14 14),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2163,(R Z6203 u104 104),Z2163,Z2163⟩,⟨(R u24 Z2875 24),Z7135,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z723 u80 80),Z3866,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1518,(R Z5190 u14 14),Z1518,Z1518⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z6445 u85 85) u128 128),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z7271 u104 104) u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z927,Z4276,Z927,Z927⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5498,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2511,(R Z6670 u128 128),Z2511,Z2511⟩,⟨Z3265,(R (R (R Z7497 u52 52) u85 85) u116 116),Z3265,Z3265⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39305 ok39305)
