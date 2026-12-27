import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1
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
private def s30295 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473785) (lf 57349) (lf 57349)) (node (lf 10773132748219717271556) (lf 9372080988917983051816) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575585) (lf 8781388847497343172622) (lf 12953575585) (lf 12953575585)) (lf 9372026984762366017742)) (node (node (lf 40134926082057) (lf 94569275416616) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511141) (lf 806234502782550030) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 8781532969282489057306) (lf 114912455598217) (lf 114912455598217)) (lf 2023655)) (node (node (lf 10671562903) (lf 12886310976) (lf 10671562903) (lf 10671562903)) (node (lf 93091568007182266614972436) (lf 891811143516471332) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5704933445) (lf 3260687)) (node (node (lf 237589) (lf 7895990175650529263644) (lf 237589) (lf 237589)) (node (lf 68723570860085) (lf 6936642379230459625480) (lf 68723570860085) (lf 68723570860085)) (lf 15101206689) (lf 3375433))) (node (node (node (lf 1138823) (lf 10604339230) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 123156846018656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 811075) (lf 5903651739295679725588) (lf 811075) (lf 811075)) (lf 16175194289)) (node (node (lf 1269899) (lf 1080959577409585198) (lf 1269899) (lf 1269899)) (node (lf 61026049777679) (lf 806229005626982420) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794255) (lf 7674692299359418548256) (lf 1794255) (lf 1794255)) (lf 2072701)) (node (node (lf 10330428900450345598984) (lf 125356405981236) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515699) (lf 1071955129416925232) (lf 1515699) (lf 1515699)) (lf 47834326425623) (lf 3211553)) (node (node (lf 4228128799) (lf 1134992876326813724) (lf 4228128799) (lf 4228128799)) (node (lf 106115557138589) (lf 7305631303900850290696) (lf 106115557138589) (lf 106115557138589)) (lf 15369789605) (lf 3162451))) (node (node (node (lf 565253) (lf 14362894422) (lf 565253) (lf 565253)) (node (lf 11745419399) (lf 9372081028500401651824) (lf 11745419399) (lf 11745419399)) (node (lf 1630279) (lf 7674584206371291693076) (lf 1630279) (lf 1630279)) (lf 2023651)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 1112477079225761818) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731143) (lf 8781532974780047196196) (lf 7449731143) (lf 7449731143)) (lf 17114833121)) (node (node (lf 12416393353) (lf 139653010145376) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 1112497972765573188) (lf 3825639465) (lf 3825639465)) (lf 123159665344664) (lf 3457327)) (node (node (lf 53328528793625) (lf 864785697729937448) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523358271) (lf 8781496930589865377800) (lf 8523358271) (lf 8523358271)) (lf 9076870067985174806694) (lf 3342691))) (node (node (node (lf 1543626759) (lf 878294296783290396) (lf 1543626759) (lf 1543626759)) (node (lf 11342766217) (lf 882780301741817864) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 6051252716781923729434) (lf 44535120437257) (lf 44535120437257)) (lf 8389566517)) (node (node (lf 99516071190675) (lf 11544018974) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564880044) (lf 891811143248035872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756686) (lf 8781532987974186729532) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 3252619)) (node (node (lf 1286173) (lf 6641584557038233780252) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 1071971067906097203) (lf 1531963) (lf 1531963)) (lf 6510272543) (lf 3178813)) (node (node (lf 864779649745649816) (lf 7084387486198430908456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 5903651735997144842254) (lf 17114325151) (lf 17114325151)) (lf 16846282987) (lf 3309935)))) (node (node (node (node (lf 155655) (lf 3219847) (lf 155655) (lf 155655)) (node (lf 10773348927599102173188) (lf 864793394579767354) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 106115557105825) (lf 7674638246268285353998) (lf 106115557105825) (lf 106115557105825)) (lf 9372026984762097385646)) (node (node (lf 9740205152083657170950) (lf 837761894164414504) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12617883812) (lf 1112496869630050318) (lf 12617883812) (lf 12617883812)) (node (lf 1712329) (lf 6493992592248802672672) (lf 1712329) (lf 1712329)) (lf 206716307161144)) (node (node (lf 10671546503) (lf 15033794656) (lf 10671546503) (lf 10671546503)) (node (lf 134702591025301) (lf 1112503468176310308) (lf 134702591025301) (lf 134702591025301)) (lf 7852433429) (lf 3277077)) (node (node (lf 103914386186389) (lf 8265042150715703230492) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723839311901) (lf 8781316786604770230280) (lf 68723839311901) (lf 68723839311901)) (lf 13060754226330580041762) (lf 3490121))) (node (node (node (lf 1204363) (lf 1409091) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 1135002771931463726) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 7674539170375017906196) (lf 1859779) (lf 1859779)) (lf 16174948529)) (node (node (lf 17985404932) (lf 105561169879104) (lf 17985404932) (lf 17985404932)) (node (lf 105015240155279) (lf 806241100255068180) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 8781532972581023940640) (lf 1925315) (lf 1925315)) (lf 16980598973)) (node (node (lf 88520954929289) (lf 123157785346106) (lf 88520954929289) (lf 88520954929289)) (node (lf 2023609) (lf 891816092325429308) (lf 2023609) (lf 2023609)) (lf 14430036119) (lf 3227941)) (node (node (lf 105014166282395) (lf 1080958479173025822) (lf 105014166282395) (lf 105014166282395)) (node (lf 103915996946589) (lf 7231862342004387381256) (lf 103915996946589) (lf 103915996946589)) (lf 15369543845) (lf 3408215))) (node (node (node (lf 10000343173) (lf 15302418532) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 135805658841139) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 7305703368091958116372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056371)) (node (node (lf 10403094675) (lf 11544002588) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678120) (lf 882803943590625306) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449731087) (lf 7231970450385677025328) (lf 7449731087) (lf 7449731087)) (lf 17114603713)) (node (node (lf 10404224882845128286226) (lf 16107110512) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362543129) (lf 1112503470323793988) (lf 4362543129) (lf 4362543129)) (lf 14698569883) (lf 3375413)) (node (node (lf 53330676293657) (lf 1135001675372658728) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228243487) (lf 7674737322161552801800) (lf 4228243487) (lf 4228243487)) (lf 16175128745) (lf 3359079))) (node (node (node (lf 9597689991) (lf 878300893853155356) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 891787500996575240) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 7305631313796454940698) (lf 114912455614661) (lf 114912455614661)) (lf 16980549845)) (node (node (lf 117110136316053) (lf 11544100904) (lf 117110136316053) (lf 117110136316053)) (node (lf 434227) (lf 936847139521822752) (lf 434227) (lf 434227)) (node (lf 1080978823360118984) (lf 7674737355146901635140) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3383707)) (node (node (lf 2214830107) (lf 756690507358601244) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665754) (lf 5903597689503081414664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523538463) (lf 3375425)) (node (node (lf 1008911880453079192) (lf 9371783751342576058408) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738221944865) (lf 7674539167076483022862) (lf 35738221944865) (lf 35738221944865)) (lf 24428642404) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 1008911881190768704) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526449) (lf 7674692289463813898254) (lf 12953526449) (lf 12953526449)) (lf 7584210993)) (node (node (lf 92919001325701) (lf 1135014319756378152) (lf 92919001325701) (lf 92919001325701)) (node (lf 7449485359) (lf 1112497969141694478) (lf 7449485359) (lf 7449485359)) (node (lf 647235) (lf 8781388857392947822624) (lf 647235) (lf 647235)) (lf 8523833403)) (node (node (lf 1253401) (lf 1409144) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1112492473865175088) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 117112149942421) (lf 3408153)) (node (node (lf 103364831715482) (lf 9371909845535072895004) (lf 103364831715482) (lf 103364831715482)) (node (lf 11658900736126696718364) (lf 7231817306008113594376) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 8634112179769926238370) (lf 3260747))) (node (node (node (lf 7158066364012550996100) (lf 13087703092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154436131) (lf 8855446071655795523656) (lf 3154436131) (lf 3154436131)) (node (lf 11953868501719538221060) (lf 6936696429023057936404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1007667)) (node (node (lf 1216014783430770703) (lf 138551552344184) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 131404458745999) (lf 891811142442729492) (lf 131404458745999) (lf 131404458745999)) (node (lf 8634058124478226382986) (lf 6936768495413189017636) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8523833455)) (node (node (lf 101715631349909) (lf 123159530176596) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564839) (lf 936852084572684348) (lf 1564839) (lf 1564839)) (lf 15101255833) (lf 3457321)) (node (node (lf 105014032031887) (lf 9371729702649489375262) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808194401697964) (lf 6936768480020026228744) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 13208400238163494748198) (lf 3277149))) (node (node (node (lf 13221666949) (lf 983107) (lf 13221666949) (lf 13221666949)) (node (lf 31339370061833) (lf 806232303356608520) (lf 31339370061833) (lf 31339370061833)) (node (lf 7896134315035445444742) (lf 7305757411287486660628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 9224480056518695862450)) (node (node (lf 29139004497941) (lf 109961632350236) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318524526761) (lf 1071941381091909658) (lf 97318524526761) (lf 97318524526761)) (node (lf 16040714439) (lf 7305793455477668479024) (lf 16040714439) (lf 16040714439)) (lf 16175079617)) (node (node (lf 87421711769747) (lf 7379400274593406222360) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639513) (lf 936857579513495603) (lf 8120639513) (lf 8120639513)) (lf 8389402653) (lf 3424567)) (node (node (lf 10625756967207516209176) (lf 7084333443002902364200) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 5903624714399380570126) (lf 12953575599) (lf 12953575599)) (lf 16174882985) (lf 3178861))) (node (node (node (lf 10134610055) (lf 1026927927893983260) (lf 10134610055) (lf 10134610055)) (node (lf 12416589993) (lf 936823497270362120) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 6936768489915630878746) (lf 14027399367) (lf 14027399367)) (lf 16443416757)) (node (node (lf 7822230218758660702340) (lf 105564391079976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482931) (lf 1071955128343183392) (lf 1482931) (lf 1482931)) (lf 1728595) (lf 3178765)) (node (node (lf 237595) (lf 954857689472204828) (lf 237595) (lf 237595)) (node (lf 1126004373065261234) (lf 7231763262812585050120) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1576329145255378974) (lf 3547567)) (node (node (lf 6644080675) (lf 864783495485456424) (lf 6644080675) (lf 6644080675)) (node (lf 11806208975238779568160) (lf 7231844330904412749838) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 69826572574767) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 13087473688) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 1144024268058640456) (lf 125906229502117) (lf 125906229502117)) (node (lf 1597507) (lf 8781532962685419290638) (lf 1597507) (lf 1597507)) (lf 1974511)) (node (node (lf 7379454317793297612932) (lf 116559776407636) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3154436111) (lf 1112503466699915278) (lf 3154436111) (lf 3154436111)) (node (lf 1794253) (lf 7674638256163890004000) (lf 1794253) (lf 1794253)) (lf 17114816699)) (node (node (lf 18143619751945) (lf 131953073193006) (lf 18143619751945) (lf 18143619751945)) (node (lf 516153) (lf 1112497971423395888) (lf 516153) (lf 516153)) (lf 134704470204565) (lf 3277083)) (node (node (lf 18144022454287) (lf 1026906485001322524) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399599773) (lf 6051252706886319079432) (lf 103916399599773) (lf 103916399599773)) (lf 7852564517) (lf 3211601))) (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (node (lf 11342766215) (lf 1135023662652391508) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172896167502018) (lf 8781370836397368541204) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2007267)) (node (node (lf 927837190347636870) (lf 105563317338136) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176731410574) (lf 1071938082557026324) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 663631) (lf 8781442902787499622436) (lf 663631) (lf 663631)) (lf 17114718399)) (node (node (lf 12416393365) (lf 139652339056726) (lf 12416393365) (lf 12416393365)) (node (lf 2023591) (lf 1112519962461585468) (lf 2023591) (lf 2023591)) (lf 14295834777) (lf 3244331)) (node (node (lf 855771900802187406) (lf 9298239963929923944478) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 8781442887394336833544) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 3211615))) (node (node (node (lf 1006706695) (lf 878287699444989976) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 806241099449761800) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 8781532965983954173972) (lf 1646665) (lf 1646665)) (lf 8121131093)) (node (node (lf 83418980840616371656237074) (lf 131951865233436) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 132504104607919) (lf 1112492472791433248) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 8781541988576371720240) (lf 62128917192777) (lf 62128917192777)) (lf 139654084690112)) (node (node (lf 8043492070650799079562) (lf 8264852999531353325596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526441) (lf 1071965570347876403) (lf 12953526441) (lf 12953526441)) (lf 191323345518620) (lf 3391803)) (node (node (lf 106113677910169) (lf 7084360464600666636328) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 7231790287708884205582) (lf 12819325087) (lf 12819325087)) (lf 126459139653800) (lf 3309933))) (node (node (node (lf 13356032135) (lf 85769960579100) (lf 13356032135) (lf 13356032135)) (node (lf 163831125229602) (lf 806225706689396750) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512009) (lf 7674692296060883664922) (lf 13490512009) (lf 13490512009)) (lf 1040503)) (node (node (lf 2080579607) (lf 138549740404776) (lf 2080579607) (lf 2080579607)) (node (lf 1482805) (lf 882795691481915428) (lf 1482805) (lf 1482805)) (lf 14430150867) (lf 3293453)) (node (node (lf 4093911069) (lf 1080958479038808092) (lf 4093911069) (lf 4093911069)) (node (lf 35738222026805) (lf 5682263782215928414216) (lf 35738222026805) (lf 35738222026805)) (lf 794657) (lf 3293509)) (node (node (lf 1017911383462019235) (lf 1008898683561574440) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115691421873) (lf 6493992582353198022670) (lf 106115691421873) (lf 106115691421873)) (lf 13503584177088541343790) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 10773348927599102173218) (lf 837768498280611892) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 106115557171377) (lf 6936768483318561112078) (lf 106115557171377) (lf 106115557171377)) (lf 9372026984762366017710)) (node (node (lf 9740061028098481635332) (lf 783718698635870248) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 103365905588388) (lf 806241099852414990) (lf 103365905588388) (lf 103365905588388)) (node (lf 1646789) (lf 7674737332057157451802) (lf 1646789) (lf 1646789)) (lf 2023639)) (node (node (lf 10268893319) (lf 13423181896) (lf 10268893319) (lf 10268893319)) (node (lf 103916265447589) (lf 936838887815667748) (lf 103916265447589) (lf 103916265447589)) (lf 5704933397) (lf 3293455)) (node (node (lf 499741) (lf 9297942725255005323292) (lf 499741) (lf 499741)) (node (lf 68723570860061) (lf 7231790284410349322248) (lf 68723570860061) (lf 68723570860061)) (lf 1843361) (lf 3408201))) (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1080990365949755494) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 6493947549655459119124) (lf 1614019) (lf 1614019)) (lf 132507191877809)) (node (node (lf 17985404932) (lf 107214464286772) (lf 17985404932) (lf 17985404932)) (node (lf 91277957943850287122137102) (lf 806232304161914900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925327) (lf 8781496943784004911136) (lf 1925327) (lf 1925327)) (lf 1024123)) (node (node (lf 88520954929301) (lf 131953475846196) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564857) (lf 1112519961656279088) (lf 1564857) (lf 1564857)) (lf 5839052823) (lf 3277089)) (node (node (lf 2080595983) (lf 1144000075715772444) (lf 2080595983) (lf 2080595983)) (node (lf 139101174472885) (lf 7674566185375712411656) (lf 139101174472885) (lf 139101174472885)) (lf 125909316706469) (lf 3375445))) (node (node (node (lf 2483200005) (lf 15033524320) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 98418102820912) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 8781388850795878055956) (lf 56630687899719) (lf 56630687899719)) (lf 2023635)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 806234503587856410) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302181903) (lf 7674737337554715590692) (lf 5302181903) (lf 5302181903)) (lf 17114833089)) (node (node (lf 6789122479188201341064) (lf 131956697071716) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825639449) (lf 936856480001851443) (lf 3825639449) (lf 3825639449)) (lf 117661972889752) (lf 3178801)) (node (node (lf 53330676293663) (lf 954857690277511208) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 7305793433487435923464) (lf 4228341807) (lf 4228341807)) (lf 16175128805) (lf 3391845))) (node (node (node (lf 2617368583) (lf 94568469520412) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222821) (lf 1112496869227397128) (lf 101716705222821) (lf 101716705222821)) (node (lf 1477224663142154308) (lf 6493974574551758274586) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 7852564533)) (node (node (lf 99516339658901) (lf 117658348077086) (lf 99516339658901) (lf 99516339658901)) (node (lf 1080969475564880040) (lf 891800695136108576) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1513271053890756680) (lf 7674737350748855124028) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3318163)) (node (node (lf 18143888236565) (lf 6862945485923151052828) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228358203) (lf 1071971072536854608) (lf 4228358203) (lf 4228358203)) (lf 8523620431) (lf 3277117)) (node (node (lf 1008894837821505688) (lf 8264979106917989695528) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9371810785588751483038) (lf 6493947546356924235790) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8389533797) (lf 3342703)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 99517145063587) (lf 900822191598796858) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953559217) (lf 8781442890692871716878) (lf 12953559217) (lf 12953559217)) (lf 9372022478413690945710)) (node (node (lf 9740205152083657170948) (lf 864783491928686632) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103365905588388) (lf 891790796242968590) (lf 103365905588388) (lf 103365905588388)) (node (lf 14027399305) (lf 7231862355198526914592) (lf 14027399305) (lf 14027399305)) (lf 2056315)) (node (node (lf 14429708439) (lf 15302230116) (lf 14429708439) (lf 14429708439)) (node (lf 103915996881045) (lf 1071946878650048548) (lf 103915996881045) (lf 103915996881045)) (lf 12544308434414017740820) (lf 3326229)) (node (node (lf 103914654638229) (lf 8412670146501176623132) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 5903651732698609958920) (lf 68723570810909) (lf 68723570810909)) (lf 15504023779) (lf 3539273))) (node (node (node (lf 1335443) (lf 1597612) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 8855392020763685584954) (lf 2751782947) (lf 2751782947)) (node (lf 1613893) (lf 8781343814799604269076) (lf 1613893) (lf 1613893)) (lf 16174948529)) (node (node (lf 1171471) (lf 116561319755860) (lf 1171471) (lf 1171471)) (node (lf 131404458762415) (lf 846775146168942612) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 7674737335355692335136) (lf 1925339) (lf 1925339)) (lf 16980549821)) (node (node (lf 10805780631) (lf 12483231802) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 891816088298897468) (lf 1564851) (lf 1564851)) (lf 1108003719927611542) (lf 3309861)) (node (node (lf 88521357582479) (lf 8486285987109820284958) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 7305649318299359805448) (lf 139100905971885) (lf 139100905971885)) (lf 1099004218327990436) (lf 3539287))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 806222407751811080) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217821735768159698950) (lf 7674638249566820237332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1859795)) (node (node (lf 10403111059) (lf 95667980976156) (lf 10403111059) (lf 10403111059)) (node (lf 1369155862660497448) (lf 891797393312735258) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14027448519) (lf 7305757426680649449520) (lf 14027448519) (lf 14027448519)) (lf 16980517089)) (node (node (lf 1270031589472165906) (lf 138554572243056) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 8120705081) (lf 1071964470836232243) (lf 8120705081) (lf 8120705081)) (lf 16846119067) (lf 3391797)) (node (node (lf 10625612834976808796184) (lf 1144008874627416104) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341871) (lf 8781541966586139164680) (lf 8523341871) (lf 8523341871)) (lf 15503794345) (lf 3408231))) (node (node (node (lf 10134560903) (lf 864776894858919964) (lf 10134560903) (lf 10134560903)) (node (lf 12416524453) (lf 1112497968739041288) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 7674566195271317061658) (lf 13490512069) (lf 13490512069)) (lf 16980549813)) (node (node (lf 6641530511650192507012) (lf 95668786282536) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 483379) (lf 936836691409895456) (lf 483379) (lf 483379)) (node (lf 1080987069898670284) (lf 8781541999571487998020) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3211529)) (node (node (lf 1946378261) (lf 9297915703657241051164) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559963) (lf 6051171642093026263048) (lf 105016045559963) (lf 105016045559963)) (lf 8523472927) (lf 3408193)) (node (node (lf 1008911880453062808) (lf 7379562412976084877352) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 35737953509409) (lf 8781343811501069385742) (lf 35737953509409) (lf 35737953509409)) (lf 200119438671972) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 1135012670757371968) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526433) (lf 8781496933888400261134) (lf 12953526433) (lf 12953526433)) (lf 62129856716849)) (node (node (lf 756688309476966532) (lf 1144021519011135528) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026184060967) (lf 936826793187762190) (lf 61026184060967) (lf 61026184060967)) (node (lf 22146564162) (lf 6936768493214165762080) (lf 22146564162) (lf 22146564162)) (lf 17114833147)) (node (node (lf 18143619768341) (lf 16912842876) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 882803945067020336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16443416773) (lf 3424537)) (node (node (lf 103364630364308) (lf 1008892086491807772) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115557187765) (lf 7305604282303086018568) (lf 106115557187765) (lf 106115557187765)) (lf 1876069) (lf 3293515))) (node (node (node (lf 1089541) (lf 13087752250) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 1080980466855444564) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 7231844334202947633172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 111830139851395718072385586)) (node (node (lf 96217938911367) (lf 85772107743256) (lf 96217938911367) (lf 96217938911367)) (node (lf 855780697969049742) (lf 936830091722645524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027432133) (lf 7231916400593078714404) (lf 14027432133) (lf 14027432133)) (lf 14093884496544902529086)) (node (node (lf 10805780629) (lf 131955623329876) (lf 10805780629) (lf 10805780629)) (node (lf 1564823) (lf 1112503469786923068) (lf 1564823) (lf 1564823)) (lf 14430052505) (lf 3522857)) (node (node (lf 7010483411371519295630) (lf 8855392005370522796062) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401697948) (lf 7231916385199915925512) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16040911075) (lf 3293533))) (node (node (node (lf 13221798021) (lf 1597560) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145828) (lf 1112477078017802248) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486430125394151096454) (lf 7674692292762348781588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007157)) (node (node (lf 46732801155093) (lf 116558702215196) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 806234503990509600) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893165199) (lf 7674728336952530599984) (lf 13893165199) (lf 13893165199)) (lf 139654890127584)) (node (node (lf 102815008792731) (lf 774706007795548188) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 936857586157355078) (lf 12953526453) (lf 12953526453)) (lf 8389304349) (lf 3473719)) (node (node (lf 88521357631641) (lf 8264925063722461151272) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 6051198666989325418510) (lf 12953575583) (lf 12953575583)) (lf 131956832239816) (lf 3195245))) (node (node (node (lf 11208351879) (lf 1035935127148740636) (lf 11208351879) (lf 11208351879)) (node (lf 11879653513) (lf 1112503466297262088) (lf 11879653513) (lf 11879653513)) (node (lf 14027399367) (lf 7231916395095520575514) (lf 14027399367) (lf 14027399367)) (lf 1135041811574325428)) (node (node (lf 7822230220957683957892) (lf 123156577386536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 1112519960582537248) (lf 1532083) (lf 1532083)) (lf 5839167571) (lf 3195149)) (node (node (lf 4093878299) (lf 1008900885000749084) (lf 4093878299) (lf 4093878299)) (node (lf 9224227824150620029082) (lf 7305550239107557474312) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1576329145255313438) (lf 3178821)) (node (node (lf 319523) (lf 9298023796645367906344) (lf 319523) (lf 319523)) (node (lf 11806208975238779502624) (lf 7305631307199385174030) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 69826438291503) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 10470121500) (lf 1204357) (lf 1204357)) (node (lf 125906229436549) (lf 1035944474071318612) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 7674737325460087685134) (lf 565315) (lf 565315)) (lf 16175194321)) (node (node (lf 900812294652502150) (lf 123156845822019) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7449468967) (lf 1071934784022142990) (lf 7449468967) (lf 7449468967)) (node (lf 1925325) (lf 8781442900588476366880) (lf 1925325) (lf 1925325)) (lf 16846250171)) (node (node (lf 31338296188949) (lf 11677925422) (lf 31338296188949) (lf 31338296188949)) (node (lf 516147) (lf 936847140595564592) (lf 516147) (lf 516147)) (lf 1098995421161226388) (lf 3293467)) (node (node (lf 2214846491) (lf 9298185919634883772444) (lf 2214846491) (lf 2214846491)) (node (lf 139100906021037) (lf 6493974564656153624584) (lf 139100906021037) (lf 139100906021037)) (lf 6778560549) (lf 3244369))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 9372081013107238862932) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 6493992585651732906004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007251)) (node (node (lf 927837191354310794) (lf 123155503644696) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8781505959783715618958) (lf 1071955127537877012) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449747535) (lf 7674692301558441803812) (lf 7449747535) (lf 7449747535)) (lf 140204578824383)) (node (node (lf 101715631349897) (lf 131956428636256) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361316282518) (lf 891820483057057843) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15101141145) (lf 3309867)) (node (node (lf 855771900802154638) (lf 9372080983420424912926) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4362592315) (lf 7231970428395444469768) (lf 4362592315) (lf 4362592315)) (lf 15503777959) (lf 3318163))) (node (node (node (lf 1543577607) (lf 94568201084952) (lf 1543577607) (lf 1543577607)) (node (lf 11342766245) (lf 846775145363636232) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453701) (lf 7674737328758622568468) (lf 44535120453701) (lf 44535120453701)) (lf 8121131061)) (node (node (lf 83418980840614172431630340) (lf 10469965852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106114751766697) (lf 882803943993278496) (lf 106114751766697) (lf 106114751766697)) (node (lf 12396716473473078771784) (lf 8781587024572645507120) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 138554573062336)) (node (node (lf 8043618172539944263818) (lf 711654511084814364) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526425) (lf 1071965574978715718) (lf 12953526425) (lf 12953526425)) (lf 191323345420316) (lf 3440955)) (node (node (lf 106113677893785) (lf 8264952085320225423400) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 7305577264003856629774) (lf 17114325179) (lf 17114325179)) (lf 131956832010408) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 107212853674012) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 19998818338) (lf 806229005224329230) (lf 19998818338) (lf 19998818338)) (node (lf 13490512009) (lf 8781496940485470027802) (lf 13490512009) (lf 13490512009)) (lf 974951)) (node (node (lf 5838675991) (lf 11678351406) (lf 5838675991) (lf 5838675991)) (node (lf 33538661720085) (lf 882803944261713956) (lf 33538661720085) (lf 33538661720085)) (lf 14430134419) (lf 3326221)) (node (node (lf 270365) (lf 94568469954588) (lf 270365) (lf 270365)) (node (lf 35738222026781) (lf 5903624711100845686792) (lf 35738222026781) (lf 35738222026781)) (lf 6510223393) (lf 3342661)) (node (node (lf 1351717) (lf 9298167911833444024360) (lf 1351717) (lf 1351717)) (node (lf 12953575613) (lf 7231862345302922264590) (lf 12953575613) (lf 12953575613)) (lf 13503584176538181550126) (lf 3408249))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 10773348921001831055364) (lf 864790096044884020) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115557171361) (lf 7231916388498450808846) (lf 106115557171361) (lf 106115557171361)) (lf 8855513644349823500462)) (node (node (lf 9740205143286557491204) (lf 878297596123529256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11812577444) (lf 882783596854009870) (lf 11812577444) (lf 11812577444)) (node (lf 13490495625) (lf 8781541976481743814682) (lf 13490495625) (lf 13490495625)) (lf 206716307161204)) (node (node (lf 10671546515) (lf 14228488276) (lf 10671546515) (lf 10671546515)) (node (lf 103916265447573) (lf 936847139790258212) (lf 103916265447573) (lf 103916265447573)) (lf 7852433477) (lf 3326223)) (node (node (lf 88521223397525) (lf 9371729701549977747484) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221977629) (lf 7305577260705321746440) (lf 35738221977629) (lf 35738221977629)) (lf 15101206689) (lf 3424585))) (node (node (node (lf 1335431) (lf 13087604776) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 139649520484472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 6936669407425293664276) (lf 1630403) (lf 1630403)) (lf 1974481)) (node (node (lf 2195460) (lf 1144021520219095098) (lf 2195460) (lf 2195460)) (node (lf 97318524477583) (lf 1112477078823108628) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695883) (lf 7305793446681575456800) (lf 1695883) (lf 1695883)) (lf 1024117)) (node (node (lf 84122774184073) (lf 12080578612) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515687) (lf 882808893070671932) (lf 1515687) (lf 1515687)) (lf 12618104419007622332438) (lf 3326241)) (node (node (lf 88521357615255) (lf 9372080982320913285148) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 8781370829800298774536) (lf 106115557073053) (lf 106115557073053)) (lf 16443547845) (lf 3391829))) (node (node (node (lf 4630683653) (lf 15033983072) (lf 4630683653) (lf 4630683653)) (node (lf 15503515783) (lf 108863664611398) (lf 15503515783) (lf 15503515783)) (node (lf 98530627489893313900199942) (lf 6936768486617095995412) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023603)) (node (node (lf 5570224147) (lf 86871887822876) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446953) (lf 806241100657721370) (lf 62126769446953) (lf 62126769446953)) (node (lf 909391) (lf 8781541981979301953572) (lf 909391) (lf 909391)) (lf 17114734817)) (node (node (lf 1269787) (lf 15301804132) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 936856486645727300) (lf 8120639541) (lf 8120639541)) (lf 123159665246360) (lf 3211569)) (node (node (lf 35736342732825) (lf 1008900885806055464) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 7674728314962298044424) (lf 4228341791) (lf 4228341791)) (lf 15504023753) (lf 3424613))) (node (node (node (lf 4764852231) (lf 783712106397941788) (lf 4764852231) (lf 4764852231)) (node (lf 97318121808009) (lf 891787497708085256) (lf 97318121808009) (lf 97318121808009)) (node (lf 1477220814650114056) (lf 6936696432321592819738) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 7852433461)) (node (node (lf 117108525703317) (lf 123155906297886) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080969475564863656) (lf 1112497970349654048) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8855446076609906966728) (lf 8781541995173441486908) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3326211)) (node (node (lf 2214830107) (lf 7084306414808068325404) (lf 2214830107) (lf 2214830107)) (node (lf 4094124059) (lf 1112519963803762768) (lf 4094124059) (lf 4094124059)) (lf 6510207007) (lf 3309885)) (node (node (lf 8265006124671624773784) (lf 837761897721184296) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1581121) (lf 7231817309306648477710) (lf 1581121) (lf 1581121)) (lf 24428544100) (lf 3441009)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 125905424130211) (lf 954865387127341114) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953559201) (lf 7231970431693979353102) (lf 12953559201) (lf 12953559201)) (lf 1974385)) (node (node (lf 92919001325703) (lf 1080971124227833896) (lf 92919001325703) (lf 92919001325703)) (node (lf 1433647) (lf 891811142040076302) (lf 1433647) (lf 1433647)) (node (lf 14027399305) (lf 7305649331493499338784) (lf 14027399305) (lf 14027399305)) (lf 8523849851)) (node (node (lf 14429642887) (lf 15436447846) (lf 14429642887) (lf 14429642887)) (node (lf 134702322458773) (lf 1071955128611618852) (lf 134702322458773) (lf 134702322458773)) (lf 14295916741) (lf 3227927)) (node (node (lf 846764701413228692) (lf 8265105201110486532124) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11658630518499585720348) (lf 6051225685288554807304) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 15369789603) (lf 3162443))) (node (node (node (lf 1597587) (lf 13087653934) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 9298113878533520130106) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 6051252713483388846100) (lf 55531042054213) (lf 55531042054213)) (lf 1007715)) (node (node (lf 1216014782356905990) (lf 1135023663659057236) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 131403519221903) (lf 882803943187972116) (lf 131403519221903) (lf 131403519221903)) (node (lf 1794187) (lf 8781541979780278698016) (lf 1794187) (lf 1794187)) (lf 139105000128700)) (node (node (lf 10268893321) (lf 123158187999296) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 936852081955274803) (lf 1466535) (lf 1466535)) (lf 15101255893) (lf 3326245)) (node (node (lf 105014166282383) (lf 8855220868584682405918) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971869) (lf 7674584199774221926408) (lf 139100905971869) (lf 139100905971869)) (lf 1892455) (lf 3178845))) (node (node (node (lf 13221568645) (lf 16107044931) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 806225706286743560) (lf 26940786647049) (lf 26940786647049)) (node (lf 127008023060679) (lf 8781442893991406600212) (lf 127008023060679) (lf 127008023060679)) (lf 1859763)) (node (node (lf 14161240211) (lf 98966515908636) (lf 14161240211) (lf 14161240211)) (node (lf 1369155863667154990) (lf 891811142845382682) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 16040730831) (lf 7674692308155511570480) (lf 16040730831) (lf 16040730831)) (lf 16980517057)) (node (node (lf 1270046982769180699) (lf 16912449656) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 3825541145) (lf 1071964475467087940) (lf 3825541145) (lf 3825541145)) (lf 8389402709) (lf 3424565)) (node (node (lf 10625756950164884652056) (lf 6641611585233067819048) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523341855) (lf 8781587002582412951560) (lf 8523341855) (lf 8523341855)) (lf 16175112393) (lf 3424615))) (node (node (node (lf 11208302727) (lf 954848892238331932) (lf 11208302727) (lf 11208302727)) (node (lf 11342749833) (lf 936823494652878856) (lf 11342749833) (lf 11342749833)) (node (lf 13490512069) (lf 8781370839695903424538) (lf 13490512069) (lf 13490512069)) (lf 16443547861)) (node (node (lf 7822122132367603810436) (lf 98967321215016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 417827) (lf 1112503467907874848) (lf 417827) (lf 417827)) (node (lf 1080987069898670280) (lf 8781587035567761784900) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3227913)) (node (node (lf 1946378261) (lf 783720903631814684) (lf 1946378261) (lf 1946378261)) (node (lf 138001394393243) (lf 6493893499862860808200) (lf 138001394393243) (lf 138001394393243)) (lf 1576329145255379022) (lf 3440961)) (node (node (lf 1335331) (lf 7822284270745919422504) (lf 1335331) (lf 1335331)) (node (lf 96716463925156082222497824) (lf 6051252710184853962766) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1957999) (lf 3391859)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 1080973873275338824) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953460897) (lf 7305793436785970806798) (lf 12953460897) (lf 12953460897)) (lf 7583965233)) (node (node (lf 900803497552822404) (lf 95669055479854) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61027123601455) (lf 936847138313863182) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695949) (lf 7231916398394055458848) (lf 1695949) (lf 1695949)) (lf 16980598971)) (node (node (lf 13745439023113) (lf 17047060606) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 1112496871911751728) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14295802005) (lf 3162395)) (node (node (lf 103364831715476) (lf 9371954881531346681884) (lf 103364831715476) (lf 103364831715476)) (node (lf 106115557187757) (lf 7674539163777948139528) (lf 106115557187757) (lf 106115557187757)) (lf 6778806341) (lf 3342667))) (node (node (node (lf 73733) (lf 12885450816) (lf 73733) (lf 73733)) (node (lf 11342766243) (lf 9298239993616737894484) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 7305631310497920057364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023669)) (node (node (lf 783713206178758790) (lf 11543969816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1071961176731410598) (lf 936847138716516372) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695823) (lf 7305703376888051138596) (lf 1695823) (lf 1695823)) (lf 17114816751)) (node (node (lf 101715094446217) (lf 138552693194836) (lf 101715094446217) (lf 101715094446217)) (node (lf 2023615) (lf 1071960072789655603) (lf 2023615) (lf 2023615)) (lf 15101239497) (lf 3162411)) (node (node (lf 720663361889681550) (lf 9298113863140357341214) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 9298023808194401632412) (lf 7305703361494888349704) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15504007367) (lf 3342685))) (node (node (node (lf 882795696851320965) (lf 16913031292) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 10920724719606218145800) (lf 806234502379896840) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466154191170060422) (lf 7305793440084505690132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389599349)) (node (node (lf 83417800140907063963435012) (lf 123155772080156) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 806241101060374560) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714383) (lf 8781532981377116962864) (lf 16040714383) (lf 16040714383)) (lf 139654890127552)) (node (node (lf 102815008776339) (lf 6420178592157042720796) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 936857582130823238) (lf 12416622761) (lf 12416622761)) (lf 191323345518676) (lf 3522871)) (node (node (lf 106113677910173) (lf 9297942731852075089960) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114341567) (lf 6493920524759159963662) (lf 17114341567) (lf 17114341567)) (lf 131956832239784) (lf 3244397))) (node (node (node (lf 13355835527) (lf 1080949679992627228) (lf 13355835527) (lf 13355835527)) (node (lf 12416524425) (lf 1071931485487259656) (lf 12416524425) (lf 12416524425)) (node (lf 114912455614601) (lf 7305703371390492999706) (lf 114912455614601) (lf 114912455614601)) (lf 2023543)) (node (node (lf 7822230220957885309060) (lf 131952670539816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466531) (lf 806241101328810020) (lf 1466531) (lf 1466531)) (lf 5704933395) (lf 3244301)) (node (node (lf 2214830101) (lf 1026915283510263836) (lf 2214830101) (lf 2214830101)) (node (lf 1126003273486450842) (lf 7674485120582419595272) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1843297) (lf 3195205)) (node (node (lf 11208532131) (lf 9371810772940340330536) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238511067168) (lf 7674566188674247294990) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 13503584177088541540430) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 116559776251988) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 8781541969884674048014) (lf 581699) (lf 581699)) (lf 16175194289)) (node (node (lf 900812294652502148) (lf 125355869110339) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7449600047) (lf 1071955127135223822) (lf 7449600047) (lf 7449600047)) (node (lf 1679499) (lf 7231970441589584003104) (lf 1679499) (lf 1679499)) (lf 16846119099)) (node (node (lf 10330428900450345598996) (lf 102266661453876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516135) (lf 1112503468981616688) (lf 516135) (lf 516135)) (lf 1761367) (lf 3326235)) (node (node (lf 2214846487) (lf 9371972895929856196636) (lf 2214846487) (lf 2214846487)) (node (lf 139100906021021) (lf 6936696422425988169736) (lf 139100906021021) (lf 139100906021021)) (lf 13134604253569890156580) (lf 3293521))) (node (node (node (lf 172037) (lf 14228217940) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 1135033558257041510) (lf 11745419427) (lf 11745419427)) (node (lf 8412634141899923931268) (lf 7231862348601457147924) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007219)) (node (node (lf 7600842271574514024582) (lf 131951596797976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1450033) (lf 1112519959777230868) (lf 1450033) (lf 1450033)) (node (lf 5436465167) (lf 7305793448880598712356) (lf 5436465167) (lf 5436465167)) (lf 1148555360443678910)) (node (node (lf 10805780617) (lf 15033368672) (lf 10805780617) (lf 10805780617)) (node (lf 1515577) (lf 891820490371940420) (lf 1515577) (lf 1515577)) (lf 123159665344712) (lf 3326251)) (node (node (lf 1318945) (lf 783720904437121064) (lf 1318945) (lf 1318945)) (node (lf 4362592303) (lf 7305757404690416893960) (lf 4362592303) (lf 4362592303)) (lf 131407143526599) (lf 3342687))) (node (node (node (lf 2617319431) (lf 711654507528044572) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824393) (lf 882780298319126536) (lf 97318121824393) (lf 97318121824393)) (node (lf 40136939708425) (lf 8781541973183208931348) (lf 40136939708425) (lf 40136939708425)) (lf 8389566565)) (node (node (lf 83418980840616371454885892) (lf 138548935098396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8855301943827497320616) (lf 1112496870838009888) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1513262256791076936) (lf 7305793462074738245692) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 3162371)) (node (node (lf 8043618171440365453450) (lf 9371657643955939688476) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 1071965570952183878) (lf 12416524441) (lf 12416524441)) (lf 1567320846488993820) (lf 3473723)) (node (node (lf 123705863938201) (lf 810740299956912168) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 7674512145478718750734) (lf 12819226783) (lf 12819226783)) (lf 131956697792680) (lf 3211631))) (node (node (node (lf 1122313) (lf 94568603738142) (lf 1122313) (lf 1122313)) (node (lf 19998916654) (lf 806232303759261710) (lf 19998916654) (lf 19998916654)) (node (lf 14027399365) (lf 7305793443383040573466) (lf 14027399365) (lf 14027399365)) (lf 974935)) (node (node (lf 5838725143) (lf 12081004596) (lf 5838725143) (lf 5838725143)) (node (lf 93091568025198314593337380) (lf 882795694904606756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 8043744303020015894674) (lf 3162383)) (node (node (lf 4093911069) (lf 1135001674567352348) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311931) (lf 6051198663690790535176) (lf 68723839311931) (lf 68723839311931)) (lf 6510223393) (lf 3162439)) (node (node (lf 29139809902627) (lf 1080956277599633448) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115691323553) (lf 7305649321597894688782) (lf 106115691323553) (lf 106115691323553)) (lf 140203907735727) (lf 3424633))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 1135006073687605300) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953559225) (lf 7305703364793423233038) (lf 12953559225) (lf 12953559225)) (lf 9372026984762365821102)) (node (node (lf 9740205152082650513412) (lf 810740296400142376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12617908397) (lf 882803942785318926) (lf 12617908397) (lf 12617908397)) (node (lf 13490495625) (lf 8781587012478017601562) (lf 13490495625) (lf 13490495625)) (lf 1693419988264583224)) (node (node (lf 14429642899) (lf 14362706006) (lf 14429642899) (lf 14429642899)) (node (lf 101716973625493) (lf 936838890433151012) (lf 101716973625493) (lf 101716973625493)) (lf 5704818709) (lf 3227925)) (node (node (lf 103914654638235) (lf 9297996768450533867548) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311925) (lf 7674512142180183867400) (lf 68723839311925) (lf 68723839311925)) (lf 6913040483) (lf 3457353))) (node (node (node (lf 1597575) (lf 1409163) (lf 1597575) (lf 1597575)) (node (lf 8412526040113757855876) (lf 1144052855360962684) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 7231817312605183361044) (lf 1728707) (lf 1728707)) (lf 1974449)) (node (node (lf 2195484) (lf 1080969471201927232) (lf 2195484) (lf 2195484)) (node (lf 131403519221927) (lf 806234503185203220) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 7674728328156437577760) (lf 1794243) (lf 1794243)) (lf 1024061)) (node (node (lf 10268893333) (lf 138550545711156) (lf 10268893333) (lf 10268893333)) (node (lf 1515671) (lf 891816085010481203) (lf 1515671) (lf 1515671)) (lf 14430134471) (lf 3178789)) (node (node (lf 88521357615247) (lf 9297915704756752678942) (lf 88521357615247) (lf 88521357615247)) (node (lf 139101174472877) (lf 6493992579054663139336) (lf 139101174472877) (lf 139101174472877)) (lf 16443547813) (lf 3359063))) (node (node (node (lf 4630814725) (lf 15301640259) (lf 4630814725) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 114361222750288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 7231916391796985692180) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056419)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (node (lf 1369129474381430824) (lf 846775146571595802) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 647183) (lf 8781587017975575740452) (lf 647183) (lf 647183)) (lf 17114734785)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543145) (lf 936856482619195460) (lf 4362543145) (lf 4362543145)) (lf 123159531028632) (lf 3309873)) (node (node (lf 53330676293661) (lf 94569275260968) (lf 53330676293661) (lf 53330676293661)) (node (lf 8523341883) (lf 8781532959386884407304) (lf 8523341883) (lf 8523341883)) (lf 15504023721) (lf 3457381))) (node (node (node (lf 4764917767) (lf 878297595318222876) (lf 4764917767) (lf 4764917767)) (node (lf 11879653541) (lf 891811141637423112) (lf 11879653541) (lf 11879653541)) (node (lf 1477224663142137864) (lf 7231844337501482516506) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 16980549861)) (node (node (lf 99516071190661) (lf 139648580960286) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 936836688792412192) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 8781587031169715273788) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3547567)) (node (node (lf 33537319477275) (lf 8264898035527627112476) (lf 33537319477275) (lf 33537319477275)) (node (lf 8254873627) (lf 5682236760618164142088) (lf 8254873627) (lf 8254873627)) (lf 8523620383) (lf 3350935)) (node (node (lf 1008911880453079196) (lf 9297996775047603634216) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738356162593) (lf 7305604285601620901902) (lf 35738356162593) (lf 35738356162593)) (lf 24428642416) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 1135009372222488634) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115288670369) (lf 7305757407988951777294) (lf 106115288670369) (lf 106115288670369)) (lf 7584211025)) (node (node (lf 110512261111943) (lf 92367030345768) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719375) (lf 891790799531458574) (lf 3288719375) (lf 3288719375)) (node (lf 1646729) (lf 7674584212968361459744) (lf 1646729) (lf 1646729)) (lf 8389615675)) (node (node (lf 7895918115861830975622) (lf 16107536496) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 6936804533563976614036) (lf 846775148047990832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14295916693) (lf 3375385)) (node (node (lf 87971467575444) (lf 963856090218020892) (lf 87971467575444) (lf 87971467575444)) (node (lf 11658900734477227950108) (lf 6493947543058389352456) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 15504007331) (lf 3195211))) (node (node (node (lf 1597603) (lf 12080144436) (lf 1597603) (lf 1597603)) (node (lf 6912548903) (lf 9298239979323086733370) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 6493974571253223391252) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 1007699)) (node (node (lf 1216014783430647814) (lf 1135023667417153620) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 131403384938639) (lf 1112496870032703508) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925259) (lf 8781587015776552484896) (lf 1925259) (lf 1925259)) (lf 2089087)) (node (node (lf 88520954912905) (lf 131954818023496) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466519) (lf 936852088599216188) (lf 1466519) (lf 1466519)) (lf 14430150809) (lf 3375401)) (node (node (lf 87421577519247) (lf 9297942726354516951070) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 8781388844198808289288) (lf 139100905906333) (lf 139100905906333)) (lf 13208400242012121219110) (lf 3195229))) (node (node (node (lf 11074183301) (lf 16107724912) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 806229004821676040) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466157489772093634) (lf 7231970434992514236436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1728691)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 1369155863667154984) (lf 936847139119169562) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14027448463) (lf 8781496952580097933360) (lf 14027448463) (lf 14027448463)) (lf 16980385985)) (node (node (lf 1270046982634954770) (lf 17046683768) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8120639529) (lf 1112519962998456388) (lf 8120639529) (lf 8120639529)) (lf 6510256157) (lf 3359031)) (node (node (lf 10625756967207516225564) (lf 6862972514117985091624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575611) (lf 5682263785514463297550) (lf 12953575611) (lf 12953575611)) (lf 16175112361) (lf 3457383))) (node (node (node (lf 13355786375) (lf 954870333855924252) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 936847137911209992) (lf 101716705222793) (lf 101716705222793)) (node (lf 110514274869385) (lf 7674584209669826576410) (lf 110514274869385) (lf 110514274869385)) (lf 16443547829)) (node (node (lf 7822230220957885309074) (lf 102265856147496) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 417811) (lf 1071944679626792992) (lf 417811) (lf 417811)) (node (lf 1080987069898653896) (lf 8781587036667273412678) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 3326217)) (node (node (lf 4093878299) (lf 837764099160358940) (lf 4093878299) (lf 4093878299)) (node (lf 855787295844221082) (lf 6936615357632695353352) (lf 855787295844221082) (lf 855787295844221082)) (lf 1576312651909808158) (lf 3522881)) (node (node (lf 303139) (lf 8265006128515753967656) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 6493974567954688507918) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 69826572574823) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (node (lf 125905424130181) (lf 109962706485320) (lf 125905424130181) (lf 125905424130181)) (node (lf 7121298999747529801888) (lf 7674728318260832927758) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1657386792661942320)) (node (node (lf 900812293645844612) (lf 105564659540032) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060943) (lf 936826795805245454) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679555) (lf 7305703374689027883040) (lf 1679555) (lf 1679555)) (lf 17114816731)) (node (node (lf 18143619768329) (lf 98967723868206) (lf 18143619768329) (lf 18143619768329)) (node (lf 466995) (lf 891811144321777712) (lf 466995) (lf 466995)) (lf 16443416725) (lf 3195163)) (node (node (lf 1302559) (lf 8855464061865049227292) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 8781343808202534502408) (lf 103916399665325) (lf 103916399665325)) (lf 7852564549) (lf 3178833))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (node (lf 11745435815) (lf 9372026969911710318676) (lf 11745435815) (lf 11745435815)) (node (lf 125908377182341) (lf 7674566191972782178324) (lf 125908377182341) (lf 125908377182341)) (lf 2056437)) (node (node (lf 927828394254614662) (lf 102264782405656) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1071953480082833550) (lf 936830094340128788) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465223) (lf 7674638258362913259556) (lf 5436465223) (lf 5436465223)) (lf 17114816703)) (node (node (lf 10268876937) (lf 123159664394326) (lf 10268876937) (lf 10268876937)) (node (lf 1368215) (lf 1071960077420576828) (lf 1368215) (lf 1368215)) (lf 15101239449) (lf 3195179)) (node (node (lf 855771900802187414) (lf 9298194927933650157598) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 9298023808193998979228) (lf 7674638242969750470664) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040911047) (lf 3162463))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 1112479277041090568) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466157489704943750) (lf 7674728321559367811092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8121131109)) (node (node (lf 83418980732527781374738436) (lf 125354795368476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 1112485875721568288) (lf 106114751783081) (lf 106114751783081)) (node (lf 1712209) (lf 7674737344151785357360) (lf 1712209) (lf 1712209)) (lf 139654889996480)) (node (node (lf 6862900449933387776138) (lf 7895918118056491204636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 1112503470458011718) (lf 12416622745) (lf 12416622745)) (lf 191321466372124) (lf 3359035)) (node (node (lf 123705863954589) (lf 6862999535715749363752) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 6936642382528994508814) (lf 12819325103) (lf 12819325103)) (lf 1080990369708572840) (lf 3260781))) (node (node (node (lf 13355901063) (lf 85771236081692) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 1071955126732570632) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1646791) (lf 7674638252865355120666) (lf 1646791) (lf 1646791)) (lf 991351)) (node (node (lf 1677910035) (lf 11275272232) (lf 1677910035) (lf 1677910035)) (node (lf 1466515) (lf 846775147242684452) (lf 1466515) (lf 1466515)) (lf 12470386349580669698066) (lf 3260685)) (node (node (lf 2214830101) (lf 1035922482765021212) (lf 2214830101) (lf 2214830101)) (node (lf 1548349) (lf 8781289765007005958152) (lf 1548349) (lf 1548349)) (lf 794705) (lf 3227973)) (node (node (lf 15235063971) (lf 9298113868637915480104) (lf 15235063971) (lf 15235063971)) (node (lf 11806208974138999439392) (lf 8781370833098833657870) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 13503521126143398363182) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 1144030865128407124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 680003) (lf 8781587005880947834894) (lf 680003) (lf 680003)) (lf 16175194321)) (node (node (lf 1171595) (lf 131952939196528) (lf 1171595) (lf 1171595)) (node (lf 7449468943) (lf 1112519959374577678) (lf 7449468943) (lf 7449468943)) (node (lf 1695939) (lf 7305757417884556427296) (lf 1695939) (lf 1695939)) (lf 9372081034554964132026)) (node (node (lf 10330428896601853558792) (lf 123157382692916) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93696104730989123072213014) (lf 1071953475719815216) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 5839151175) (lf 3178785)) (node (node (lf 2214846479) (lf 9298239962830412316700) (lf 2214846479) (lf 2214846479)) (node (lf 106115557138605) (lf 7231844327605877866504) (lf 106115557138605) (lf 106115557138605)) (lf 15369789637) (lf 3342673))) (node (node (node (lf 303109) (lf 14228676692) (lf 303109) (lf 303109)) (node (lf 15503515811) (lf 1135039055815180400) (lf 15503515811) (lf 15503515811)) (node (lf 8412670170696942895236) (lf 7305649324896429572116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056439)) (node (node (lf 1204243) (lf 10201530392) (lf 1204243) (lf 1204243)) (node (lf 35737416622121) (lf 806232304564568090) (lf 35737416622121) (lf 35737416622121)) (node (lf 647239) (lf 7674728330355460833316) (lf 647239) (lf 647239)) (lf 17114833137)) (node (node (lf 12416458905) (lf 138553498501216) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 891820486345408580) (lf 4362543157) (lf 4362543157)) (lf 1008923978503880856) (lf 3440943)) (node (node (lf 35736342749209) (lf 810742502201393192) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 7674692286165279014920) (lf 4362592287) (lf 4362592287)) (lf 131407143297191) (lf 3514795))) (node (node (node (lf 4764803079) (lf 756690508633669660) (lf 4764803079) (lf 4764803079)) (node (lf 11879653543) (lf 882803942382665736) (lf 11879653543) (lf 11879653543)) (node (lf 44535120453641) (lf 8781587009179482718228) (lf 44535120453641) (lf 44535120453641)) (lf 8389566549)) (node (node (lf 83418980840616371656237060) (lf 139648446742556) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1080961229026328744) (lf 891800691847618592) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1513271052884099144) (lf 7674728343549600366652) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 3227907)) (node (node (lf 8043618172539877081226) (lf 774711505353768988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864792845361676440) (lf 1112519963132674118) (lf 864792845361676440) (lf 864792845361676440)) (lf 8523620439) (lf 3522875)) (node (node (lf 123708011454617) (lf 9297969753449839362088) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 8781316789903305113614) (lf 17114325167) (lf 17114325167)) (lf 16040943843) (lf 3285391))) (node (node (node (lf 40134925950983) (lf 1080950779504255006) (lf 40134925950983) (lf 40134925950983)) (node (lf 19998916642) (lf 738668407637180430) (lf 19998916642) (lf 19998916642)) (node (lf 14027399365) (lf 7674728324857902694426) (lf 14027399365) (lf 14027399365)) (lf 2089207)) (node (node (lf 84023517438318590189256710) (lf 12483657786) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337364) (lf 1112496871106445348) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1744981) (lf 3211535)) (node (node (lf 4093878293) (lf 1144008873822109724) (lf 4093878293) (lf 4093878293)) (node (lf 33539064504349) (lf 6493920521460625080328) (lf 33539064504349) (lf 33539064504349)) (lf 1843409) (lf 3211591)) (node (node (lf 55528894308389) (lf 1134999473396580392) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575601) (lf 7674584203072756809742) (lf 12953575601) (lf 12953575601)) (lf 140203773452463) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p30295 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x393e17c80f0892312fc2484e4d8b52088a725c13d03d1392609981e28f9b1ffc3e64e4589f2194271cc11101a9383630c86d48fdb1fb43194a31829e003c13f493b804a08823e9c02504391bee36889788923383471c87d30df6161425a8da30b0a12cc66e84c519ca187c2768459008202946c884908df71f4c71c857f193e05ec05386f90f761f642f286fb0ece1ed47228cdd0c4a15e42ab842d091228c2248c4910862153449d47d39c7212e4671408b8fa620243cc4089811600040444e47891213b2722c4b50c4a12cc23e84e49c871bdc39181d08f0b1ffc3c24e4181ba1c1e3fb870686e30bcc1b84e3f8c321b4a71ec0691a911c963b387249c7717842ef86509c731a9c7064e37813e02ea71ac3e9039d38ce00b8025050e0882718c423009a121421e4e2f8c32243a3d2c4b9098a33ba388c7110f4938367068de9098e303a715c4b91c5538b608880ec9c57131c60d4e298d2a0dc2713c4290ca11d864f3837913bd0d6e1ad84168e6b1cd440387609c4b03c417c82089c470c1c0784e219a7e1f4270fc12f012938762bc85589c1b12d46f48e0d1bea179c5de80050fa201a44038d490e6a386e146827a8fbf13fc2ad47638fbe1d8a70cc7670df5385e30c86b50c0d1c8e3ef87229c2b1d141664e138e6a201c3a14e1190121eba707c09f00d202da706c0351be9382e0bc80a69c1300d40524e07893612542db8e058c3a18126cec16b1b39380e17c82229c0300d40434dff82ca372c0618d968e331f7c38c4dfd809a02626fdc6a90d5619426fcc06f08de114a6fbc1fb050937d66ee80a49be704cc6f8c51501d937be3508dea9bd31a9c6f44ded82661454064805101d937ae30c86da9bd3060c2f38de79a0e029a6f2cdc10f65378e20084130675378624b849d1bbf0bdc17a80309bbb341c2f34ddb849a08026ecc5b708da114a6ebc6db0bfa1b5a6eac36511fd374e3dd87469ba31ed42ab4d938082364a6e7cdcd04c20cea6e6c275026a02626e5c03d02ea028a6e4c1ab035a0cea6e3c22f19e1371601e80a91b87341c2f24dc18f761f626dfc053087d36f60268485087d36ee34686790be21aca6dcc2f101c60d5c189436f85e60dba6dbc5830db536d60f78d049b6716a41424db1814a36be37d87670f2b1e542494dad8eea1e626d5c0411b5302946d3c4dd1b4b1bec3b3879e86df0f641b74da38912139a413c0a50dea021c376c7f70dd906d60da840d050e209a6bdc2b3048618020dac821013e2fbc0508c63034606d2406cd7b1019368640487d286d335b417f414785d6051c1b44be385d60da2410cbe3037a06d6050809f036a2082407c80f10192f8e050809f0336067c5f14d9f8346052a6cec0c30295366e6c880a48eeb20243ba4d998c3613926cbc14b1b2b1c543784d93814610c46c8c6fb0ece1dea6c7cd0f0159363609b80948e9b1ffc3a64d8b81a60bfa3abc80f0ead1a2633b8688984f05c46134d8982e22e2a16bc3d105ad03f607e84f30a4906e60dc82fe85af08dc16b82b29b0f04f404a4d7385d2196c6b94d85827a07926b9c677068a35ca6c1c13301d536061ef86049a3f094c18f8d1f0e5d0bfe17482fe9aff202c3d24d7d85e20e8c1a9866b062535ee40787f89aef0d3c33b8d768e9f35d412a47318fd21cc2374c31f0e9e1ba43fc86869af31db43fec7ff0ff935c605082f31ae135de12a86871aeb1cc43f488009ae71a1c17e81b98e961fea0dac1b5066606e2612c1cd0de61dbe40487208e2705c461246e78dce1dba090c713024135c61e7836e8f9f1fa43e7471190161c423f5c6e90fd618ca6b7c74b0e2135b63b5874b90161d2a6b5c6e90e9e0c7a6b4c7690f93203c3e447138e261ffc3b647e78fd21f9a6b3c17b18413566324833a8033008400c8d589acb19bc18a4d63827a02626b0c45b14cd357e179867f0d321942188c2f106210c5617883149abb04dc04c4d5b891e025a6acc48f01311c3e3e4880f0e1d1e9e3e4880f0e5d0ae640787a6856f0adc19882b8848f07d412347098fbe1c226abc2f306e218fc19d430f85e20c3a6aac96513b20dfc4f04d5385e60dba6a8c6690d59345e24980a91a2e1e326a7c6b90db1353620883ff0675352e3ea87778fee1dda39fc2a3063e1cfc3ff875088a7109422947418fd21d026a4c09f0171351e01f80a50596351637988090e89350e04f80b70172025c04a810b07ba35061ae8d009a7f201c39a46e1814a1bd43708777086534f60538d3b8ab234e637b87b18fbe1ec269bc41b0b3610ca69ac41b0b36011c219473b847e08f430246e38dc61cea699c12f01d534c63bc872b8f761caa39bc8090e6d34be14b80ae9a5b02bc684cd090e6d34ae26784e89a0b00fc68280a49a53133430d84e89a4f011c126845d00be021a692c29104f5348e13980968efb201c3be4d218c22179268fc80f0e9d347613280969a3704640e64d198e6a345e40386f09a2b01940574d1384da025a688c4cd09d1343e3788d0d900e1bf2094c12906751c5640387149a171c5c684c8090dfd341e3ec87bb0df134161028d038dea1ca63fb872889df133c05c44ed89da12542774d018d0208ec19d4cff89aa02f267ec39d0329085e1068217006133ee1df81c307e933e633f85ff19ef090c2e04cf584e2097c19d4cf3867e0de41f74cf18b0e16ba342c6770d09) (ReplayFast.packedGroup 6 0x3afc0ab80ed01d61a742a48519060e19440fb80311a3e0f3c0f04ec3830200f40544e998b721812748c1851d31392e283843490ff21fc66686f11a1a38643ca800d100d21fe72582bd0df2370470c81bd165a2cc42f285e70cba1a8c20a86210f2a108420f887f114e18cc1df86e707e5392e6738e4b032e3a447618ccd052e029405880071d913b0e7488b2f16663b0c0b08171030231e462981a9034a03247048bbf1d9a04bc024825d0fa2024c04d85e500da3a2465d859b090e337a744c04f1d113b0e7488ebd015200f4020803f18a6337c65d812f1d853b563f085f69d23065c3788e911a1a3334769ceb31d9a3b4663c8ecf82e23b12766cb2f166606a40d2825d0e1a106c20e8cdf19c60134037846f012d3b1638a8ec50295392e6738e4b199a0a5c74880a51d97000400380af1d931d4c37f4e4b8b06392a763c4ff0aad3b16008870c9d870994758c4870135392e7258eb09cfb1abc2fa4e4b9cfa338c0b08e4b1d7a01bc0548033007a00fc6298cbb1d8304bc13280929c97339c37884151c9634347514e7d9cfa3ac275fc0c902b139f65978b3302c23ae475e80a9006600f401f8c53197604bc13281e901260ff473e4ebd977e3aee01a80a29d7310746d74dcf9b9e02ea75bc2ad1a913a5e74b8ccc9d6b13442db86049d672efc02c80ac9d6310540f34eaf824604c419d4ead89a21142755c5a10b661642754c2ad1d4f135471b4ea580b23a0a751cbbf1d43016414f80ae9d3f01640574e9d80261e5274dc4d300ea02f274cc0c901d93a5e14780b09d2b0a3c13e4e9384da0262748c6f11a1a0a5c0578e79801a1c32729c69907b60dc2714c2971a29385e0d18d9f001202b26ecc2970bf1373e03a85b71b9b11dc2294dc78b6e114a6d1c41b083a337c671826f80ea1dc212ec25d04de0cea6cbc4d300ea02da6a1c41d0e1933ce0578cf1801609ea405cd0d04630a3c68a422b846208ac16548099a1a0164403c28f015d1ffe25a8e37016e0ab403a8ce70982338a3ecc0350fb11fde0248dce8feb01a46a146e180821b823f9c03d1b2d1ebe25b87ae8ad712dc2b547f1883639e23f7c4d51ca51fb62bf8da28fd3178470b47c78092373207ec67d01f91f1633d8dc68f8719ec67845b18cf616c22d7c67b0b5d10c620d8430886b106c21a442f883610ba219c41b08651a1e33b86868a4b19f429246b38cf21aca225c41d0895112620e8448888f107422342fd85d20bf2180c2e90601111620e84448f830eec67947bf85e638a23b8c4d11bb11d7e3b8875e8e671dc4399478f8ffe1e3a372c7ff0dc91d9e3ff87c4802b1d9c00a473d8ece1cf2396c7670e591c763b3871c8e171d9c38547058ece1c123a9c8090ea51e263df87888f771fa43e347878fd21e1a3dbc80b0fd91e8640587c28eb3202c3ac47658f761d9207fc7f701fd1b7e3fb86de89ef201c27b470d900e1c3236ec8070db91e4e40387b68c671fd431947918fe618ca3c7c7ef0c651e363f886328b131f042c444f78f4213da249c79109251d4e3c784928ea31e4c249470d8f1a124a18fc753063d1b963a8831e81ff1c3407f40158dca005236fc6df00291b7636e80149a2b130c68a4e8f809a10f26dec4231b7936ee1e58dba9b7f108c6df415b8142056a0abc0a102ad0576050815c82bf02840af4457884a115a227c425089d02d604f80b499ff027c67f40bd813e02f235ec67f0d790566050815889fb109c27e443b884610ea189c2f1062533de3408cf68b831a042e04455884a1152228c42508a1164621485908873108c21c443f884610fa21ec423087907e617a81f8816f027c05b44ef813e13ba295c6830a5502e626a80b89d1b133c7074d9782d6030c6cb80a89d1701bc097804908f20252744c33b02620c1c0754e878eea1baa742c6270db11bf601a8059014a1bc440386fd1d07068c0564e81854a0cea3f0c7bb0fc139fe2cf85a50ca107f60fe80d48de720243794e7d881e347a04ec48f013939ee032841d0dd61bfc3bf8085010e02b4057844501f60f2411687d89cf301042cd86e08de71bcc0524d1f80d6347a73bc3fd1bab0aac1714d1f80da0cea3ecce01010a0d3468f47a78f4e094a3d9cd4b0bc91ebe01a87ae8ddf1d9c37747af8ad61e6472f80a28ad7117c26f409d827a09cc04dc09b002e02722b2c6a70ab10dd602f8e00817702ec1ba84bf19c50dd630a84908177124425c87a5017612fc2b281a7190612d43068b5306ea0af41438dd48acb1a9c15e828711c2244c2b2856b12121b0448a422784d60cea10fc227003a087a05cc09f00e60abc05c474786ca28c205dc4bf01750e4633386ac817712e435384b5195615e41f4817d0ab21ecc3d787bb10121f643a387650e4217a41c880bb032e38d273ac1af067502ee17c8593013e02ec05b828d002e0094163824903fe088c6614e73801e053a1bacd5306ea178472947a5897e1e92738c48f012937966f285e89cdf09d419d4e6d82f205bc6354e6b851a0b1a3aac31f0ee21d5238bc8090e2d39a640987fd0d091dbe3b787ae9a83151c2ee8d410ba5399e2ee85db0b161702732c423096610ea731c17b02e23192730c6eb1cbf20243794e5d89fe151a72dc42300a610f272cc5850c3e391a72bc48d09d9395635385e69a8b35141664e538d720ac43034e518e8a0b3a1b9c2f306e5)) (q (ReplayFast.packedGroup 6 0x170c3054f8386c207b47be4f818272049c19d4f7b818a32840bd8f7a9eff0d847bec27f1a32029a7bdc065018a32842418cdf00823de67b880a28e033d840e687230e013dde0248d5c9eeb012c04a4f7380f20cea7b8c6f11a1a3d862638f609edf030c06b4f6d80ca130c7b04f6b80ca130c0cc81651ed302b468780a29ecf147422585ad0bb13d961ec87be9ec7028c3788d0d1ec3067c0564f5f88ee338a7aec05901093d0e7a180a29eb704640424f598b263b6a6e3c4d11b8d3d5e1478ec09eab36447254f538e121bda7a8c04110153d3e28e84ff0a853d3620d8f249e97068c3f94eef80963bba7a4c0a1019203ac10580309e8f03ac33880ec9e8b135405c8dc91c1d3ade26a8eb69e87364421946f38de61bfa6cfc0c302d6367a405c80b014912460f784909e8336bc7044f3f8ea61ee26f8c0511be13cf62da85d29d07131c7414f3b83ee16d42c840f584ce1772077c0f5003603ba79cc24d1e6f38247308e009e6b04fc0f54f33834e02f2798c5490ca13cbe75482ad017206b40d58dc919ea103c1714f2d883a3c9462984c1019231e4795c1711a2d1b960d386e49e530f5c3df4f239e46028a793ce610145349e6938e611c113c960c085071b2537ce0288df29e471bd437680849e43382478fc6f11a1a3a82405c80b0de13c766878d149ddb01347764f1b890a025278cc069090e361a679c6f90de21b8c6868cf29e2f00fc0f780a91e2b34646924f13809a04f47764f118556181a787c50708613c3611886ff1cbe029a785c0a91dff386477f4f098ee2339a783c6f101513c162c18f038db61b6434986bc87b70f6c34c86bc9e03339c77fc41b098a1e5277ec4c71d3d3a862648ea08f9f1f3c18f4efb816e01c419d4ef9890610f227bc4c909ed3bde28685130ca104a609d81289deb1dec779ce1901453aae02685151d553bc623685a908793bbe1368092944701145114eed88de01bc04a4eeb800a09ea774c1331dcf160c2a34ee586760426082810900613b8e38c870101593b8612482e29dbf16dc2e94edb8d4217a276ccd0904f53b462c181e29d9f008c04a4ec183de09ea325c64b0b553ace2db844e8ee71c343b94eab890a10ea751c06f00613a761478e9d0dfe02ba74ec737051e1d4c74bc01304f53a5600a87949a5b0a3c6968e949d1304f404d4dcf83de1ffe3ff827a9b47160c0f34d698f5a155a6a5cd1f0125288e2f28d4b1c951ffe39e87948ecf1c343e8452188361e5227bc0591a5d031627b84b5018a131c2908c10818b031427b876719ce12d42638c111d52373c66647678c22132466687ff182117e60b880a689ef17e47618c5309ee2cbc5998e091d1117e627b81970de23a5c60881a71da113de2fc876709aa383c5df8e0909ee1bc23b3c5f9165e2ccc3b38e091d862efc6298049025e029c0b0817118f23afc06484ab0a92152c07680eb0ce21944052803f197626a60fb8eaa90ff160c2a247678dee1ec437c8dc10de217e475c8ce30e1a106c66f87670bd221fc27f855b03021454629487f8b261f363b8846d002e10fa3b3c6f10bf2304475c8ce30e1a106c66f841f0842004c68686f90dc62cb459886a30d4a18cc3af887f177e3acc74f87cd079205c43b3487f80de1dc23e6c6f118221c34686807d1d3e3acc1e48b31165a107c21086a30d4a18cc3af801100261bc438a86f90dc6367c3b3cbe304fd1b960c28ebe8bf303145978b3319ce184466684150bf23a747618c531d8202a40b0817103c231e475f84a1016e38dc03982a91d5d17e60628ce70c22333420a85f91c123b0c5df8c5304e604bc0f0809b02c2121c054804119bd17e606286f11a1a30446738611199a17e41468e9f013a2efa2fcc6f11a1a304420a8ce70c1a3a8c2cac27305c5124614f827a818b21fc60880c5096a1244290c1a718f212fc0b88ce300ea029c0d38c79032e1be437886e30e2a052c00785019c363522248c0c5096a21fc60881bd0ffe383c6668bbf0922382422080750df202f46e08dd30dc60a342f282cb059a0944125850119ce18643b885b7050e26a466f8a2304fa0f142ca85b11ad20fc2280c4c5018b21fc60880c5032e069c63c81711d9e1bc405340c590fe304476c8ccd018a3b0c7048c53177e383c0348049025e135426980b5012a024c6738ce3051a092420e8edd0ea21f443a187e10bce0b242fc86a107ca1abc2e886d4818b21fc60886f1018a339c27bcda30e19031637c8dc10de2304476c8ccd037a2cb459885e70bca1a8c3528edd1c1e2efc062828d1db602f2062c6f90fc2374c37885f90bee0b2c166858704a2092c12683c107e21db43e687670f1e1b942d8859d083e1404062852109ed3b6e60886f100ea3b6a76ec4d31db7350c6714ed99d3a3b0c6298ec1015205840b88c7901923afc0ab84a10d3a38dc76bc2a906e13b060198035007e2efc65d80691d813a7637c8e190dc63b5c1468e9d04f53b5e05a807519c610743ca4ed389a601d414680bc90ff131c5978b3310fe3a5c7618e0918a63a265df8049014a029c020803f02c205c466f8cbb18f2108c05081a9034a0324744806d03ea00c274bc1970de234347698e968a2314443284ed3832e34347694ecd882a1884171487f965e2ccc43f8e09177e3b0c6298049025e02940538041007e05840b88cdf197631e421180a10192) (ReplayFast.packedGroup 6 0x1fd6269806f08a61fd42284d5d80de35727c1c00f04f534be2648d2e9ebf0d143434f5b853e3452787c337056930462628c109dbb3b7406b4e87808a017c22e8e869e0311dc6e34edd80120212743cf5b1d0e3a4a763c3d902b93a4e0228f0e9cdf067c2bc8700994338445974c118f62124a4c4cb2f1ec21c143da47ab8bee1f84381419188d610ea062c0c5194205ec0c8458f847e163c0fc41918f5630444c484d30321386e2cd8d209abb11ec6e34989818a32840bd89890321338e05f8f989977065c75f4989896a338c20e8cbb1311337e12482f9040132ee01f8d16832326240f78989007e1eac608819100d235240548d191c3531e61308e6e98a70504096833a93130314650817b0f5630440c88cbb1312314c63c80c9018a328402580691aba029c37b87b1084a027c01881370132082c2bc8ec701e1314e65d80c51942314c0ba8d5d1b961bdc3d885790aae13fc2838f9f19bd31e663c8191026e35743d58c11032232ec02580691d253a06262870c9abb064423c898898f303146508c7902ca314c0618dcb0de21c547cc4bbf816e2efc6a44ccd86ae0c4a4c4c1911976012c3d58c1100d2262466f8ccd1d02357402081911976012c3d58c1100d203146508c5302ea372c37886f50dee1c1c3bb8723032a392c2c9826d013204447808f0902ae3b740ac80bd0a960f5c1b84f09805602fc11182f901a93a0665d8ccd1312337c740819100961eac60880691abb09b46ae4e81818a328463c81650082028c378871518a638960618f9899cf0abc158833a999b123c0c84bbf87ba3a024c4cce3083a06443d58c11018a32840bd89891666333405d8daf014d2cce02580691a392cbe2bc8556931312140c8469b8962057434d837092a31bac72f8eba83232efc01a80c519421eac6088f5f02f6028c378879312a2064466f845d19c6134c03a8451165e371c28e819719ce15e47d0419192a226245df8035018a32840bd80a30de21e4c7af87ab1822064467184d300ea114428e8579165e065c2b784c51e112cbe3d58c1100ea134c4c48bbf006a0314650817b01461be437180bd03fb07bc70d4191806a0314650817b01461bdc39186f90e56107402f819103fa314c28a8051019210ec21f84990b261a747808f8902bd1a7608880811c4907f601a80c5194205ec05186f70e461bd438386ed0de21eac6088b2f1666033c08c8195010609340fe8ccd017e3c040ac815709321a7479684a1002e3b5c05e4f2d887610f42cf8ef69e0303146508197166315e40e6419180be107401a80c5194205ec05186f50e0e1bb437886f90e5631e40c88f9b1e02314c028843f0b262cc405f800f01e63c9617c82069e03017c20e8119018607f4041495193122efc7af89510fe2337a4a8c035018a32840bd80a30dee1ec439186f10e2a1be439587ab1822027c2118f0119c6134c03a84510af225442ab8c5309fe014421d843f0932164c79280c9006207b47c1820702be0be40cb80f102220732792c0c5194205ec63c81911f393c0601a80c5194205ec05186f50dda1bc43be86f91b82017c1ba8f5b010a092462981110a2a014421f85930a86147422485ad0bca388e30685da93131eac6088cbb1312337c71180751f1a338a18fc7bb063d388e65d898919be2efc01a80c5194205ec0518e191ebe3c0465d898919be106c7968bbf006a0314650817b01461bdc39186f50eee3d7c3d58c11013e2cbc59984311e4a13fc62980c9009e3e4c671842509a61144018852903ea15e46cb804f0192065c0d881cd067604447114f9399763e4c4c4cbbf018a32840bd8f5f1e5a014c01a80c51942028c37a87070b5236fc21e84ff0a2a12640ca8c530232035c05f800f1efe05724a8c0cf023206544a8853113113e8e10780309f4313142b74f2d9ebe2efc3d58c111f42337c7d1807519c611747964fa3806a0314650817b014638647d18f0188ba338c6e38f009f47106c062819118f200d4650817b01461bdc39186f50eee1bc438a84311e4a13fc629804f1f393e860628c79177e00d4650817b01461bd43838f5f1f363e7e2d48dbe9f3b0314650857903363e646ce81cd017e38b46294f9b818a328427f851518a604647b74dff833637fa3afc75f0c653e660cd814a9f2b15d42a341fd83fa1b72793c1751e4e3d6a7afcf951ebd3e5e09c8e229f2b120c7c9cf8d19bd3e461588e369dbb1eac60884b51db93e365df8035018a32840bd80a3083638647c64f8f80e201cc19d4f8d897e1e52796c41b018a32847928c530fe232ec027803502f6028c37a86ed00be02140888d9309fe1bc438a87ab182231e40c880ed004602fc796814b19ce065c7c2c4d5016d39d60d88e748f4f08bc3d387c49ef705ec0518ebd8de234347b64b3183de1b72596c51508751eae0628ca102f63dec67184770f56372c0518ebd18a600fc03781371f091eae0628ca102f63dec5968b310de21bdc68687930e461ec4263819f0af23d842b78573016207340e7855700c601841e5834909e61d543d585249f1701647b04ee383323b8c0a54f8983de3dfa7bdcf7b00ca130c20e80c5194205ec7c48005006600d401e8041007e2efc6298cdf197604dc75585151eea126401180ed03223dfc0af81971d9202b27c4c065018a32847bcc17b1ef13e1e01282229f0b3dd465d460b8c0e))) (q (q (ReplayFast.packedGroup 6 0x125405b502f87ba40ba6c6c0491b19431e863856ea1e70d7419d50f182f6029a877c04b060609a410e50ed85960d1c16650eb89f214aa874c0950ba2024a873c1ef1a490b3e12682ce80bb0bfc33286610ab5016e02d805ca1cb01d401850e38232093404150e19a1a1e5c85a4ea5898e3a927e5c8071f960b2a86fc57d09c1346e0bb8d1a9fa7017c22f8fd2a1bb134c03a8d9708a2436e0cb90d98a3a15ba273c58109cd3f4e7e9856a861f0d5c18750d780de025a86ac11103a1434e2548030a1a30ab480250cf826e026a49dc017127543362608abca19717dc39e87e2a19301bc22950c78f7a1c140564d198922346476150c5897a016426f8fd39fa6021a861c45f0ad63f4c1ba44ef80d213ba38dc6ff1cbe3b0a0a7c011029e0d9438d81738dc609fa0a7c36502e6053a860c30b043942fe03a8dc684b309640fa821ca17b3f9c85dce5f21731e6485a50b7a04a3b0a85ac577216712e427050b18972137a857c04d087d0c061a28300a15b1a9c6ee50ab85d60f143aa50a9845e16c62c385b09c0b13541568e04a14f135403a85bd08a5429625d860f09c1396e2598e5aa14712ec26f4a3186ca124c3a887190dc628c2850c169029542760be85790ac9413604585e4886301042184f9b8f2634342bc8f61033e015c7cd4abd80be111a3fac7f5097e31723fac4b918be2aec2638bdf157a11d43fa8033009a012c62c8c43213a166c05486f91b8217943068ef38afe13b255ecabd1712131c5ef8035213a3bcc27f84b918be155c2ba84710c4a13b255ec4c717be01d425a84b918be11c42298abd18b212cc21c85c309d12af62638bdf1b2e12d403a8d4907ba12e462f847108a214a42298243032e149c84e84b918be2aec55e90a1187216047f1904ca14312e462f857920621bdc39181cd0222427e2bf8546a13b05ec0b88c391856426e0d38d96a13305ec84bc5591de73bcc3da40cd819a13f284ac17b207f40fc053509388da396a7b9c0771ee5424601e80a31b4a4162847ce170de14236265852aa11720143435089826e151a843c05f08ba021202ec05d1ad54216015801d01e1420e1298d750d0d4026180874b0ff640226d3cda701451ba612586e8a10301d426984509d671344759507f88c2137283ec0171f0d41ee31485dca0f311dc2ee5077809e03c40158222a0eb06640a5444589861112839c4bd09b9284e32c86869413030c01e9067029d281603a8dcc9407280c5098a0706f2283a501ca0314120e045024a0386fa0e1c501506581d24192838c041014941be25e80aea0db016402f8a8ca0d718642ee4e178e2a34342638e16a0d3397c3cc84de9e8701047a14107820e00c2833c7190dee02a2832c6710629418e25e80b0a0c312f426f505f8cb63d7a82ec48f0a89416e0208d9b0861416625b84dea0af1a0433f8600a0ab0164043505380ee114a828c04f01d51b8620d86e0895b129c256832f00f6377a827cd1f01314136295844d889a151a6ccc4cd1b31412e25d870ca09318542704d8f80b2363a271c4e30bca11642c9843ea08f0e5c0ae50458c22179a821c171029541060c08ec3207f34e42ab503da046116c749c7990eea3a4a81dc4b90ea540e60328446a06f0f7415a503582ca029a819c17b039a1c8438f901f9cbe343480f80a2a06301047f2502f812a025c11b8c529bbb3774054444580ca1112816c04d08de1fd2815c6a70ab540a62c1840d03d5409e098840f03d540966d284e0a047116c7eb4135826a0c1407550218df21c0c052901f800202b280ec05f0889406e02080a2a033106c02090178302345a80ac4d51a9135be1808d6f023d404e32b86849aef02046bb423d8062377c11e833a87970f2c3595011802e0094112500f856206b471b500d88b61372805c41b08c21b82804c65b0d0d401e3488be2a00b01d42698d48a0071a3435950018cbe0d241c38d8a9fff0f041f84ffd877e0fc27fdc4b31d1d3fe61d68db89fef0efc7fac34b0d0e35e41f845418b06150269bc6150ad51e7e25e84df0f3e02ba1a6c6f51cbe1ddc69b834d08653fce01f80a49fe300040514fef87c21af27f6cd0f1eb53cbe03280ac9d8f010420d8db08f4f1e5c20d870c8ee71dcc74946eb8e1a1f442f3434d80be1bac3bf8085010e111c1a687a68f8b3b1c75f470f8c3a3cba08ec11d0e1e1f1228cc6871af20fba288c5190a213fae25b8fe99fce36947eb4fe7806a3f960bd80a29fc704fc095833a9fc305c40514fdf83de09fa7eec6df0de93f6e2bb84dc9c07158422240db9c06036a3cfc7050f3d3f6638687969faf15f426e4fd59f9e1cb639687da9fa71bbc3cf4fd180be3c9e01a8f269f9f07bc1024fcd9b4a02927e5cd0d0e853f1e2638fc69f930a3c6868d3f19e234ba7e3c19f01613f1601180989f870c9c19181ba9f83164c7014fbf8a1e19427d0c66f1f413b5676a87509f7b002c0434fbb897e1c32738c1371ce10dce34a83729f7304440784fb78a2a03c27dac7671c353ece3ca871d0e7a3e0a698cd3104093ec612482de9f5f13043a94f839f06052a7d6c0470b3610d27d5c065098602b27d4c52908a138b601d84311c5a02127d3c4c70f2938b627f8e2c9f4b123c04d4fa184320c427cec4831659064628a81909f3715bc28e84509f270a5c0584f8d851e09e27c4c28f04f53d960ae8f6502b1) (ReplayFast.packedGroup 6 0x1a40258dde9acf06040b88d669f47086c7d1422585e20bd4112511b80e62efa88ac0751b2e06ac5df44578d021a0c03a845698f7060c0b88c7a9863060c0c08c30a21f0aa40d680b4a21312ec25b8bcaa183103c13882e4a1670104832cfcd09bd40e6230845b174140ce3408456a04705ec5974a7594ea3b72807cb871ba22e52803c4b90e190226088824901113fe67408bcc9e5f098c797414d833605323b1c2f705e605721c6c1970d5e15ca134c0a90ec60e32049c26901253fde0648189009e0c2c0794f318a963cc27eec0691c3d3e9e70c80a49f3b15ec8594f8da1763fca7aac57b097240927a4d02501453cbe181821e9e5b127c0184efb8cde0c42771cdc91df53a56341810b06750ede1d88153076d39c634085d49c9711847f44e498616087a720cda521bd34c60238d309adf0d0c6b74e0389063cb26edc1691dc53766162911a824306fc0904dad82e244226c0c4b7204528260b58a089a5b19547fb4d1d89721d425b0c6111bb11cd601b8734969700e46ed414f8026053a32bc6570d0d12b619684ac8b1310842c44b35808a392a58fc4b3228d096602582589617130c81c43018cb60c02577c0511f392b461e3900695731354807419180a206423d9c7b308652a6e1d1911493530d5c83245df8cd63fe223ac5df1351005600a8a9a85d701bc23a82ea94eb36b42194a49891e177250cc7991db9285e7978e0320e5284630885f68fef09b404d41a58be215ca087c06f08f23ddc2128137009203240c28f471e9203ac3e3831122be1fdc29481a5021d1fde03787c70fee34043418454941736bc818481588b23b9a384c5811c9111a60248e7085d7012c68e42e98f323f6a0b9cd810c0104d6025910e802b0bac0c08ab905d22d2c020841b05de0bb40b98b61026a00547d3413580ca01645ac8a7508ea012452482e702c205c40c1817b15a22cd457780c922be04bc09a8d1f01290bae17582ed1ef90ba61748a7502e62d8424084b31f190ba60b98b6105de0bb41748059006a205455c8ec303021c2437886f515de1b74383841d01aa03745ac811109fe11a42c08546902b131c028817316c212cc40a841d03222d6240ac03500b20bbc1768e948e1300d40ba87350e121bdc6e54631809e430218bc0411eaa3b0a0b9c17305d20c5c72f8ec3014a029c55c803f1616060c59a830b11f90c5e6968b1f097a282c22c83171696118422d8a7516b201bc1398f7720322ae218bc799097a0c5c18dc57709c10c5e50584590f7234b425e84d9142e147458f8173062e18c418d856d0ade1acc0cf881515de1b9c20a858307ea284250bc4bd1c8214f42a1858302222bbc0cf9032941705cc18b863106360bac7ee8b4b0906282c50b86890ff2203c35983db14313f763cc84bd09be18346968b1f00821fc43708fdd1616164c5ac826720f13e36026843b1c830bbc17484ff0a2a2ae4761803d0302390437a4d938836364a596c051165934b625e82eb1f1a34b4371800122391cd617782e9023203520b9c73514ea0bac1768035014a05cc37c4ffb88de3a3a7ebc6e32239352e2408ffa8e6b3f5c58f8a4905ce1cd4585916902c2060c0bd818102e22cd45778ab915a2102409780490192078409a915f034a09746a5473585d60bb41408b3504fe1cd48b25169807e02a437c86e322cf0bac176827e9bb70bb41748ddaa2cb0bac17481830d4e0e3a7eec065083a0bbc1768fdc9faf3e3437186f91fae458e00080a49faf3e343718703098e201a7c6c2eb05da3e32749ce931fad458625b845f1579457e0c3836b0352055a8aec5792081387e0248e1ea2b701240348e70a2b3314c04c5157a1be3694878515580d2361a8a9c1ad18f1348e02684871a4545460348eeea29f1ff43ad514d8f2e34343cc8737051e33c440347399f5e1e62394c7290e71452e1e4822d01f21f628a4c0e100613f6e25c8fdaa09b01d47804edd89723f5a713c48909d138962138e269ba3058c712470b8afa118401d8507023205dc6e886ef0e163b727b7c1631edd1eee826856a8f1b1e343dd859ca28f132c23484e8a28b12ec30784dea28711fc8a14fb1851a3ec28a1c5a91cb54506296844e9a23188c688513f883a3eea76bc54b1c6e3b5c896513d8b2610e289dc4c71f3544e6026846f087534c66988432a18f067c2638579218d44de25e8fd6a26b131c05651338b0213b2898c62909d93ca60348eb68e03067c3804e8d80d23a3481784ee8c130e6c79446038c12128c301512f8aee412c3d68564a25b03240ab512b8142398e0c18e62999b19c40748ccca1f7038c87d51298cae449e1a78686a24b0d445095123869e1a22890c76d0ffa1a2288fc34b0d1135ee25784a5013e35ec15b412181f20d240908ffc9bcf379c2f4511d8df202923a4c7570e913d7e32d8f5ea2370d1c28cc65b0a31446632a8686a22f198417f511586a6444e3358310831b038c0c651118eae2f8a887c265044144364079002a2171a3c5f14f5f9af23d7a739c4bd1b1f363c75d42799a7e1c5473982789b2301040528d911f59340e68182069feb19547fa4fdd9fba0292884d0431b2a029a4a8c03500b22544043510786aa19bc10a8314a20b11cc6e35103818603723b1c7630ded440614682e2a1ff353436a50fd8dda020a87dc0a1032543e600680aea1ef21144218030a1eb)) (q (ReplayFast.packedGroup 6 0x6b40d3904d0c86487c5b18ab5159e166c308816b1b891c9e291813d00d2480c020842b091e344c23491550136006c12487270f4a1d140d681ab0c86487c7da8b628e8b04f403480410836383c05a828d1662345c308841b02c207841f282c90ea61d12598c4a10082331c62f859b166202a437a877716692cc60b0816b02b2321a393c13d091e026c03484691a2610ac20d84d51572383c6a481ab051a487c2cd864316a612fc3938e208c8709d4130848f027a190a291d2030a462cc48268caf08f245ba76acd211da73e9c3ed4b318a4611e4269806908a616b49018041209a029437c8ed50a46134c23c806924063e4409b8041014a1be43f08dc108a641342d690670c22131469085f716623b4a833c041014a1bdc3d890ea9f23010405286f908f2134c0348453209a16b47778ed5a3363b546634f0982ca419c90c4523a40601047848cab1f22029465784c10c22123c37c8dc10fc2348470d8593191e09b42914f919e12480c0348aed15d243648c48cff0082029437c8137186e123c5768ae9032e1fcc6358f912336323a86ccf09240601a47778c8f1fe63c2490180691dde323c2cd80411e5b464c37c4f09a406010405286f91b82436491692250082480c05286f90dee1ec486c922b245a04dc2478dc100d2106c025826d1e12164c9114f098222029437a87070de217647968f0918be34c462d4f0982ea3c22796c09f245e170467b81f51e5948be21481f7006148b60348f84a45701a49018eef2456010405286f91b8248969128d212326331a912c041014a4894378522b80d23bbc02080a50df21bc420d92250e1a12fc8c99050a45314ac2a152239a4243ae8b98c5ea1b343ac86c4b318b2604dc247920304da17642d68b3102ea488a598c041014a1bdc3918b30a4473b5462f50eb8082029437b872302f62cc60cb81111661436602080a50dea1ddc378879300d2480c7779223244a10d427f87a5032e123c87585430aea4362912c59b227e330a911c0691dde010405286f50eee480c911843509fe4892913c2f101e1489605286f10f261be48c980691dde065c2479051097e15e48d7856ea447010405286f10836166c7dd90509e5b3cb471b52219d82310290fcb05161231e290ecdcb0dee1ec48b9521b87520a2a90cc1651f31485e0529215a0961bc2909d0070de148467aa80a4a41f203435950eba0ba151c08590eaa41b42ec052520b897617da904c42d0bc9481e2c9906aa40b1e4c86e40898a8e02242ee520389723b1a900cfcd20b147fe2d685f6a3fb12dc1a651fb814a47e672f82e8a3ef0d4c19d464398f23a5431a86430a36150a0f4c583081a07a28fac26d0bb947ce50c80a4a3e3164c37051ef8a3a14f2689c04b1a25286672f8a18a3db164c2ee51eb972a11748268c82a3d30c1407747558096455207fc24901fd045608a8754a3cf145c18680f08bfb17f42ff85d4a3cb065c6cb51e3832e15ba8f0c50702da155a81bc075206e40128efc6152165477635385ea9b9f0a446e751db860a0d7a8eccc790252026a859c4b92165475e0c5830b01dd37362698dcc82773f647ed4093809604ec04951d580d204f477751d3a09a32ba828d04d19853ef601590509ca33ebc7284d3189821c32377c03b1a6a166c126877b1a621bbc7de51d1a13a03128e7c085010e044412490768a03002c02b8500a39b00948d447b38c1e1eca3d3c4b90f4e3f6a0b3c16706ca05328e5c0c9036d472630c85d4a38f09346b951c588363a028e1c2490445470627f90769a3b370468e51bf87d20a4416651bd87d22402502c4d3140940de2699037048637328ddc04f235146e60e680bf1f7146de24785d8a36b1b8c760516d83de46d279fcf3f22f9136e8b684da9e1f0ccc78751b58b3634c28d9c3871ae546c60f6827aa1430bc417a82228e2f1c5c85041258092049406380eca35f14742a145238bb2044e2d6916881ff164c8d440678182019c089852301fd46b62478f76a35706240ae51a98442088c1858286a34f088c2c985e4a34b1abc36a4155891e4562082c10502a91ece2cd87b2a347468474d83d307c21b5a8d0c3df07a21b5a8cfc46108b629aa22bc4d308ad3f562cd8fd50bc9465e8cb8cc2a33b2eb4023919b8b36464e6e091930bc9466689f8bc8a32f00ec126859b1f9d46567408cdaa3271b8c3958fcf05823b028c8c60f1f39463e14690048e5b3f3c39685e88dd71844375518d801e0372608c41b0af2141c0bb8c110aad45e606280bb22f1462e5db845d19ad462615882af18a51c9e0f7870d0e4d3ed620d8fb4a30f012409b918581920624076518384c216e42ed47278e4e1ffc1608fcea3030be406f4d698af205dc2838d689f2313547c8516da0961e5a113c25b044d032e065815e9c4338848b64f9184da3e428bfc4ff0222150a7c8c0690096026413680691f220abc123c5b9048d3e460a08c531cea3e42710ce211d8145f60cd856ea2f73a043e8517982ce28c28b7c4d322dd45ce0bb9172a2ef42fc269807508a616ec81b51758192062482851738a0e2cba8b8c5790add45be03a84530b5a3b5614886110836131476a516d8b36179281bcd97206e4012865c291219634928b5c57b09c240ec3cc5169852217da0aac3d902aa06da3b7c17d0af242743b78e34a2cb1e94386514782f205fc61b511d813e) (ReplayFast.packedGroup 6 0x189c13385dd04ce1b842c98041014a397c3cc86f10efa391c31384770baa16b42fe914522c230722fecc1f219a306a13cc5fd0db105be1b2816f04f23c1a7d3c2492201391e31385858b0a391a7c8c16103cd3b6e24f849709d538be03a84509c5b48640cd91b89a9f18947794d318cf219ec2fa4d278c4a1772583c30b22e919ce0348d12861b0c3428b86728863010421984310b264702581c60f0976419248ac7f117591d160b58e811e0d036e00781ed01b5024e03480931e891ba605280ff9d021bc205dd203017603fc020841b014a1bc4826919481ff480c05d80ff196e166c3f8918b00d211a418b8c4a81ff010405292030176335c37880ff083634c207fd203017603fc66b91d523162edc020869d814a190e25f834c8bff123c68940ffa40602ec66b80ff19b6165e020841b0a4703dc0524501826e3bba216cedb0db503fe90180bb19322c7458d8041014a1be437a86e30dda10b480a828d1d8209ec65b800b03da14048c58bb71e4e03fc6254501a3123bba216c041014a1bd4376920301763264012805700d2462c5db86e10fe238047938593196e09248dd8c4a860334140078dac844f160c36c411d881a061c0f240bb817640dc82680ba818f031c8e540bb8176010420d80a522ca1bc207bcd310de102ee05d92030a02010405286f90e561bc489f919681770c0411380bb00e2015c0128041014a1bd47c886ed026603fc22c858310fe151c287852a8177010405286f51f221bb437c86e30de20c041138133037a17b4901841b01ee2d5c5a98475202a0a3413d800b03da03fc22c86190b06151c28b850f0ca21ad438686d9081a02ea07fc04f0dc203fc70040f78082029437a86ed0de21df402780cf0836117402f84fd0dc2416c042824904a2164c27f907723520c2c0f680bb0dba111c07b811c844f148c9018041014a1bc437a877d0dda10b4321822718b611741ba86e10492164c3a2422780e601c418092031e9a116422e8b5716a60c5c2c9906b0c32160c6f18d4f044d10b602080a50dea1bb437c86e31ba6370418084d50a46480c21682490c8613f462d8597051a0b1c16583e50c1a09ec00585831bd61b6470086a10bfe11642f485930ba513f622e8374885b010405286f50eee480c27e869d08b211742168c5a8b2f02f40cb81a70b2d1a7602080a509fa1bc43be92030dc2164c7a6874518b50e9e1d381e48b2f1fcc64144fd8082029437a87770a46480c5c38f4d08b210b6283920708690c062919203017210b427e80cf0b2e09dc19e835906aa010405286f9233a0a14488890111fa196c34387fb0e960c0417f8d2707d232aa2cbc4fd240610b402080a50dea1ddc37686f90e56165c011801700ae140434e87f10dd2323a34ec45d1986166c1268fad010613fc34e46e980e2015c00b80230082029437a87770dda02e482d87f11c02021471684ff160a2c2408880f124361ba405982b111c20cec0df835312011ba647d82c11c5d165e9018523085a010405286f50dda1be437184d51a924674142828d11d209341288c8f19862c0c583845d00be09f437080850b26165c08b89110bfa1ba41e3891489fb10b402092030a46029437a87770df21b8c05c84d51f4e352427e919d050a0a3413b922106ba0d5445a88fd0232034c7d68c8e9f4f10b40209203014a1bd437680570a023e9c22e8cab18b6438c6614fa780821fc40428c8f02323102280c0412406148c052919d0df113f602080a50dea1bb437c86e309aa35248ce8285051a23a4910824d191e330c08c9086885b01049018523014a1bd437686f90dc61bc405c84d5083611d4280842d009e13f4124826b1f6a11746558b5716a63e9c011805700e2020c11381110562479c71b8e7523d645e418587e91f7e03c27d3cb5316ae09ac05c84d5008202dc6a48e75051a47ac7d3827a89fb10b428084592406010405286f70e461bd43bb86f90dc6370405c8f9108ba32ac5ab8b531f76008c01280712376164c21a84ff1f2e0cec15892030a023e4422e8b570a4602e45a98041014a1be46e086e30dee1c8c22c842d19563eec03880230dea1ddc01291bb0b2610d427f8f970676169c02784d5083638dc73a83e107a647ac3059179095638ec2f2830b0bd213f430680f10d4214c436d4f97809e3e5a7ddc04f09aa02dc6a48197051a09ec0f691a90c32164c2ed85e90bfe1a8436986d50aea0f940bd81ce9f23480c2918643808202948cc86f0885b140490185230082029437b87230dea1c1c37686f10e2a1be43718dc1085a0924321845d1956316c08c81750106015c7dd464384d602e426a8ba314e629bc3218e37016e0ac403882268c8729bc321442d8a02480c2918041014a1bdc39186f50e0e1bb437c86e31b823e4422e8cab18b604640ba8fbb002e009418b8593085a46041114fbb8232135405b8d49032e0a3413d81cb0016003c04180d7058a48227c8c459170e41ac598c593062d140690185230082029437a86ed0de21be437184d508361b842c98b311f2209247da85011c013ed67dd8bc89f4f003c7844f91809e473402784d51a9246a414691b09663480c29186e10b26010405286f50dda1bc43be8f4d170e316c1ba82490e8b4724393c5ad097e2af2321ca731cea403a291d203085601a4291813d0e4e134c23c84511d16365c3aa809b0a52)))) (q (q (q (ReplayFast.packedGroup 6 0x365631385d48ef31e9c0d6801523a61314763472da3e23922393c281054110c61838139086111260398246885b189c2ee414986ca09fc0078148869b365475d42a188160b720d6c015008211240d68b75174602943788d0d05423db45e442a1889206b45ba80410fe22eb4370859304ce10b481b41ad889206b402c8e090de234343938f611c121fc400a82bd00822b9c5758cab05420d32393c4490e5910b630e8fb4835b010421682670dc202942c986f10efa06b460d86270e4e1752224c449002a1de402091f316d11de620d8779097a3d023bcc015057a010458180a51cbe3efc3cc87791dba2fca3bcc041014a397c3cc900b0b262c0c00a877904ce189c7da8edd17ed1de602080a51cbe1e643f880151dba2fb2396c627008206b402c8e090dc21bd42c986ed010e092483c41ad8c4e10b413386e10b2641e200ac09d1c8e00548b7877900821054313858305c61b6c12482670d4206b47c88edf0e5a43627c8c4150db21b6c34982e11fde097e0f383af051106b63bc801522de401420a85830c4e1b6c35082e304e2097c1338459008210ac22d846121c6299c30781ad1f2237728b7c01505520ab48b74779813a1de28b6c4150b2b189c2ca514b834e057a859c18703c11de600a90b30c3a3adc02b82ad01723aa402084151d9a092413382712296209c3bc8a54a16745d48b6801522ea42cc0209179082a189c171824904be09c48a580b500ae1de44138baea297452c6e451798fe22c32859ce4722ea42cc8b6c267082a189c17150b3802a45d4313841505c20b8c124825f04e2160c1448cf32166079c1d786daa16737248b690b2835b06b40d58dc91a0218d432085ab0ba545d600a82a922df10543138f04a297160c6794f079d02060c7834da3830e368a859cb050c1e42ca880c2670c4e0b92875c6a10761438e230845b1796467c533870e9e5f0a047975083869e420a86ccb09160a1c3a86bc61d05bd433614082dc9dbf187422c85930b362eb422e8edf198543062d585d8a15b009400e8094a10f01bc22a50778cfe180a7dec30b1f79419e250849909d13ef67de86309f4f3d345c3434d80820d323bcc59b1a6a1de439586e31d823e9c7e7505b85124302807c17f01510d36261834c9ebb38247308f5c85430a847044e4985023922744c2651d1133ce33f86d8922b12f483242a18992016437886f51a1a1bb405680af05420212216c7f117fd09e63159132802b027413c801519e6160c313891508b244cc5d6859b082a010405286f91b8210b27ddc62709a216dc7dd9053201e33d248ac62720b644cc48a505b8fe212245d64cf384f20054313841520b6116422d906719e612f422c8041014a1be437886f51b821e4c3bb85830db21b6c35786a11cba2ebc2cd8fad0bd613fc26c853d0a3a15b272ec60f0bcd37ae30785e499e7189c20a8041014a1bd43bb8cf304be09c42c1842b1bd61b6433f86b920ee2eac5338fad1fc6397283bc5b71b8e174c7b986670c9a16aa679c41519e5419e82d845904f200543138415008210ac5b5859b0b061b6c350854104921cb282dc279002a11243f88b6aa06f2f347fcc4c9053e11327ddc627202937be36c86db07bf1a4c1ef86bc99e7029437c8dc119e509e604e82788fab3cc40af427984f200546f78fbb08b2099c313841505ca0a043ea91330082106c062818301523fe437847d5882a099c31382e3051a01043ea4fbb84f2116413380150c4e01045bb841505ca0a045b781e50c1e44cc5ba4def84f2099c20a8041014a1be46e0845919e741ac2c985e90b0637ba5a8c4c70e191f5625e844d99e6029213cc279002a189c2c2809d089917f623d90d6889b010420d84491e9a2e1c027905b09fe04cc74884c71e562e52224c041083612f46d842798c4e161400a87a7013a2dd20f2c18321590056723801504f2112402c84590c4e1054020842b1c121bd43768777089a160c36c86db0d26150412480830222151c43f86691aa213e428d818b03c915067ac86670bb9113622e846108b2189c20a842b0b0637ac36c867f0d72113412480830222151c43f84ff1f5a330c582852919e911367ac866720d5112620a8e090df237042c18b5084f3005423084591c8e189c20a80410b06112422687d50eee10d459a84ff17ba04cc2a340159c8e005413c87f100b2010420d8e0920b61bc437a877d0dda021408883c909fe160c2a3854108ee14742228cc284f3005472380410fe202948fc8bfe802b391c00a85fd00b2099c31384150082106c70486e120b61bc437a859309fe1df437685831bd641ac8e486d904f211dc2d6869305ba2c2c14086ad0cd6473c1e48f4d18b517f600a82671c8e0af402080a50dc2397c2c987991fb617b483584771f7500562fe805903f6391c31382bd00823824370905b0dea164c27f86ed010a021c2c18014a02b16dc2ed500f85561ae430141e59fde07927acc5dd0bb6162c2d54b5188b2189c13386db1eb21772226c6270db61a842f484498b26166c2ee826717fd0f2625e870c802b092408880590de21df42a085d50a3a16b4224844d00b2397c3cc86f50dda1bc468683c9097a45140568e9f002a2d748a543c980b21bd437686f11a1a2d445aa8cef099202b474f82a181f20f2415087d89f7f01048fe4fbb8082190c60d4fb58b6e17522fec6e10b26) (ReplayFast.packedGroup 6 0x47f455e4fd384ce10b27e8c04704ce06b47e887bb18ad3f467e88abd808e099c0d68ca70b5246ec0d680470b5230dc1338abc810b00d40428e611d852af62608ec30de21df455e85ad1b29360620e8fd91b0106b67e9845b09de06b28ddc45908594516241842c8e73107439c91449fa746ec7e9521b8afa42da8ddc4c10c1e455a7e9c04709de3f4c5cf8e8784ce1eee31387b38b52120c2ee404789de1eec02387b31882323c7438bac8f67430422d8f4d1859011e3dd842b008e1eec22d87b28f771eec8dd8c41191e0d8c6e551bb89de3f4c5be803d173205d40518e5f0f3246427e9c45f170300d458147bba4362e043dd92209b6310746d845d78906175a3ddc03908be183c8a287bb1fa61e5c2c982490efa45842d68483237548869108e3d186d489e3fe9012a4432e0420e91f781fe3f9a5c0d1f709de48845c052259bf61b6a910c03f083a48845bd922381fe3b0a910c60f02f6029c6ee8e5f243f1a843cc90a50aea102c31386da970313bc0ca8b810c1e189c46c51f7883a13bc5c391f71745486e90d804708be487c61991f91d85487e22f84c11fd1486e2778b9f23fa2e0a8f6c6f70f622cba023d1ed008e1dec2778bad243311743704589819246aa023d1ed008e148e20e852283e307c42c451eda3da1dec65351eda3da13bc5d491f386c63f9a8f6c77b09de2f1401c916586c602927dac5ad0492176a794c59b062d38f61b18ec29c47122431484e8969f189c8f64253869e094a2aec6a70ab9165635380c489df3ed471e84ef1e5216547118b4e9e33013478c4e2380d2348a277c0691a46027471e859515ba38f42ca84ef1692115c5a084c115fe00fc1398fcd0af61a0426e8f9d08b2388a71ec59500d23ca404f8e3d22ca48245a64fd788b2437271ec59500d2027c8b2920915f638f459e8425200a377c14680331fad38f62ca809f00d248248f980491bbe127c71e828d15f600fc7eb5209884601346ef51f38b2a2bec556841d05e60bdc2ca806923e62b248fe8adb034e02dc901c4a102bd47f620e91f781fe372a8f9c0430e8947c60b28f090146004490951eb890a36323dec03f01511c7638e87bc9faf3f5c7604e8d809a120474651cb9eaa372a8b2c09d00d209cc247809b012e006c8b2862700d205040968bbf0942472c62982a5016a0b7c17181b7074a0e540ae51658c4e09cc247809b2396314c1529164a3ab00fc01e8c3c9a0705fc17d8d030151022e0458dea8f67011c3d951d388160a2210ec04b0439474624785daa39b09cc7d251cb80d20aa405a83d305c513be24684eea167069c859471383061c4a860cd271b0116562ca86e096670e6c0ae44ef89de0a942678b331e5209cc314809b218213b473385311c5d165622c827301362ccc2158069028204b42ca845709a6472c5df459588b209cc04d8b3308563ca42ca82a505524304629863d0c9a33dc2d591bb8c4e175a860c6810c6a19048604595a376102c2ca51bb88b209cc04d8b33085646ec22b8d97200a0a941ee827318a6472e31e86271eb1356631f8d58a393409405251bb88b22ccc8dd862722cb09cc8b251bb88b209cc79482a50c4e3b1c7334b81970246ec5bd4b398d0219fc3018b389b1305ec6c451c19e9a30da12bc26304ae0cea806c4b7201908f611e8241067546ee5c0817f1739286650c8dcaa37305c470b51b189961fb28d4c4ff213f122484f519f826611dc773519d831610240f5507383362fa2548ca8d15221942222c041014a397c3cc86f10efa34342229072a33309cc87151979a1a1df4222516fa0ae45ba8cac7b11c39462e0649189830a03aa8c0c47b08a13ec6830860d20aa3ec474f51798b262922222c4450ac23eaa8bacec700da399a8b7c33b1a6a0b8c8b3c3d50c0d433e24790cea2cb0a2416f50e380de46b269ac2a71a69436617b92268dc306b4370859321b13e461408f90a1b309cc3138a489f7f1be43718fbf04f541e60c48ebea0a3102c36d503780823fe2805cd151f7f0a3434e4fb5891e2cca10ec2f105ea08727c8c40b22013b7e3158ef29d8f1a042ed4d4f8c6200942804d3585560cea693cda520612e060ba81791701291e2448d26835b1dec0d647d999ea17723bdc4891a9d1cb623984cb09d11ba617891f68ceb02a41b1d13f0de106b60d687a71f4e06b43d3801517460d8c5d6826700821cb4321c6750189165e21880a886c7010469a877b03e738647f241ad8f4e06b42cb8ec703e60d8c74d86e90c863c9c02b805f19fe33ba321c2bd008202940f9826706c61b842c986f70f62190c74d8c5b1c924742374c041035a165c0528ec70f4e07cc1b18e9b0de2106c2f6916486c7010405282bd08360ab437486431b2e33ba0f9c26703e60d8c06280410ceb0294218c6f70f6242721b1c26705021a720f9c1970082029437a87770dda1be437186e10b261fc415e841b051a0a941568edf018a3e448b3827b04fa002c0f98363010a045c3ec8675148e39d42188f27156d3e460bc80a50de21c5437c86e302923a046434edf855a0a3405286f90dc61bc4724827b00163c9c7408c5e9d8f1e9c7638041014a1fc43d381ad057a17b482886438082190a763c7f100820294378841b1d02331a3bcc77d0de11a7631382a08b2f00543d382bd00821de465585970bda1a722cbc7a7002a1de46558597195d)) (q (ReplayFast.packedGroup 6 0xbc45338acd1fd205ec75d84610de21bdc59e87150e46014428a8e2c9c2313bc75187991c223b72751ce5f1d45165e48f85971fb642f63cc84b91cbe3cfe3a980070149165e04f84d705ea0bdc22c8e110b2e117c2308f3f084a01d40188051217e01545a64f3f85e20bdc59e80510a2a03cc0b081891d7610c459445979c2213bc17882f71e7e299c22d8a5f00a214547e980f30b2606242cb8a5a9e7f12e404f82f505ee109403a803100a2297c505c41b14153a8e6e58fe714993846277832f0642050c22c857b097238445268dcb20821bc427f879321ba39d622c864f065e48a2708c17b09de0cbc190814308b215ec25c864f1d76117c37886f70f261c8c3d8902309fe38440cb8d97245138462b78d1b0a3a42045584da7807a369a48fcad5104212e47088aa9123e29646e586f10dee397c38a87b10f32374476e8ac508b239d4034920922e62c4a73acd0d15aa0cac19782f305ee2a0c0dd819f02be3eac2508f9b162d286617a82f7084a3a8a48fcad5123e15d47088aa91432117c58b81191b9605d437b8723039a065c0cf8d971505384625c891f0aea2b544108e11084a39d452c8f3f1bbe01445898dab88c236aa79fcad51042384473a8a5900ae01d45418f039ec21bfc72f8fe69ceb109417a82f700923a8a708cb171c22117c22d8a59162614545aa4e1195aa0bc417b8e7514b201247ed8b55026e1e6427f80eb1c2205845974e7589723fa456a4e4180d248226f2c33f06d30de41b487c096ab012409b90d8925301bc6c6491f95aa247c2bd832b0642105c56a8929074a2422494c17b11a9247e56a8b55161e37942be817b11aa247c49f83af1211247e178891f067e0bcc49483bb15aa05ec46a87c11c5f1984347876d0ed21d343ab82ff17c6033c0a2818e9bcb15f44964b5595aa0bcc178857d1252247c1bc892c90eb3fcc3c1cd071bd5015633c80548e2f00348254679a3221e6472f87970a131ac4052430988c21b8202ac047061201542848051008e17b43d284ef179200d43c180c51f5e330c7f3817b0af240fc37c86f10dee1c3427f872b0e2e1ec40098c830ab203240c4862701e621d417c85e3040d14262778bc919d2106c8fb430980aa0c245aa84c51bca0144277807509a6109404f846d1c5e114c28e85b50b7619e45ca80c90a1137962778bc51b9b106c74086f120612d56062878382f242743d687b51d02386400380a88aaf1f443d685e50aae164c27f843e8a13142401847178e2a3a040088f988cf315e40cd8f3f22fa004438b87b88c8703241b691aa8b2f42743538de48abb05f42ae45099f5e07e2184c03500aa0c240bd80a30dee1ec4269846b1c5e149c03a84530a2a014421f85c70b16109404f8ddf08ae16ec2d285c30ca2134c71785270a52115c2f6909d018a14242988d4d1bf61b5435b91db067514262698e2f0a52115c2a3813906760fe43214309806a0154184817b014614243784309806a0294378859700ea134c22b8dcd08ee16ec71785291cea04e433c852d0c4e0c2233cc0751b9a16ec26984771c5e14a42f686270cf1142638a85091d01165e8e28b44861301d426984530b760324717852908ae39d46a68f9704e20d7c1848f588a13106c0088f9918fd015602384ef0a12183c02a859723962e122cbc5970a111cd67208fe68d63001c82540558a12015403a84d30c1e12ec2358e2f08a614742d6857b1f3a1e743cb87e10f26482c14691e31d35142602a804709de14245c38bc902ea11b42698dcb1c5e1bc437b851d0f261ec4262909d1c3a15e406286a10ada1abc31385fb88161b52284c0550a12011c62d807509a611b4717851d006a13140bd80a30af21bc43c9856f032e02da284c0550bf6011c5aa842b02ea372c37a87070e6a1bdc3d886f11d022cbc70e8421001a107c28486a31e4e1fac3c084628bf713146e586f10bf639e479345fb80aa05d46e586f50e0e1cd401b81190bf519e622b8d4d0c8517ee215804708c617ec3c146439e061b6415483e11d3517ee269846d00ea114c2d68dcb0dee1c8c37a87070df21f8470c81750af207340cb80bd051a17ec33c86b10f2a1084008841f01ae035433287b680ab015430784ef0c861a748e58b828d3b106c02092168c8701542cbc60f21790156023859700aa316c6748f2919850156277859700aa2e1c5e28f2917590156212809f09de165c02a80751bbe00d40bd80a30de21e4c3218627081601d426984571b9a11dc2da8e2f0a3a149c26285791bf646942b64643806a190a2cbc4ef0b2e2e1c6088bc48b2f00d405286f90dc61bc42cb828104ce1a74146827b2073004c740459784ce13bc2cb8b87178a1b8418b8459169d165e0629147018a00d42cb4e759cea0cec15480bc96633534781404789de48842918ba3008e13bc2209039173e10745988fd2a07313bc81c86e0a457107409d5221883a03fc8785211807e48428fec45b0dc1370e6e180a6a3832d3c6f5516b8c1e45aa8bdc5a91fa7014428a8483087d3f4622f8fe88a4700d42914faf84ce16a47244fa784ce47f2598c59322f637aa55ec41d1f5d130620886da835b1a843694047835a011c55e84c109de2e1c7d3845916623f4a260cabd035a130422e91c1083a282a55ec047035a13bc55e8e8717892af60238267035a3f4422c8abd18ae47f62d4842c957b) (ReplayFast.packedGroup 6 0x3756036806b18a635346ea524f8906176a926c7710c3a381c00b8eb52497178470152499bea491e350914d882a189c6db44df897a18548a684dea48b11dc7dd47678ece3482921c173056549062969080a47f01343ef843aa443014491044e78966139a91ec47f1b3148ee2398d989f2713247c94f1b809a3c6a899c48d0c4a44ca767c01b1d9d48e648789130bc6242a69dc1811a763b0a91bc6af0ad948d6012801d012d3c7678e8ff2a467472c15a4e9587ba3a52918c78910053bd60208ef50869488623e9220a45b05dc73744e788fa139a914c1a31b3a342c7d552218a2a39920f9d02302f626243da800103e5190e2a58642a3f705d48fbcc251b951c0608c87009d9b0ab476651f1851e11328f1c06f08a6171c04b480d901a417a8edc8290e19474e68390f0a15705c475d508b8c2612ec2704ffd81f242ac84541bf837e3ff2081c101020602da8e5cd4907ba02da7c3c04b1f0e026288ac4d322293fae22f8feaa26b016489a48f191ea23c416188eaa16305a45a246f385d205a400a91cb2356474c52f80350de646ac0b4801523a6297c1338ea1169a187485851d388b23a240b451cb82d200548d58a8685d346440b4801505d22a1c8d58a8085d33cfc17451ab80a6099c3d74f3f9cbe12f479f51a7800e1d4a8c8c03f23f546260b4859780a2165a8bec07509a6114a8a3c04905e20bdc09791889b070bc417b8d82a1cb001469250d9897a3a7a699c0491a650ec620683b0a02b11dc80a50b188b24054533422385ea0bc40278222a0c3027c17a82f7084a439281ac13d10fd407e197901d8a5621fa7e8c12f21b13ede09e848f1dcd3ec604e81689e4713bc05d4f1f8de202921a6c2f305ee0d322cbc12f0b2d390628e811110fd358617982f7034e0d360c3815682d705ac1a68d9c94a30cbc295491789fe1d8e2bb904082d305a415e84d7122e02ec17a82f10c2a3584528891b15f6012c3b186f91b8209b48d34763922e29446b08169057a135c05d891b15f644742538adb014e40d40b08763159129460b482bd09ae245c05d82f105ee29443cc8e5f014e3b0c70480a502c2293452f803315c314540794a5182d218548588169057a135c30a89170176027c22c8a51084a01d480284d308a6377c14685ad0066029437c8dd30fc20b2c90590bf088e014c5a64a5182d2185457081690c2a29426b0c1690c2a3fcc72f87991c823584528cd371f3a29426b0cd61122e05a48028ff31cbe1e6430a8ae19f3a2b82720c1691fe6397c3cc8615057a135c48b80bb12363e7456d4d619fe61be453dc6e303f9246e04f8e40922f245c53e891b0f32397c053903502c2358453d491b82d2245c30a8f9d14f9245e0b4828f122d24563cf80011229245e0b482bd065a0cac15982f1122e23ec1438377050a07ec48d4f038e9a204a48dcd7312352b0e1488ac28123024404680309cf333e42ed4e218b263f3a561c28f15392a461478e20951b0e144eb491f897a3a7239acd091d81111e53b824d16190f261c0827e82d3247c0b4844707921934327863d0c921cd45468a91096e10746d78735014e05945614a8d80de09cc6ae8a9d0c1e46b48e58a788e6b0f2425c8a4b06122a1c01a80a51fd2117c54684591cbe1e6437c872b0afa1cd4852860d153a16dc2e985db0b2616a41248fcf15010f2625e83c902ca39e472580a29d471e6480f87969cf30f240b2908e958f102c3564a4f9ee2029a1e4c3c9158e293c73ac0591e052b1e25e8d61158e1bc4739cd0d1cf23d821e4c3c90de22b0e5618d61158f05840534ac39fe62b0c10e82811c162b1a1e4cd0d1ec200341e44e4d8f2e4292725c0010006376a6b0c32b065e0bcc17b8af18376055a569c19f02f639ca2ebcf611a1a1e5c89b444782d2247c2238adb0bae013413987af15a63fcc37886f91b8235842c98deb15e2357489f8ae09ac309cc8a247af85ea0bc472645d7923e05a453e8a510bae117c5708e0900b212f43788d0d1d3e02b41468f1f15e218740cb82f305ee3ad4255815f03462afa2ebc91f02d2111c56d82f505e2175c56980530b52099c11145d794a200d40b48a7d123e12f40fd8e090de21bd472f85d71a1a1bb43cc8e9f20aa418414682490c1a474c17145d7806a12f437886f51cbe343437687991f6114fe37c86e30921111e53e86e108c2116c5288ae11aba40dc578421d84ca08720b4c91f09de05a4528844706122b6a223c4ef14a20bc417b80350a7e005c02b807515c2117c2238aa30a2a358486c444788be12dc0c090911d76183437886f50efa1bb424184471f6a380229fc42309de294404f832105ea0cbc17b803100a2050c55181811d761bc437a877d0dda392c57084b708be1ebc8b0901d06ea369c30685ad0a3a09242ba84830bae10dc29f4e4b89de2944211809f05ea0bdc01880511546060475d8e5f0f3241345788e118aee42926b0c0f3022205847914a6794ce297c22f8b3c94cf11846b0459785e20bdc7db4169923e165c0b44721897200d47848165002236bc75d4169897213bc04f82f505ee38440b48a67084a01d401880510e42293c7258ac88e43109404f82f505ee01d4018803323e105a625c8e110af613bc220841d1d4605a40cd813b2182297c3a987210f32073476e81110a2a39d209dc41d0972117c09d4ea39fa2293a533c57b0972))) (q (q (ReplayFast.packedGroup 6 0x250449b856911c9265633f86d29323257c4b6897b045a0a92458c3570622099c7638357062603846dc88b10622039c1788d4d13220864216499183ea0b7c1108241103e08d2458c35705e235341ff831301c236e408288b092b30dc42ed48b19cc6057457888ab8942446a0d9c3d303650f5633f83d50dd122461e8868104861ba20d9caf103650ff61e983fd111b44b473148858c6a04cc189469b81c606521b8c23f06e104161ab83cf020a2c441884371848a05aa11cc0351eb904161e78d7106ae264434d83711ab208e401381048f7f154c2a88930854b094c32a888c84730a946b88357079e0dc46ac8959082e264431b8313045218fc72987bf047205ac3138357082e0bc412b82bd03f6333444288af112222c4449c659210522366ba8684910b2214455887a910b195434287f91002203c3988253110a22346dd88929157154c45542a586ae0f3c1b88d5912b2105c4c8869b054a06ea4c8cb111b7126363538d3c92bb05ec0c18ad892b307640ed869b97620f3c34d8ebf1aa51a6e25084a70d35255e4ab8959131a15a44ca49598ace15844c8495792b2255c2af895c980701cc15280b497630d5c1e78313162318dc1b84b0f925223542a688d29253237449a854f127d205640a8cd50c1e334a40ac6150c2233b2082c3cf047207640dd8105082e01cc2778031009e050a11cc1f51aad08d67d18efa82d7039c8a440f7847208d2058c691101e0a441e5408f925233240478bb10162324c07b8c450266014491085151d22031463890ab1cbe1e6440a8fda81ef023c5d8818102d6332c25f80f7018a15dc94040f7883a24a466480b11926139c2668ccf01ee3b0a0b5c929199202c4649816b018a1f3626584e682d705ac6018ec30de2131c4948cc908d615dc85b87630c1a13fc92e91db0b6e1f3414582130bb505ae0478bb10162324c6cb8197034e05ac6384929811e1dec06285771762118425c803b1b511c2e09e8eb0811f023c0588c930baf04f47d2408f891e023c0588c930bae01346c345d7811e02c46498e1f188a175c0628cc90e0315dc93445d7816244cc649408f80de01ac046808f0bae14ac27c80b11dce324a2ebc0b110fe324a0d2c48f0e0102c6058877b018902c60588c0309ae069466481bd0bae3604665927522ed175e0d28cc90162300c2be903121821bc4665879308f612e486e41a58162300c2be81a51762121c03485d71a261e646588e5f1fe506960bd80b1180615f475d8feb1cbe332c3cc846d217e06922ebcb11161e013424390f3034b429466740b1816233240d28459226e1e6472f8fe7090e2ec20d2c1a515a62ec20d2c0b11992069402885d701363b3c13a826d0a2a3f4c77d80f08baf04dc0d2cc45034a175a380cc7924c1175e3808ccb00ca175c22c8c4502ee26247a790c68baf1c042eb8cca8e0331140bb857d0e162ec402c87008e1731140588cc91dda0696088857d033e47ea058c4bd034a311481e8e930a0e1c2c0bb8ccb08b22ec40378dc7199e328405841a5834a430466541a5897a15f4693907f226e2ec422c89288163067c25e857d0dfe1e643dc80b1034a437a392d17302ee1ed439281cca50f495c732528586c63fca3f6c4b30fd94a0e26787ec9ee33dc46e5469b89321a6a93ac4770906332c93a8cc8a503117c6d3527f832e44d293ec4a10fd949ee89d86f0a4f30164863527780823de293acbb1018a48ae25b845d2455360606284b71b02324a721cfe702f6390a939c7370ea60a4474b5271833e3e4a879c4d500d202e404a80972396040c87949cf8422273a11ac235006149be34488daa4db13fc0b08d92a1131454844526b8b363bd2934c5072081499e002827e937711b48be49b188fe12cc69447838f06029a104c0390105080e1048005040526be2458ef28b1b16340fc46478c6e191c2d549ad937226bc2f889ba93570a7c4d889ab0bde26b28cbc78708cd196e2f68cf686d30d2c32d83688d37354c1b880c90a961a6a191c331064609da806ce5f232e1e648064e0f834e383a7cdc51d098e05ec7cd4e4da2761bc47f34d9fa09639322ebc0650bad342e6cf8d0b1d491c766ce871d0add022e04590a4a4cb166c43a5263898e40628cbd1970de1498604d809700da314a925c49b249533fe1588cfea4bf3f840b8908e9d2b07fc8d949cf86aa444a11bc2371d290fce178835506750c661fb831907e5227e25084a30d3d06e632d81b920bd22561de83bb139d220644f88810582225292ec6150c1e333a92dd2210285421e037846f009a3bb404b852f0b8e421a2d3c4591db9104e2c18412837f0d240df444984b61122186c5a70619479e02791e6848f096c1234067833a019a88ac4572229043e8a3810e96c313245b047c581921f123d7c0530f5d3f460248fd0a4b301048ea502d923640b2339c48d0ce544661a7911895d305a45744e7b898639ea34dc0a10d3548b608c922ca1fb093401a8ff31a0a1bd400590fc9fe31d0c165421f809a16a4136843f043e33346fe4f9b9f36431c3788ff0a4af13fc0f952558d6a1802905c5a91b793cd602881330a2a3a42771c4791b1939ce2638e729573135405c8ab91dc5104e2098f349c97183c9054a11898a28420ccc1710992066476286f11c963f92271d03f0df2397c27f8dc10f32138a929c45b08894946020845b2401) (ReplayFast.packedGroup 6 0xd5c07180e106160fec04683a107260bc4011806d00d2347c1ea81b315e21a0c6b3895681ef01046cd843481cf109c211851a81c307e41ab81371ac9023629b80e3073e0e4c36486fb028e02342a980e101ce1a044e18a1f143a283450d9119078e17bc88687f881cf038437d808d0aa6051c36480e307f614dc1cf83930dd208a4073807d01ed05ae88c834f0e9d03de4e18a1f143a283488c834f0d1a0f1c3fc8801101e1cc4359861104a9039e07183fb0dd20e7c36886c9081603840da81df03f219bc1ab81430a760c2c1e5895881c31bec046855301c6102c29b81f90cde0e7c1ab8215220e039c070816b04ee0f2c44c80f682d707e409b9106811b038c1fd840b0a6e07e41d18357046a22b4457856913ee085488380e701c203dc37482770c8202340b5456981c60ddc1d185370df608d41c98a2d0d9215a211ac0e3073e0e4c1d18a0f0d9208d407183a3073e289a11ac1470df61b2436880e307f60ddc1e38691046a1fe431c86b310221d640b88ad08c73038c1d185f10bde1a6c31c8a29112228f234dc0e307460d5c4a382f1112234044ea42358eae203c34d41478df61b24368853701c60e4c1d183770f7e1c943fc8757101e051c2a98a410d3628ba0a3ca3714561a445688147028a08d44d947bf947e154c519472581c614dc1d186d10d0a196432a8a348df7038c1d086d1073e25e407183a307260e841cf86c912de25ec4be897f0caa1a3c1e386fb0ff2203c3598dbb0bde25b444889768df71a144bd469b81c60e8c1bb83c70d22051c56886b3028a08d44d689b9112217bc4db4569947628e42b487f9224515a63488757028e2b444da8145046914ce32c86848797108c21485aa83f314cc07480e306ae07e4071839f0a6619c429c83ca87a70f4c0dd456182f60604619454f9d02400a082c03d020914ce071839f07420e8c48988c90aa624121e5c357026e0f2c18a44af881a038a159c3a3056506d60da8d7b1101100625790d287fb166c48541f9881a050a0b5c30b03f205aa1e5c26d078b24ec68943b98672446a198c17b186d0c4e2bc872485670ff4587410583023b0c7a980de81c70d5c07181050662105c15981331af90b66427882d05822092159c2d90566154c1894147878a051a189c35701c60414198841703be24fc159854f05b3333449a835701c60414198841703be3334498855105670d5c07181050662105c0ed8ccd11a60d5c07181050662105c0ed81df0566153446a42b381c604141ab8331082e07640ed81df11ba1b0c29941058ac204120c6c5f1079504161ea82b307a61004189818d0a661bec189818d08020acc1e982d907aa041436883b912aa26142b4853113010ee61ab8ccd07723e843df881b133a262c4cb89991b761a6c734481b91b20d5c1dc8fa10bc61efe4c389a51306266c4cf89a10d2217c440d86b28df70c4c0c684010df61efa40dd22710251bee666897d12e215342f186fa8f7f0c4c0c6840112ea0d5c77d821503f61004189818d05660f4c16c83d512da25f44c8895312fe257c2b382c10df71bec4b9469b8cb2197c4d04639869e284a2b0c6cf056610041e983d50bbe14ca189c2b307a6041418984ab0ac2056a31bc5790aee3262189c3130ac3076c34d431386261b4415983d308020f54299c8d5118a159c46f431385b2041415983d302b612840ab802306ae44b4189866f0c7235f41ea86070da614ec298856088030acc1e982d907aa04141ab816108021b44299912d02ae056c18985310046128425586390cde14ec303856188a217042e945338802077c731440182c20acc1e98105080222346be8ccd07f9100620082b287fb05843df892886e323941b888e70abe238a1b8c5610ace24e2159c35701c60aca16cc0e306ae0f44159c417110a1ba2120c2b31f0a0ad211ac1d904170f4c0db41b383b206ca071c62701c62a6c41e853b0da60d5c188863505e235341ff86371df633d46ca85b90d79038e0fd80e307fa0af4666885f0416099c430420b85b2210c099810501c2038c0d9809f04820d5c178816b046a082c0fa8d4d0c4e39c216cc241108620f4299853b10be07ec07080e307fa0af4666826710c20b641b8816b03ea219a16cc2d91122175440d8fa28483099c4218133107a14cc29d80e101c60ff4082886504820f544ab80b30365219666683fd01c607ec432486787aa255a432c2bd18892186430886f10ca19644489083045e21ca432c86710c2224c437485f9086038c1fe883d0a7614cc4c9898f10be0f542af89a290bf0ff408280e3107a21ec43b8533131e14ec4c9813301c207d40b58073036615844ad437190da21dc42f889310c9038e071818d83b60632071c0a1107a04141ab82f110860384071912d02ba07641e981b3094e152c29d88ab1a9a33d40398371046a3652455c6270c6a19fc4554843907a0d5c20a884291571ab436943fd882a0ff2389c13303021c4a1fece63107a0d5c1fe8843891e050a1fec161020a0d5c17880e107fa257445586e8907b22c466690fb103620f4638854f108531c645890fb1036077c8954c45918e234c46588db112708b44494bb1808e2e82588c6810bb12b662e085d89163189c45848aba25a05740ec88ab036525060c08c4e926f39b406248b1916219bc31a82f10bba0ffc67a48b186ae0c4c09988b091cb)) (q (ReplayFast.packedGroup 6 0x3f243788ec280ff00dc12681b500fe117c90041b5961a2a743d78059169a1184561879e80ff2e04126846100fe06d469782970dfe1c0c6d087e11bd63974725865d21520e4e2c387cb0f4216721bfc61902da038c0b180b10c1a0dfc22383930743382472f87991c210e4e30c8a5500862c0c7f984590df237043f08deb0b260e4c8be85ad231e392a1c9c4590c9a0cb456c437f81761ebc5a684bb0176297c01b8169028e382458184d300ea1be472f84590fc21e648be90a50b5a17d47258567051a1fcc7998ac882db058c058861916c605b4537824d160a1ebc5a280bb14de2a5427b83698dfe088e72f8e0882db05b40fc8a9482db18645b1816301c618340b6804d00962d147948b0482db132414b816d168a1ebc5828043089905b651185930b36428458240e382c602c430c816d16c62ad41b48a6f00920dfc54a8223168a1ebc2fe8a95052e038a1bfc0692359088e55a839304462c142cd861906fe2d8a1c9c61916c6164c1bfc4c908361d9a1b4c24d160a1ebc1118b450b2602ec6908a950fa2343427b416d82c602c430c860d02d205b455d837f1bd20da4555437f82c20b2685d80a682db05a46f4816d02c2062c59b8577014e3694845416d9bd205a40b6837b0592111a1bdc2f105ee34ca164c16905920da60ea86a11cba37043ce90b485932bdc1268a5a83ab0bcc178840d0765058e05886190c1a2c8458d816302ef39543e886b103c905b60278d8282c72c8458d8169037a290c173808f081a058c0b0818703162b145548ec31b8a00f450486f11bba412c32e868f0842107c3db876b0ff60c6489488a882c72c8458d82f305e20ecc3508e5d0fa21f6c70c85088163186430682f305e202c45908b1b02d2058c047840d02da0ecc3508e5d0fa21f6c6868e19163605a47618aa902ee05c45628d61228e0d34541927f14b105de17982f112d225844b1836912c905b60478169037a290c1738161030e062c5628aa91d86371401e8a090de23774825865d0d1e108420f888b0f6e1dac18c41638c9218f40bb40b18c321834324863d02c602c40b6817786ee1ab435383a103aa27ca0b6c16d02ee0a4458687af169a02ec561417782d205b40bb840d03160bcc17881fb05222aec142803d21d637d20bbc291166d05b6196832b1a8e05b457b87af164a02ec15d88ea82db351c0b481bd065a0cac20682b505e60bc44e889bd112a273419f83af07e227543b686610e9a0bf2058c0b105e60bc41bd8d5503aa05b41c0838312c105b617982f113ae0e2c4b140b185e605b405889e112c61b3436889e70aa2278a058c16d0162183435086cd0bce222c68e40b182da18640b4817705e60bc41c9834520be35cc3fc87fb0e9602c44e089f307660dfa058c6190c1a10343638b37016228041bf89ca816302c48738e1305910e4e4f886cd13e225a44ff86d10aa227e20bbc2f113b210341c9416d82d206f417982f102da05dc4eb4393966e0cb419582f105220ad44e64177877627741a5912107e105b61f28169037a183419f817707760fc43b687690e9a1ff43ab905f02da1a842f3888f1a3905b617982f1076627fc347911706fe2f8c0b6895e86ff198417e81fb050505de0b481bd05e6258c0bb89e705e605a42a8858313c505de19f86bf07a9058e30c860d05e60bc45b1816307ca0dfc0bb81bd07260dec06283b30d7e179c3e883a3067e0f1c1eac9e913ca3d7c7ff43c7867e0eec1f8876d0ffa417c4478e8087470bc44438e8086f70bcc17883a306f62a321d1c2f305e225841bc89628727192431e8393018a1ab41d0439382c2062c1d1417786fe058c3068ae907d20fac1c9817687472ad401e8ddc872705842f391950fad05de06283e505e60bc41d986cb0af2276c4fc896702ee06e21bfc1630c320dfc5b1839315d2160c1d1439387ca0bcc17886a1072603141d9816116c60f9c1f586a30d4a0f543ad83c713ae22244f28e811ae606e4378804301510f5626282f10e9a1ff4344888f13ba373c17e43c7898a0cb41958be303360a4415a88831f650e8e196832b05220ad44e9437f82c60f9435086190c920cac2ba86bd0dad058e1bf8163018a18645b1860d0c7a193c17982f1074627644f0888b13e20d1482f81b90ff220040678787078e27d436289ef0a9a27b428d842b090627ac7288462878f02c41648e810e850e8e178840d0da22ba41d189bf13b60e942a8896087470e8c4e389f9074a15444b443a3868a06e40bb83a3074a15e44e243a38af2259a0b1c0c505e60bc41d1840d0d8e1b345748a0113ce277c4e489ff0d220f1c1d2834520be25ac0dc87f902c644421d1c0c505e60bc44e089d913c227cc4f883af0d7e0d1482f896513ea06e43fc816d0d220f1c888437f8c321a9c5b181d5111627cc36586bf13de27d42b186ea83ab0ddc195832105e60bc436386cd0da2105c50089e713be27ec1bf896b03aa159c4d343a185e60bc43b0839385e60bc41be838713ad0ace02b8dde846b34248374229814a3fcc0208afa83f33c8c48d8b4483bf3c8c48d8b12829f053c51841b5950e1ebc54041b3897a47c20a3ca5f168a2cf422f8035240103a614787350461038e5a98b051e3a2a52070c771002e11b4759849b0bc210ec21e84f91cfd023607183a101c20d5c257814301d2023415940e1827a051c2ff80e0828f) (ReplayFast.packedGroup 6 0x38dc0b0828d015246d437c43a3814a1be437886e31d820a348028acd069b12e46a142e994de00d405291ab160a1be437886e31d820a34802913f16a50ace07183a307fa0acc5378a9523562c1401a86490c7a0bcc17882f7014a1bc46869135032e055c1a68185018a1ab455a86a708890ace37982e902da0acc217444585f60a2450342b38142108c17982f702c205740ab8197088a292c52a84bd1fe606043788a4d1a1a014415980ac888b126422f84450302064453c8aa71fe6111e6879134888b12b40c0805115610ff61d183fd088a05c40b082f105ee0604550805115c1111607186f302da10be92384018aee425a1feca6f152a2b3c1eac03524bd0f1e2418ee6874705a454a8a6f1cea2ba20b6c035007e295203dc07b02d90dee17982f722950da623e8d2a85eb016491641df8b0211f427640e386f62bd41e38b1b05ea2a0c05d8b1303be29640718b1708be017c1ea42f581c6077c1e38b1b14b22c5c17a8b1308be111217ac0e303be0f1c58d8a59162e117c02f837b07aa2bd2071c1df14b20f1c58d837b15ea0bd454180e308b2118458985a91fa636fc48b8aa885eb0f1c1bd8af5017641840298b1281c70f1c58d81df14b205a41bd8af5097a0e8c22380ab00fe0bd417b836908023a7c1468eb501c50e8e0ef8a59002e0da41d18ea515890f563d782491e6d0e8e0ef8a5900b20f1c58d84bd06f62bd41b480ad032e05a417982f702be0f5424c8ef083bf12940ef83fd08f6432215dc4ff02c23bd20efc3c71636077c541816906f62bd42d682bb162e09b405887af0b262c4c22d8b0b0efe1dd4217843309fe01141d142bb8b6e0f1c58d81df06f62bd4025807f0c9a0cb41958b21057617043078a1901c62282252c4af078e2c6c03f832d0656129458b84d309a22c8415d860f01c62462252ca59078e2c6c03f845f094a02ec26a8b131642183c241892e894b29641e38b1b08be1104252849f02d20dec57a832d065e01ec6ef844780a6111a257c4a506f62bd40258a1907fb2c5c1e38b1b06f62bd413687af1626116c0ef844515050f1e1bd8af500fe1934324832d06560cbc1fe8a59009612bc56a882114320f1c26784cd03762a0c59086bd057617040cf89aa878f0f1c03f8e26878f0ff452c837b15ea012c2578ad5078e2c4c24b8de1223a015c93b8a82895f16041fe8a5900fe395a223cb1306f62bd47a68aa9009e0f521fec3c716260dec57a83fd009e2aa421a921d15a910d603f858487fb12241e38b1307fa2c5c223843515a9111e1e38b1307fa2c5c22e83d4886b117402f803b06f62bd417890311e4e05ec37a8aa91e86364c376859309fe473a1fec3c7162600ec2659061150610d41fe8e4d15a910d68308a83078e2c4c9318aa887fb41845418d8302c20614051908f15890f5658982f105ee3d3455481331b0649b407843c786f6450c57a43b180ca49da1d1cfd115510dee6fb837b163600fc05286f91b821cac37183b10b261bc41d1848303f60cb419083c71cba2c841ea827720d50f566ae913f162d0f1e2c9807f0d4248e21d8c16903de081c13f85e905e60bc435083810762023a1d1c1fb0c9a18f42d583fd16250dee1bd83a308fe2a0c03f83c70b0a01349438ad4878f2a0c52c8f2113622c821d1c1ef03f6193431e85ab1626166c682837f8492291a1bdc1fb0c9a18f41968321250612cc2d58b130b360c5c554915b04ee291a15ac5c30b9a45f2114c47d0879089602a8ae883ab41848028053051a3b04586407f8c4e01fa0dac3631c11051e01a81470149058e7048d071a41038e5618b21053e2a0a03fc62500fd024614b84c91f9501fe03f85c901221744071409181222c6c30c8b6300fe092430681d31529038e048917d16a6038c71e8ab4828f398427e40e3812201fc2e78fd301762d12048c07f04921864306832d064217242e785d1012209dc0b180e322fa051c0da8fd31499051e05d8146836b18347e990c31561038e0b481d5036a08a46df8053044a10f424a80e31bc108a65898b4d150e12ec14b80591f95075653b8a591496074e14b8fc91fe106d601d8461036a431402b906d14f2114c212804f02db12946ef41638c1a186403f85c90b9e17440488163049205b20dac461010e43143768a9d0f36428a0b6c16d22fa00f476186f10dea343437681b516262d3452f84f7150d06d60da8b0308c229647e48a4a836b29dc54e846120a905b65338147008a49445818b5a82c70cb403f83210c1a18642e485cf0ba2024413b81691b7e014c112843d092a3784071917d0c3218340b4832d0656193c197852b10fe0ad40b48e37050e074c0ea86a1007a37d2071c5830c920cb4195832f00f6113c143852f0d7a103436b83af03d502460b482f50c9e0cbc17b816d01c6108c7188495093a4324048901c81c7092413680e3097606d40b18af524ca2c4a0b1c1631d8506d605d917d04523ae459e416d849209b4071816902da06d405d8fdd155906d61bd822902c71be43788dc1036a058a1bdc16915ea2aa4589837b0b3605843c1416d84da0bd417882f7084638c424e8091050a22d447e8911068637a40dc40e3961a00fc5908fd5169a246c0d98a9c80ff05b4071807e836b343438b8d2e82c72a0470d8a8681c7175c0b440b18096428203fc61902da038c0b180b10c1a0dfc03f8a771496))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146e0528da5209114262eb81ab8356454a114c2291fe513f63418681089d13963099064895f0d742a241b9868a06e2129c22d0582094a256c2330be61f0a15cc80f05721acc3178524894b12cc21c448d89163b7a094c61d04e639dc0944489897a0a7c2268005000208d413d445389fe44f2222cd210fa21f6c6868e19086b458c69743fd8aee42da1f6c573051a1abc303437f80de11ec04c408b8aea022a1b9c0e11d690da637281a7030a128476b42318b52120c6df414780f216fc229408786e631a40438c61028e319c8a18c6b096e08c45c5845f00be00d44139065049218343d9414786d2318c1188b8b0076029472f879906e631a469b8c6b08ba1bd43bb84330b260dfc0a34231810e31841b48c630462319c8a1836718d50e8e1b180a684630dcc634836918c6010405286f11a1a08c4635861524a108c60438c6106e631a41b48c630ce608c45f0437386e6021c6308375809609b42fe43738ef62e2c7048e5f0f320e8c63540e99b3216dc8a0408786d2318c01f80e91716382412686f50dda0dcc63683ed0dde021c1ba8c6700ae1dc463443ed86e631b41b48c6301d22e2c7048e5f0f321bd437686f90e56093422c83ed18ce13f42cd80f718d243f410184ff1b8e044417c80d30046005c0788c2087db0e8c4d88c6a87470da41b28c6286e70da463180e917163824114c6f90dc6439a074c0e9045231b2074c373007e0da46318d5d18d203a46358615240103a61b987f118ce3574634836918c62b0455f80e886e708a46368d5d18d20dcc633859b08b631ac18b8c21026e46a407b4373845231b46ae8c6906d2318c5608abf06e631ac074ce8d01d22f821b9c22918da3574634836918c60c6e7f98615096e397c3cc831a845300fc1b48c6306e6319c1148c6b1fe6397c3cc8577211508a6026836918c608a42c98ed486e700fc1b48c631da6386a1b7cf2501e10da61b78c61007e029472f879906d21dec85a8c6a86d30da45c5877b18d60dbc630803f014a1bc43078c6d1aba44fc634436f86de319c1b9917b18410dce01e80cf0ef631ac6b3818f1d861bc41b98c6506f71a9c200437386d22e2c2778be10ef631ac25e828110c61c321b7c369171613bc5f0836f18d201bc780903718d90dbe3bd91fd18d50da63bd8c6b06d22f8425e830918ce2b0455f837318d238243788e5f1a1a1e6474f828d249a0dba1b9c77b18d600d422f8fcd0ef63f6c63543698ef631ac1848c6706d23aec37886f51cbe120c3be86ed0f320dcc634845f0ad645841ba860d1f690dce24190bf06df384463643699ace0da463384ef1b12145401a8051014a1bc43be836f18d211ac8be843f0aee164c04585b718d90dbe2778d891ace0da4633805115822afc291916118da16b49258e0486d30d9c63186e106ce318c6b3846108b636248cc8c6886cf42f41b2c615216908a62598228865f4394052432ba05e02da17bc6a7212d0bae0e28ff485d30f74772411f8cc20e1c17e410d82a60dba083c10d020d03ee07d811e85cf0e741b94129825201b403591d88253025404b826102510ace071807f056610246db816d00f610d45a2815714be0b9c5568181006a1a8420042e781c60acc099858323390ace03d816d086a2d140ab8a5f164a1a9c01a81830801089603f84891de5077e072814282db1dec0ab816d14de00ec07181df15d21b84052845908ba1bc45a98d0d043a2d8c1128e751529087685f8f8b152905b6071801502d1055e0b6821d02ae038c277801502d240dc54a421d82ae17b4071807f065a1914159821d05d609942468e66843b0acc03d863d01c601fc24682731eb1055e10e81568567038c03d8fb11689087604e80e283bf01ec07180151689055e0ab816902da2d8c6ae8b5282af0cbc07184ef065606ec03d815715b613bc53e84c315d2107403f82f305ee01040ef906702be3cac55f41df89162ba20b6c07f135d055e07184ef02d201fc0ab89af1529055e0328f610dfe397c0ab925716a9055e03d90311d862ab203dc0e300f6055c91080b182ae46240b68b05043a099405882810b2603140c186a71bcd05b60ab84ef007e05b40ef8ace82db2a54195832f05e60bdc8a38af115d205840b641df82ae01340ef8a19093a3aaa0efc03f02ae13bc54a8b531ed6165c57441d589fe36f20abc4ef02ae02740b48ae9152a2ad40bd803d02db3f943788d0d1c2e3d845678057014248220abc07f09023bca03dc15702da11fc0ea81df00a212cc211807f065a0cbc58f807b09d1077e03f832b065e29340ef8181037615fc03f84b308fe1924195864f065e0bcc17b84e51b32128484686bd02be063c4ab41d582ae01fc0ef815702da12cc195832f05e60bdc0dd82b303aa29f49108aa31a162afc93e815e85670c84197925a83ab055c7f386f70f6246a4811416d896601fc1b4415781c646ac0b682b305d2055c05286f90fc207548b28b0083ab46ac03a84d3200a11b475b8453051a0d94586415781c60acc17491ab02da05a40ab83a3014a1be437187e1069a0b9c03a84d3200a11b475b8453051a07541b2c5ad1c950d361a686f085cf038c0b481bd00fe0b9c1788a4503de029437c86f10dc63b0413f828d07860d941b38b290812401c17188350842107c4178249067e0fb4682876d0b321e3a0abc2f305ee0dec0d384a102ae) (ReplayFast.packedGroup 6 0x77c42286c510ae1a341e086b30bda0b6c1be8833021a02dc15b42db908a1b1442b8655069e1a1c3fc880f0d1a0f04359882b100a1b9c30684191ffe3a043e887971a423e7474a883107520b6a0efc211104a076c0688855063a20b4188883710560b4c2ba8dd70dae0e043a68575106e214c41983bb0a9a3fd41c38f0f107e06f411b832503bd0e061bb837d1ca620ca188c0d1005e007c013802d06210c76017801f004e00b415f883706231b1c368828390ae0a0c87b42db8c4a0312152c45d0d91076e42a8211104a214c1a786890ff2203c18881db05490b6642b82838ace208c2af82db1081076e16981fb0b2903461088429084e03440ed882510aa213c41b83470daa214c34488050dce0f644198d5f0cde1712120c2190795076e06881db073e20aa0edc82b042209040ed82d30516209442a882d03f608b41528852848303441a982d307a2105c0ed80d1042210a4212882510aa160c36988530f3a33e415285d503f63bea0edc85501a20844109835310560e7c7d0831c81a303441088213094e00b442988311056076c0dc80cf048210341d283950eb2207a120c211104a214c1a7885507fe20c489387fb0e96076c17e81fb0c8d076e06882111056084c16c83d11062215416984a9004e127c1bb838b070220cc729810d016e09042f382b681a30b4c3cd81fb10aa214c41880d110320a0c1bb838b0df60e040ed83cf10650a0e3cd81fb10a6215410888251062034440c9119100a1b9c415834f05a610a4212808f03720a0c2ed83f70daa20dc67c83bd10590fde1d28181103d0a0e42a802f003e009c016853b0a7243da068c211104a215488c87f9101e0c440b588050dce1fec3a5882b069e20c41698283011e06e4068811907ee20da141c2d306ee0a0a3cdc211104a2154429883120be1fe4407831105491b2622d8bb687172154418838b103d1af6412883103fe21222e2c31d10a9084e412884f058a20da108c21110aa1714415821306390e1e013849f070d198606981b88c8f0b4c2fac28b105517161698595850a20aa291c0bb102912b63488411a41e417a1e5c66f079508ee214842504750d161a2900887ff198432a88a286570cac6a44237805e007c013802d106e43dc0e488188423173c10883590da21b1c42b85c900fe00bc00f8027005a212c429884921ee404c3fc87c9095a159c416855f104608dc4204211842220aa1c3d233056d0b6e21384250a45084610882d3050908464158211106e215441881fb2366214a169c2d3057a10a421188550c4e099c42986550d0a2014373831d0b5620ac33782db05a220c441b882d067e0e1c1de431d909e178c42443118852109418e822d045e1e74416884b10ae33dc2f6900285a721544128627109e214c88c87f9101e0c441ff86d510ae36ec169882c87ff2094313884f10a6446440286e70ff61d2c2148427084a1b2441b82e307b233e441985db0baa357c29d85350cde206441f900110610c4642a88250c4e214c32a82bd005e007c013802d21ee1b6c369840b0822165440c85f510761e7484181fb07fe171442481ff10620c44338879a87ff215431386db0da6214c32a82bd104a1e7484182d3093e07ec1ff84230952175430286470d790b4e169882a8f3b10a4212822d045e20b467c884a8beb214c41282bd08b235dc2fa822d1059165642a86270db6102c017802d003e009c87b884f092e127c7118539107613642ca45398a721e6e2a6883e87a7007c0138d5a820304041e943d9868e0eec1be83d88087010c68146cd82ca1b323c7c3431b151c5e242908888670104219456389a2158a2d0c5a11e7511262d49092855f0abc22445bf82da1c5a240c4810b7d051e26881468f0705b4589477582ca38b23b3c0351cf51d861c08e2e8e8b00f43a2421f890e087a02ac1bd00a91d660ae8d668beb10a42128e7881a30ddc418882b0bea0e94068881e8e9f068c0434233846620b23a6c3991ca51d261e891668c9b193414f829118091d0e33f86931c49047e19f811e8e6b1d2417e4725806a117c7048e5f1cf51c5e15990b08b83130c2e841c1a3c23dbc0e08d9c847708ec2e045ef909617bc42b4711867e1462381c83106f220ca37dc83710aa0e1c41846f3801e0802377c45b201a406a375cfe306bd1ba60548d390ab51b36007871520e91ac603791808d3705fc3de468f8302309a339c18102f62a92326ccd5051e3062160c90f11d20b0447d4649898e3a720e9c61103a51916026848524c11906159816d00f62b6a31ec3e50c1a0b1447846398d2a1ab2279c17b1861136e77580a481f713cc07d87110a150f6616283ee85cf12ec26d415382a60f64173435b8756273a086c3990219076e0ed835a877b0ef41f743f586960fd46bc86568c5f12146fe45ffa0d2029a2fecf8f017917d61a191168be71a04121833a8bcf180412186068bc31be437886e31d2e1c3227bc4f7052e13243d545d1851e47c4002800104f6342440345cd86a23ff22dfc04d1cc916163418544836706cc5ca862503662e542c28d888b7b07b48e141b3836636222cbc40d1b6d06ce0d98b8f03022de400a8b91078f04cc28a83c68ad712f48e441b383022de42b481b3171915a630a8f8c836706cc8bd8b9083670af426b8041017606cc5b3456388f216f48644525a04a3fca291c10b0a55)) (q (ReplayFast.packedGroup 6 0x11d4136831d0fee38c485783c520fa126424d8ccd03860d5c1d58d1f1dee1aec34f431d890e344a089c039063a044c8fe8b9f09de2fc41a2828104ca3cfc37f900a868b47f425b841d191608ee6d78ff2822700e40b48345173e3254089823b068a325425b8c8b069f00fc1a5c5770a35044e25b9285191609b4089803d219e30ca089c26d1952325430a80a50df237043f08deb0b26044c8db431d896e107418e834b08b2116c64e834f04e610b42c9870d0f2a1f44378873d0bd20294053838324cd0d6e3078de8869f0d2c22d8c9d069e325211dc23b0b822fc211dc26d00962b7403482af0a02055467f81b1032e08ec043434f8c2a37a21a5c34b23fa13bc5f88f3f00ca12dc37f877f0f32285a1a5c4b7083a0d1464a86151fb241621a2c4d70176494430a925317dd0c7625b8b9f08b647f40208b9b04b318548324247851a43341fc84031a3e091c0aa408d866e023412c43159cbe1cdc1974311851a05ba184c26d219d0bfe032891e846b08d471442f38aee1562176c4590aad0b6e3ee916885b31a0483b42a19a1a402a01cc13b007108d655e86fe80730b6c6468ff31cbe1e6437c86e30e56054c652823505b2187401c82a10512102c760828d216a15dc17685931dc23f3a176cfd3228a30d41248d3b0bc63f3a150c2db191a3fcc37b87b10de234341768153194a08d416c861d00720a845f984bd00b202bc487828d09b20b8420582ef193d0a867f98e5f0f321bdc3d886f90e561bc430e82ad097242d42bb82ef193e0a841248e211fa630d469d85e3113a1c32177c1830ac90bb616d82eba32232320a9c46102a50b4e2f483c9040d08d616c8cad05a62fcc02c82db191a0a7c11a849085b70bac16d8309194908de2a382370a890bae16d8ca508c2135c64b80bb09be2fca16dce8705b3325c30a90bb1c110b4e26b8035008e382437c8e5f1b821e6430790a51cba189c0f285750d42414464f42d189de2ec45d242c3803e03240288030856f061489642a585da0bbc36e42838ce20d5418a42538756444a122c3ab1f410906383918c847f068c26381711ed108ee3f98c32846f19b47224233854a335c2308bb481bf184427b40d981be000c06c421380ca130c6ed80031ed508461aa82151df507ee3ab910a83bf007c11f82450061076e3788ff283870e5c666418da2c21de47044153a3f23822086c4ef19a1039e2be8da681cb453c88540d182f63d8a017c03f1ed100b67648f6c804f0194863401f803e043406884a90852109c24f86cb0d82076c01685ad0c02214c1a580e505e219ac017884f10ae17bc1e080e707de0ddc0a986510d161acc40987fd1056195c013415386522c8c8898267220208642ea40e78eda1ff40ed911f10a500be07280d1003e1b2c086802e81cb007c06886c110ae214c01685ad03b6007c06886c10d960f04072882b04221a4442788310bde1042072c85301ca20c440681db0782214c01685ad003e034436086cb109e17bc41986b320be18b43fc87c9105616bc304823281cb076c1e0885310620d2c1bc8518805b214c01680d1003e1b2c427402d90961a0401680e503b6007c06886c10852109c42b8831104a0f0482f8dd910021c0c398882b05e61a543048651105a199c35e825281cb00b40728681003e034436086cb0952125c2148423084e127c11d85cb0c0e13a42df8dfb1056076c068860905a21c0c04740e583b6007c06886c10d960434109882b0476084442b88310bda0eec256402f84260d6c415402d803e034436081db0d0219ac214842705e2194434a81c30d16109401687f9101e215c0c686b30cb620b2016d11f03b5007e00f80e4804f0904424401f805e00b400f802721ee043415e80d101ce20c4178866b0e863a12073c10d106e214c1a580d120be20143738cfb0f82208c4198153103e071c1c2831881cb043441b81df1db6039c068882b075e039404780c50c2a213a072c0e71056077c07281bd03f6084406883af10661a540a98391104621241df83f510a508460688833109e1824161882c83f70de40fd80d101ce20ac1d786ad0d260a0a0efc0d10d7e0a0a0e1c3c107762292072c85303be039c08680d101ca08443a186d90c1a070c0b086a10852108c2138dfb15ba01046ee41c3850e20aa072c0d101ce043411b80e50bbe211441b80d10696070c41f88311426208c32c87fb02a61d2c419837905fe033c0ca83af1055077e07381df03f70344335883083bf0344355819510a6033c06886ab0ca60d140fd85f481cf04340688423003e00b4073823703d6077c32986690d56199c3358f4709e62164437887110f621a40698c330b360d120efc10d01ce08dc0f5821103bd0a0e16c8844842301fc76d8ae883b7043441b40e781ce0434211802f003e009c0168837103e43dc0e381db00fe1e0c4278edb15d2360c30a81811569076e017802d003e009c87b81db0d560342073c0d1094e00b47b280e683bf00bc016801f004e43dc0edc0d10e860b62073c0e70e26207a073ce63103d0396072866901cd0436068802f003e009c01686c30d9e0a0a068c21107a6034442a802f003e009c0168853062220dc086881f03b6154487b41db87121b1442b83c10aa60bac41f853710310436108882503b6034442a831d105a0c4441b882b10a619541a786870ff2203c1698027093e) (ReplayFast.packedGroup 6 0x7562208039250a02bc0ea928515fa2be405782bd0e4a0e220eacaff057a1904220803903aa2fec22f870f0e7233021e9c1811ed10f3e75e8ff2879705ec8f680a287771054782432b8c3a0caa1d2c30501e10e4613991c08253187415e82b304e60134763812886570ab416c870e815f02bc18dc45b0f4d08a681d90b8815f08a4057831b250a32e218dc31b04520e4418d8229250a12dc20e8441065645ac01c432b9e3212245fc431b845232cc0578cd5083a08d607f8ff284530c6c05782291982184c25b8441077608d45d4832b187a123c3098fdd17f6438471443878d42165a195c613096e0ff211ac4b708be00d42724229815e08d4114423b8afa05ec7a442358c2612dc22083bb046a3c641ca839e846b08d41ca8613096e2dac8ab9165070e00f41e38bd2845312dc2208615072a2ebc8ab80391e320bfc60040af84520e9422080e3015e301411d8b15065600e4659803f07930d8c7f243a5815e08a411d83c9096e11041d280390c2a455a1d2c4d5091e45547ee8e0f00661a3c05186f10dee1e4c3d8857707490f262b48bfa877b123c30c91830d5e1ae42b68c53235d0e96247813d0b060e9211dc23b02762eca1d5c51d246d0e9643f8ee70a3a13fc2b685550d5e1a8471f423b896e10741ca823b17510e0612482c521aa0262114c0af074a0e440718381045238f49428c3a87030e4471e838117a90e4622083ab00723fac1c843ab896e15dc71e83ab007e36a422f83c716fd0eae1e38c3a874b0e9418d8615096e11041d583bba2ae00e21d5cf19070238f45e943a586360e5430a84b70882455c01c839f878e38f45be4395896e117c01a825886573d1413a85d6815f0bfc1ca8577065632cc01f8f1f091e019425b80ae8657121c2bb8065096e38f41cf8ff30de202be68680af051a0caa1cfc38118750cae30c8065096e1104686877d0f263db419580390a3a40d21cbc0cd1cfd0cae225856d0b5a0caa1cac13b05fe0e469428ba6871302745d4436f8afa00e2143cb6d01762eca10fc287043d036e692800501b50d3e1b087d486571abc30141d5842a2ea2045c59303a9009e045802685d704dc06481891be10b4657784990b1108565fd84ef196507c6034832a805b10740164169855a0b62089c4ff0ab9041600d8fc4807700ec53a408b9cde262428e917e8073041401c8ba1011609cc5718adf042a18740898ca502d245148e885930b5216b464682eb007e3fcc23284d90df238643c4872b05a230d40c08d3d0d461a940f887910a061d8a168d1ad004607bc1b74169820a00e45d0808b09de2fcc25e816907fa30d20b4c039020a2e84247808b09de2fcc7e98515026e16a4646803f1f2a15aa089c1050116187401c8ba1091e09cc2778bf3097a2b940b4842b20e21bc4686842d0226164c0248137235a460c07b802300ae01ac27f80af1a9a03c4146866f05ba08647ac4215820a00e45d0808b09de2fcc2448cac838712140268214811704140e18bf3097a325c01c8ba115ca05a41688ca5011632b41a2834f1919022e0828c970c2a070c5f9829701162452168c105192e41c43788d0d03862fcc25e803917420b44089c10502250b462348057100d070e01c81051742325c30a8069241a00fc01e8c8d0a0230d2045c105194a185401c8ba115c62b7c23287810386022c61a41c3807a3b0c6fa86f10d461a948258421083e1faa089c701186904261b6889e820b0414084861d02260b4424382730386041408982d1071205748b24389890e09cc09b8f77004637c40b083a286df01347e98515026e164c1b742d18226041408482d104ce16a4241906a85a300e45cc803f096e36c20e1c5a90bb90426082810904e6044c3dd81050072135c16881c3096e107411d831d891232420e1d28517d90426082803909ae0b445b484891749041608480391736044c0b48ad7020a0d1418e41098212041408980390712070a10ac515026e36f404d8ecf042a03c21c5c485026e3b3c6f8438982d216a41c48487068a09b458843898b822da20e1c105022612dc01c81c30702057425b834a870301342418aef0a2a3f4c09b91eb219e125424d8ecf00d601b42e785c701e2415c0b983f282bb00fc01e8c2c821300e40848b9b00d2044c1c082310a0205721c0c109063b4a146444109822600e40848069063a044c01c8105021212dc0b48229069e18541fe8c2c84531214034804d09aa027c75581370a2a3f4c3e38f77093609842e785c720ae05cc2a1833b0b1a041a084c4b7038608c427f85150211070e1a78b9882bb13fc3b18c2e82131d8c5bd4105845204145f78489193504161148109022600e41c09285090a05a41c3831d0fee09b42d48231127641f40118111026e14dc2ec8e3109fe0be466681c307520eac34084990c8a05748d08d67020a232c14b8bd0821308a42e08bf6803f007c08442e9803e0ba211ec01f0479041e00f8106870b007c88e4217803e085a1c1c01f096100c600f8030845308a401c8113070601a49428c890a0238f461742298072044c1c184850c2a01a425b82290b5209b4118850109fe17642d6838522ca001486543858ec630e2114c4b7070a08a41c3d165007a30b4045cfd30e2e164c0454385869e32421c1cba5070310741c08b990b523f4c71e8b7a870348547f9437d82e2021a1a2c4870b52))) (q (q (ReplayFast.packedGroup 6 0x16d46fd86db07f6101c10743cd89061dc475985b709a2005c34185270ba6492c92a8e7e845f149c8be85b508ae37ec8d183fb0a5a1b5421f86b71cfd01863088297099211140e98d2f16c238a47c990ed0bee08bc8548061079a1f3a2abc4ff23dd15563508db68aa70a14487431585220c5470a455198b604645e4453b8082426229cc45716bd0e0e34b83828a3302bc66845098a12365a27bc03f0ad512c69348c4c888f111c704444f8aa623621dcc477096212da1c2c527089d056e0c3815a865b00d40208bc48077118401d42c3803613da0ecc32d0771024e1c2809281430284161410183b2040210ec6650f1d070623b821c808b01140e042e78c1e0b9a288c6770b990ee619b83b88a0700e4655408d811a314a27dce53140509061208cd686a7012c827809906a61f4a27bc4fb020d13a635d8ef6820f041c29544e580de11e46b144df859241cc5fa421b89a201bc2588479028e4562107c06f096211e425b401f8606083c10d801e896f3dcc7d4833a89631a0c81944ad9f0203c2254c1830189129e1f083dd0c0d05667988158893f01e4071449788d642020ffc8cd11ae07fc46344698b2636d21bcc8fd11fe0de4480445f831647a222dcf0100ee33d480a4423897a34343c983ed20c5034e87e80d304050e3626a8607071a3a9a20cc8090de1104602c80d0880b3f5c7ed43f5897215dc38e43c588b23f6a1d3c4791d5900260048f68873f01bc77143958092039a1c0c45922750b1e1c082c6872300fc77a820709fe393a1b2c2fb02fe0d92120c763189105760ae86e8803f007c19d404385f61a6c02182410de90d9637980dc869b00fc01e8c40863701ec2df42c9833e1d3a153c03d201d0a967418c6e854343c48388ca682ab31e40aa4287a0462fd212ccfe11fca021a09dc3af074d039e05080c90061038e9218604815f04ec05780e722f6038a111cd392055038e05780e31d0e039a071c41d096e1d4c3cc834d01c63b0c1b28b7e844304cc1fa41b38142032415e807b00a60a041858423245e168c808418d82e206ca091c28104ce435a073c13b01ce038c92980af074611040c18171030205ec5dd8b9117060a8401c40e781ce117c7ed80e704461e62073c12309ae039c15e85bf01c610745b88a6304421c3c0c68bc68443110415280388247116c37080e78636039c11080e303062eec1ca808e81cf038c057844104b208840c0817b02c205c401c8287009e360c09183950266039a143cb83072a311a110c2590442038c5d986150591096607184b709ae116c020825924560a1a091c04f16e2298c5c8809f034e1b940648b070942457c0918131047b08f42fe42a182662c1a110c45f23f23aea071c0af044245ec071844108d205ec07191fd054213bc15382ff9d7a029a153cc0d0afa2632150c22101c602bc13282811a9d088605780e3044209943dd422181c611042348221084e0a82110c2a10442038c8fe8c4f1d7a382a150c0af01c609943dd822101c647f42778bd9181a00f4123c17f0ce9088605780e304ca0a0415080e3088211a407191fd044205d455782a7015e0af40ab82650096122462c861d048e12dc2268d15000a3b62153c0af01c60a0413282a101c6110415384688443038c220822108d10a8624385a90789088611080af01c60a0413280a705421bc2110c0af01c60a04132804b054e16a411081ed1f7e029a153c0e323fa13bc5ec8dcb0df2370437180e323fa13bc54480af091e0e4460c8621057a055c132804b0502102c866828d054e0aac13d81ed18a643bc82740e7830605c420840e3815e0c2420c8181015e09b407384870b522c4417f80e3083211040b8818302f6308c047803904da04f4202810522bd0bfe20c818105fe02bc0738419088216a4718849904da121c0b08497073e04f477781051f0e05c40c1893b179e411c5eb449782f600e220cc41901ce02bc2d48487096e029c378877d04da04f4777887f00ae3d9a20cc0e7015e16a413684410072029c72f8799149218347ce408b814e1bdc3d886f91b82022c81540e781ce125c24f82ff0831125e929841981ce125c20c849f8302311a20cc49701ce02bc2b0841908b21d540c08bd8883302bc25b8259007a2ab439c8418892f039c25b84d708b6010405d825903022f52073c0e70dde127c78680e7815e039c22c845b092e1d5471e8bd8892f039c22d84410072125c24fce3d188d125e30a84919eaa029a073c0af096e135c220849101ce038c01c8497188e301458a8093102a424224bc0bb1b26141c5ea40e7896e124486080e7188d124630a85fe88d3027401c44298306023a213c0651ee1087e2d4826d1c66087a212c26d0f65108e32185111fed1016136804b091e04f4777904f00da101418186ea88333164557809317b1105e0978b06882331cc583808e880700e405c8ea90c4210542c18cf31d9a098c6e44129890604a21ffc5770aa90fde30a822887eb14548eb408b811647721ecc3df05c50db60c3836d02b50e7e24387548713065c3f9418d8c1e08a2057c18d23fa02ba0c6c18d054b44fc0eac6f121e1009e0bd8065004d063694281d50712110401c80af073e02bc15e803508be019420e8e09031a1bc472f867b054a1d9a1cfc09d073d0e260579285088200e415e8641083a04ec04e8a5716d61c3c2bb8d9f175d) (ReplayFast.packedGroup 6 0x10fa021c17b0af240fa013cf77026e085c10682c30a850086013846d004210ac02185a904623f4c04c844909361684118850d0a2612542d4805308da157c3d985d304d6096c2d685b7032a41845378b6301be2a520cac58309fa19442b484b6813313fc22081950ba618442db80988087009c0108042832b2524497890f048a48c423140438086065470486f70f621be46e0846d078e06b4822855d16c6331c62f815d03021f7a0cac0431c121bdc3d886f11a1a1be439581c1034a06546638caf019e3f4c1268f8b213a164c1018c1f037228142e388f6832b382437881c10dee1ec468686f91b8211b40d281950b26174c2ee85bb04ee0d746578c5f02ea387408c85e311790706308884d1d0106566908194834b0f340e08ae8832b0984657404388da10ac53783cd179a18442b34027804e0f1c0138021008606542d48483046213fc3d985d3049216b40d680351c121bc437a86f70efa1bb43d881a50ab6060462d41ad8d421a9c6db840d0189069625f805f089639040414195970e38f45e44101849a36d2021c483004e0084021810116a6330c62d803d1c1209340c086f90dea1bdc39587070f62057427f83650ab60e1c062415d8b063b9c088812b21fa164c2ee83231a81040601081b5008502e677b8ee680872f249428bac804f008401385a904623f4c27f822f0af24104198903e804f120c01080430a26143428a80270aa606942e985dd0d0216e42d9827706420d6432886b51c1a1aa4145819509e62322013c0430a2a143427f8021090610ac21b8553034a009c5768ae9186e39fc0c090410d6a05742ba81ac804f164c2a981a50af209d4013809f0172163414281071206242448889070a6e110c45a890d06a2171c34488e9100202048cb40438042120c10e8439087e3f4c00d80170aa6069424a849b20ae174c2ee85b90b660c8c13b832706420d741aa8d410a8615d4295863b0086094c1428c8f0a0620a425f810080870c847e180430faa05640ca8cfd073248e2129c0b7050a065c4828911116a23f43b78660843b0084241842b043a094c0d28aef0936127424a8051019e120c21582851206241448882830e761632141c5330cb220043fd87871afe118c28584f10a3e041c4834253819e243c499894905160ddc0dc8923060a094c1d4844f1295087610e822f974606d4281421d8b26154c3088261043a08bc2e082759792330c2a890fc843b15e405c828512062444482853310021fec3c3874b08ce09d44748277043a0d648de4275858a0204721421da20e09dc47e835d043a22d2013c027045f2dd45fa8bff045e2f72130cbcd198e317c117c11921f90086212802083f316545ee41a58c2206948788cae80430cf430880211aba331c01f86111aba2d8c24381f9195e04f42d141f98c2235745b18b6500de0134243857902f63f9481f90970de213fc35391391ce6031424a8c1f0d6215946fc4155845e16ec0aa410183de1d4c3ff87b9051a0e32021c4df031e359c4624021867a18440268487004204f409b8141069a010c05281a502023b1c04b805705ae347c14288e905820b141e88900820304b409e848704c207e427f85370a5e09d408083350cfe06ec1b84275952a07cc57441018a5e14dc096804d18f2492c080849502e6129c2d984e906e104062978537009a380c35d856102020dc20fcc04d1b7a10ec2e3849503e3126c0714043826e0d340968141027a18440268487013e07e403480431d8e02940d28ce71d4e07c426a924b0c0e0e0c70141f1892a126c30284a70b7205520d2c1a50de1010e02684870492010c718843b0b2613fc04c90f31b6a2c2204cccaf22ba317a021c495093607c482b8b6480430cf402684870042010c00c8099004a3edc04ac50d020e21fa021c611090e09247db850d0a2a0d3405286f90de2374c0218e31092a126c0d290570ba6407c2d98ef70d6a1fa404a8226834b44fc67740438a2a0d3428684ff049218442c9859f0b8e010c2cf8487014a1be46e9858310fe06942c28a51046d069635a82270c0602561f28e6a80870d346638b6516c6317c1fd818100860312010c5c5067a18440268487012a026c02b806b004238c48578fd3092a126c27f834d0506029437b87b10b5e415c16b81a502e616cc82b8487009a0254035807d034a3bdc25387490fd20a141bc4021890e01342e2809500ae0084856809b067a18442e385cb09fe143428a8107069a0a0c2a280a50aea1bdc2df87b10b5e09d416bca951ef22ba213ac487013609d4026809500d601b401090ad00fa069473f86b70c060a1416b82e906f30f5c45a88e112020de409045cb890e013404a806b00ae0084856843b0a86125424d851d0d06041c32781a502e632bc8638c1e8b8b01a478d45bf8ce640fa2d7d023195d08d65ff8235183d168e43f820f8b063edc02684e504c201bc341852902aa378c6db85611c06354424a820e8b2b131c2e845699bc6158219ec487067a16a48fa4567925e243c4a48467246209122b2c22f0b7614a40aa45618d6e1b6219ec48700fa10ac19e8467050a285219ec7891006243c4a48245a0261a24342905f0caa250c19e8923048a252a015c02b0585022e30a818301150fee20683fa8abf11dc095852910fd15760a3901504ee0c841e643fb9bf636da107c47709fa1ac486485270b76)) (q (ReplayFast.packedGroup 6 0x46e464340c79812068c63b403b80de0e9a013c243018e0084013803b02a906b603a8f010a4500ee18d8637007611ac0d69177079a12e40ed860f03f106b61e68c9b0c1e21346cf403b897206b401d80bb04d62eca01dc1db0c1e12e401d81f9977209d4605403b88ee3c042db8eb300ae174c28e8593218e2db401d8c04835b12e464a8dab173505560578bb5006a00e425c8fe71fd2076c0bd84010de208cc2f185190e1a20a46d98846804f008414580c704860c6c0d6809f017601a401381f9009a11e4840852922fa115c034815483f302ec64a81db1aba148a0edc17b0921009e25c831b007215ec0578b1919a20134242817b004e3124120921b1b9600f427f860f0de210046de843b19b21e4c350849509360b12013c4850a2a0bac7bb8dbd18ea09242c9819b0602009c65a41ad835a02640d6839f0c6e12e46ae81db0c1e12c440a41dba16e21346cf8c4c835b02bc25c831b0072301c58c857b033e06b4026848502f607cc75184ff214a10ec66c849509360d1421181db196906b605784b9091e334402081ad03f203421a8d0a51b4a3fca130c26101490d2e23581330a2a151a121c0210516031c2c1840d037a0ddc2bb892d06321db43fe911f1279084e2aa840081333bb4037846f0131083e3078f48835b334412085071891031e0d680210516083c5db8c991fce15e41a886f10dee334c68687231f16302489f8cd71b2e065c68d8c4b19322edc7f386f70f62408c27f86f11a1a3e2c6048b1d063601441a58cd708d6365c802908122fa0f7412185290be6031c7c083a4841f32641a88cd3193215e40bd820f205a3bb41cf8c090222312c0cf91f6841f326466b820f1812084c0328c771ee20bac6254351817640c460483359ce61bc2107c06919ae107425f820f18960a0e6d78ec2841f121464c88210a2a0bac7bb8dbd18ee09242c9819b0602009c65b41ad80420a2c10781ac83d704cc0c581ea835b0cd45db840d163a0c6c1418c090906089c6db83c7035a1a4c62581811d861bc437b87b10ab613fc773813f15720f7c7f7913f1d36335a141c03505050d2e0da8bb6866b2edc01a8cd301763024141c0590b06131c206823f18ee061c81481e70266065c1e98c4a841f00841458283066a0c6c107433585060c3666b84bf0b0604f478c8c0900ca0cd465b822118960604914803d1ed20c3463b433580ca3fcc01f86f1047e343463b8fab061b065c08e428399a602ec604830d19ae334c05d8c09081a2c7418d858308f20a0c19e430d898e0104032823f18ee160c09e811d032e3eac7b486ff0302397c6258ff3082e32da145c021061a0a2a143ce5f0f320a1c7ce432f8d021152145c32f066a0a2a187c1830d4e15dc1778d3b0f6a311c70c812f0f7a4544659428b99a6023c0c186a7014e1bdc3d8855b09fe120c11883c71dce0a2c65b8c4b061e0bec47e433da06e336a197c32f066b0c8c047432f811e3264196c57903490c8e2bb81a4861b0084186808f085201041bd430d8176106c0478c09030601042638d1685d300e40bc8cdc80c3374c3f08d0d00c10b6e22b8b408543174460a42879aba2052129c04b037709b41bf41259d7e1f1409281ba812709b4025813d1dde123c00c8025012509166ae8c188113160c23b808881c7106c11440938a8e151427c8106804300840718093050e094c25c80af048a2f0a143c09301c6008412980338c2a12e40578577216a455c85b85250a3606943cc803918aa32f40198cdd1cbe04bc185918b014e05c463e409384a6024a0fcc0571b19024e0fc80e3004233a425f80930ba2305a049c09306c60a82049c4bf01264a1465f4093883a2d240498ced227e1d4437886e3065d07e60fc82538176106c07190710de2386411ad13f1c561e520fcc02101c62f140da8ce8832b12e40aec0410695038e12980e3004205740ca8d5d038302ec20d90710de22d4411a4195997e3fcc3788d5d038233b20aec37501c70084071815d03f20cd419680a50de21bdc0e087b1032a2e8c5ba8bad179a1fc42688380832b106c23b8b5117fe2a6411a828705d2166c26885b7028e3c0480a84ff21fa414c011801706460fcc7dc415d832a02ec0ca832d014a1bc437a877702ba2eb43f8859b1f5a116418b84ff1dd22e1a0aec41b08ee2d445ff8a9502ba3eb20cac2db0669038e010819503f20cd419680a50de21bdc0e087b10b2a2fd454a8a99183e0ba42bc853b09a216dc78084770d420e1403c830d1c76038a174cbf522e62f720fcc0bb05421bc40e0904d19d9065601082e9066a0cb405286f10dee1ec40e081f908362d4423b8a95183e157c77484d108ea40540a3850f0a2e06520fcc1f90302141c0d6855a866b165460b42e9804202ec16dc32d014a1be46e0904d035a411467642d796a21bc2162c3bd2306182c30086d507a2171c629809a858711a47e942c1892a3f4c87185c71bf10a0e0378ead0ac6149c9124275806a10420aec4ff02b909ae7f38fe90de211649024261800e08a204cc099210e14bc7fd849508a1096e824851b234e1e62010c02104a7185442683f6848b00d41a5422fa102436c74d421d831637ca107c13d0b06083c82e419584d6065210bc649041b00345a841b9898a49cc16d41a9a102429c2938dfa834b060c4c640df83520dac0ad4099a2721254026846f23c6) (ReplayFast.packedGroup 6 0xc6c08981d30e4200e20e9c4d706360386268846b09fa18742db80e102e6116a089c0af03a607a45f58bf717be30742be8fe702f61bdc3d8846d022630040fc898d182507e60f78f7f05a1044e54f81b31f3e044c60941e9815e065401c836f02f63a1c5fe898d1fce1be4371817b015e2a2c547821e83a702bc01b818103a62fdc60e846b1d8615f408c86f90de21bdc72191fb0e561ec41df8fa7180212e40ed82f30bc61c340098851040e34141918dd883a7135c0c080af032a00e41b78a8f15163b0c08c86f11c32390c8fd83bf064608d400981e91ef9070659c803906e6328a0a5c011029506ee2be90a51ce61e5a0d5c499197506562688477027b13f47dd410f88ee1b541d59080812b02540e083a1012a043c26b831b027a06540dd80af1fe61bc468681f90356082486c41ab951249120cac0af046632f209ec095021e135c18d819503a63f9c37887930df21b8c09e80af03f23f9c72f87990b4e42fa0cac0af05b600d40de870f035504ee1b58eae812b043c26b831b012a2ea409d8b71032a2f1c01f853f014906560578bc314c6491209dc0af17863fcc37c86e303fa401204ac10f006a025425d813b0afa05ec107413b844600d41144095812a043c26b831b027606547f386f11a1a02bc1208f8b182909061198fe70df21b8c7608209851a082209dc095015e043c09d8039197a30546758409097a3fcc37886f71cbe1e4c3d887990c42160c8a682270d421abc2bb8fdb0ada0ffc22c85568277025408784d7063608cc70486f90dc63b04146813b0413187416c9244827707bc70486f90dc609fc76086f50dda1bc46868dc1006a306465484bd00b20a6431380ad032e11dc2c1914d0d4215046fa85e90492166482a82090a221364088813b144108ce57f92451981025608783a1012908a63079248844700d46458ff30c1e397c90f8df4812b135c18d80951fce1bc43c986f90dc604f426b831b012a02bc1bb904d197a02bc7f38b3f16761be4371817b043f07bc7be8ec1078607a67f386f102f600d425c87210802010c386865f02ab1a8c8858421083e1d7a09ec0af19d6330409e819708ee12e4840851d22e104f60fe8e9a812b02546458ca91fe6397c3cc8039078a42fa04ac0af05b61c3c0578095027a3304640818b1fe605c440e9212821f3e4426b831b021e05540e0c323177505560e08155006a07a42448c0c8383135c10f8055043e3f9c37b87b1015e0704826909d19c1087e01a80af043e08a411181e919b908a601a81e91939088e03a8267015e0b6c88a910f064a103c18386ea843f02bc16d803503561c3c0e941ab99d632a4670807509a6426c6a483111901043e7c881ab021e0556057815503f30c8c66e415584ce05540ddc32319c106ae7c884d7063606ac02a81ab0bda06ec01c84150c4e453413383d9044d07a630781e4837707e40dd81d3864632720ddc4d300ea17b484d910f1a92064c46482d5077506ae0d581bb17062eec2188ec2837706ac0578fe70dee1ec40dd904d0383427466e41bb9fce1bdc391857d015e316467591e51a3506ae057813d035643445e141ab855a07e475d86f11cbe1e4c3cc84b90aee3f6c22c822f080504f60578c591952025409e419595a63062091c2ad024505fe13381558c3a405209ec0af19d632041c48d96825f0604464410f821e04bc2448bd8825f02bc76186f90de237046868ea104ce305423b91c0821f12245b84095a136069c7548cea811717ac2c987df087d01860458033090e013409e806104da3bbc7cf8019004a0252030c0330116009c306806109720f1c08740618066022c1528fb70a1a04f42c1905d0a560184206810b1b0a058408e83c71e320d3405186f90de21b8c68681550482439c186410f8aee02bc29290b7187d01860308f190065022e019804d004e022c272406180c2023c013860d1bd1022e2e485cf1bf212547fd406180660134013848500c213942e485cf1bf2125474740618066043c05782a5078e022c6078b2b19ca2c9c0308c50821f00cc10f8033018a0f1c7db84a909fe088c1354033825e00cc0878f23162a009c03f813d0bae06ac0f4412f821e3c8c019808f061e334a087c033021e301466980270c1a04f40578cd100de3bbc1ac8cb2821f043c20d80270c1a08a2087c033181200cc01386190679024e17d817f01a900ce019802700fe08cc0ca80330126009c3068297015e0d5462a4033832a0a840198093183212ec013860d021e0ff45ec410f8c1a043a019c09305420654013860d006602bc097806f027a3bbc8ea82c4825f33ac59d8b3f18aa01860308ec280671834024812f006607040dd824903a633041acc57709ed0a860498195004e1834150810f17b20d5685d8ec2821f02bc60a810f17ca42d46d285f88543065404980af097a35741504195832a024a180c06101490b162bb856a852f01a4024812f21d10706024812f06fd018637c80610de1024e013807f0c1a0a940498ced038208cc8ad8ce91c7a315a0e0cc17052e132422281d30b2609248db85ad0bee1f743f18e5f0e0a10d2049c2a5027a024c0378eef0381024e152858301260702152c619004d09061208bfe85173514053426b869a3fcc05181811881090e38d8e2884830a940328cc2801305c46d68003001108ce22b850883f3060c4a04155983e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c04c84d70036057427780610072336430a80a0800f02640ae801b09de183c25d84d700c20dbc01c84e10f2e08ec0038e8082bb057404c803909ae006c0bbc09d00c1057633c8099015e30740578099003607cc27f84871f3e068c66240998132006a050c57d00360134878817b09c5006e2bb84b90142096c00d415988d644ea08ac633068604520aac081116504861c985b08143048425e815d0141048609084d701420af405d869d054a2dda050c4b902aa02845058038824311848ef81208143135c18d801b024202840aa841b02ee056437084b9008240c411d86f10c1e05e422c84d1027905e67398b7682b3294c2bb924502b105de00d8121014205540bb801b03d240c20bbc41b0aee1b8422c8d9f22fa16dc5d2413b82760ada098c18b02620c14813852d01dd05666cf8ba482ab028400a801a81c7010420d8f0681430284071801a82a702842bd856a829f05e4628412182a6006a089c627044d037e341832e817306140998ed08037006c10f80a189ae025630680268037025406f801b015e028426b831b01720cac01c84b90646044c5c9817b21e21bc40cd8ec4822712e45de90f10df21b8c378817b055a455c30681131756099c3934113828a29a4532803f03de3b047be83c308021c3435281548173028426b831b22122f2c05c8b9302b206f40a783770812044c5d58053050215dc1bb817102ee225c431889b03ae077443e812110b505de307904b05da0b9a089c60f02e229a4532803f0c4e377405486a50d461bc4089904a829f2ef4097c171029d02e65e584d7017204bc0acc055007104be53580fc81732f2c1ad8bbc814302bc26b80a116e60c6c05c8039066a43c2050c0af179612245b9401b812a037c050826f0035028604a80df0036135c18d80a1025e05640d085771ace0812097c4d70636006c0bb81d300363ebc0978bae83a705646c4820882ef05640bb41a1972e2e946ff8b8882ef074c73184d70c1e01540d08b9c8143135c18d809501be006c0bb801b09ae0c6c0ac80a103f22e945c481e91b9507e60ac85770142135c25d860f00aa42dc5bd40a180ea115c0d980a10b1e26ea0bbc17703a70c8c5e0417782b2135c307805502ee2e720d0c1e5000e44ba0acd1152136365c0cb81a103a6125c28e815917120fd45cb41d38a2a074a0d0d09b0341006e26b831b03f2006c070820f16ee2e947c88baf03470cd47f9401b89ae0c6c0fc80e1041e2ddc25e801b172e068c004421fa16a1e6472f8260841f0c8c0708bc083f3135c18d81f88227108420f811283f307e41078577043e15dc11181810409088e33c8b7a843f3ebc10f420f83f2083c2f6801a843f12241a88b6a8427343414f90f91d01083e0c682098aee081630784bb1b3e001c7a441f986b612245b740df8742037a0acc46b210214746cb81970aee056485241d3a22a04fc22f415982b21e5a0d0c46b22fa06840c98412834311ac0288515087e170c2d4905a8037189c00d412b8192087200dc4090b0645341dd8cf30035044e3f588a70ed20c6207ec409034e42cc6018fe3221e008c8af40b5816a38dc011920281bf025406f80fd0256044c0d081e91fcd06862bb81a5194604bc64882311f5e13fc8208c38825f3fcc37c8a7b025d04ae07e809501be044c01c836f015e2d645ae8e87198a00d40bd8fe71cbe1e6437b87b10e461bc43c986f90e56386425c81db08022cbc84e8edd0d4a1a8c2f187950026108420f82050f6e04ac040824f0ed606841f78e4281fb025406f826f012a037c089803906de0ab426b831b1fce00d40bd86f70e46397c3cc87b10de21e4c05784d509721c848118edd03b6100427f84590c1a1a9435182d90e1a108420f812b032e02f40118017087610fc24c849b0c0e1abc2b6851d0cfa03f40e987a915961eda0e9c15f0d320e5a095c4b9015e346c0e681cf025615cc285811707820ae43d1412f8aee12e43788e5f0f261e641e2822e8227135c18d811303a604bc88a909b0aee16a42368f9f1e5e13fc63d903e825f02bc25c8577034a3394140812f190a42ac8ed86f0825f0a0429c81b3030e04bc62e41d383a638240f4c6f11cbe1e4c3cc84b90aee10120e9c0af198a3fcc72f8799082a074c6428171216a183401a821283a710540d380af0646368c67241598f2604ae25c85770add044e26b831b0655037e04a811302b204ac06f401b8d52006a06fce87006a074c0f48035030210ba00dc0df22be126400d41e988d612f41e38c431fe610542c18627229a089c37886f70d421abc3c987b10aee0ffc2ab856c83a702bc8a683c70d4231740c084008257044c26b831b0173160c310841519e6120c11386b90d6a02e42cf823702563f8c67a85b9249d02e63108415044e1ad435c84830b0633cc3ec85d3025616cc05c401b8036380a0acc0950226056401a842f02c205c40c08beb1bda2f7a0e0c2811f790566057803503a610bc0b0817103022f9c6f68bda8227135c18d811303d22b4c579803900b212f423581f9187214547e98f9f0b4a167c6488ff30de21bdc68687b11d3e02b4313828d032e0b240e080c902c205620fcc03500b212f40c08ec31ed21bc437b8d0d0f62189c74f828d038315dc17982ef03821c3420588511a5a20d20f4c113097a074c13a80388227135c18d811303d21c845fb41e989ae) (ReplayFast.packedGroup 6 0xdd21c9c1bb099a122c1cb8c5507263b0a1cbc0650b823dc4623417f827a055c0bf81bb854a0a640dd842704d506ee04e829682af04f40dd926302ae0e5c1d0913318690e868998f51185d0e5e266848b20e20e4e3788d0d0f26187c694849b098e067c2bc83ed1f8d0dee16b8ec286b3141c0f941578dc2188c22c8d11093613340ab41bb827a06ec0fc835903f200541d8824086b33d4411b41bb827a0a943708459002a06ec0c0850724d618740a783170b2647d20ddc459084e141c18b8d910b260774132842c82ff188c266848b1a22126c0abc2bd02ae09cc8e68141025a460c8b7413d82fe06ec6ae813d17062ea476186f90de21b8c1ac8f5717650d662688471227609e45cf413d9aba06ec0bf9259027a0d641bd8b7d16fe3cb4838437b862e0d662c9837a827b357415e835909a206ec238813c837705fc6ae82b902a60e4c0dd809515210e4e1898311248905fe0bf83971aba0e4c2ca8bb2872716545bf84d10726160405581f0872711c41c98b9a872f05fc6ae859503750e4e89d8d68871b17445dc43898ba23132094c12900c10e1e259923c870701840dd4381898e1bf4114437f8c76192a1bdc4730b6e186c2e941f18c3648ec24d81f086f307bc7e787291f1107c626685b7093e441203cc61b099a16dc882872d00f207c21bacc950b8232921b9c4c704ea2f2a1b8c7f50ba10dbe27f848086db3eac10740e9899a11cc0744367984a029a1b2c07b01c10d6e0cb83e2858f3c3414c428b82f60fa414590f10df21bdc6e98723058d0246124809086b305b452f435589920a7c7658ff886a705d419143518d4e03121a1c06105710c961a1803d1705002e306800a86431b8422c91308353115c0d442f186520bc2109c4c9042506e630881b881fb358407e41d98c320f32066c32503b100ae2a480cc805300a401542f186421baa00fc2f1003d0d3630e845a808b141c022416f82de031218cc54b06d90c0638d8ea0835b06ec0d6831906010d0e5d98a5d14c20c0219ec0150571024e01f8092866b09340a740c788fe09cc31491751a45001e00380c68663001c254432f800e0d32191c00706610c7600389368633001c5364313800e29ba188c00714e5031600380c4861f001c657430d800e2ad2183c00716c50bce0038a9685df001c57342ed800e2baa174c00716c90b9e0038aec85b7001c54c42d9800e185a16ac00708c50b460038cd2858b001c66d42b9800e2f1215bc00716850a860038b468533001c6744297800e329a143c007182d09ae0038c5684c3001c5a2425d800e2d2212dc007156d093e0038c5e848b001c5c34241800e30da11dc007156508de0038c4a846b001c6764233800e2f32118c007193108be0038c7e8453001c6144227800e2fa2111c007190d087e0038c6e8437001c5674215800e2e52107c007190508260038c76840b001c67741f9800e316a0f4c007179107760038cc283b7001c66b41d7800e2d5a0e9c007174506ee0038bb6835b001c53841a3800e32fa0bcc007196d054e0038bac829f001c647411b800e331a086c00717b9037e0038c1e815f001c5fa4099800e2ffa046c007152901be0038a9280c7001c60d4039800e2dd2019c0071811008600380611931006e0cf831280170af40104007800e018c25c8a0a800f006c0318007007201bc02084d71e46106c0058f01242e2fda003c0070036135c00a803280c70d9c00580070036135c046806308f202642778755035a076c64a4099803611e40038c050972099474490e317e22f642bd803d02ea3d243078244811b002c003801b09ae0854031808d09de06b4030921119290236031801b00de11e406f8007001608540ab8c0503462fc42bd8ff31cbe1e6485292451831018e00580af000e006c0868c14801712f42e8801b011a0dd4046801b0016018c0208d5d02a6135c00d80611912499464d406389ae006c0058061011a001c64a8cb3050e3fca005c00b00c612f45054063803602340058d5d04e60054037806324ca166c8d683171871018e00d8d5d0639002e00d808d00de02bc25e800700fa09cc6ae847b0132053c7f986f11cbe34343cc857b214a137423291ad033e3d84216878b18b2002c03185930e6647ec682811b04a9053e05781bb03a5026604c801b08f635741398007034632a45a788748133006c003809d1915023605780070036135c0468061192e33440208152811b075c00d815704ca0264370801508b200e483886f11cbe34343cc814f0502067c93b8f9d20c6015c306828d1dde3b1c86683f90119053e0578015007241c400d86f70e46067c2bd927700ae14047778111039a47ec0a740998036099405784bd000e2d040d18039033e4084371848919d618740bc828d091e026414090cd07f202341a9417989b605e43784099807215ec0cf80af000e006c04c82e91c161bc437b8d0d0e463d840e6805702223dd20ebc0af000e135c0ee8cb519a249940eb41dd83ba005401c833520e10776057801b097a001c65e803f1fe61134378828d22da39cc01c41d7854a33620e9c007003632f46ae8cc08347027400d41a19242170c49141799a1a34fc678906e8133001c0578cdc800f135c04c82a5000d057635c8f10816314a412e821a81430ebc59940998036135c0588007090a09cc30e8d23239a3b1c6ea4007815e)) (q (ReplayFast.packedGroup 6 0x1bdc3d886f50dda1be43958dc1019e00f405584c70ba20b140c0914d0c4e1a846fa855b0bd20b6427f85930fca02243c282d4815700542cd8d91058a093406940798156033c26380788157391c0a38001019e00f405581811d86131c3788d0d1d3e498c0ab864d0f9a33620a3c301019f033c0b6803d0bda051c04e815d1a32054a0aec0cf02ba05b401e85ed028e027474382b882db033c0ae803d000208cc11a8f13040a070420e9016819f391c00080cf226605b45dc40cf82ba033c8998e47064a11f4067815d064a060401e80a90df21bc437b8dc10f6205fc35086a71f9205cc047417f8bd2164c3ef84a482e718942cb416d807a029410b86f082bb05740afc41b244501b604e806c82bb16540ae809d22660e0a0aec595085600641198bb90b020c820acc0610465051e03081ad046504ee23e8e5a8273060c17b4129834e300c1b48185081204ec0f0412589de015411941079d82053a07dcff7029d03d618780470a0503ce0c08171045102c605380b10df103868f2829881630a443088dc11ba61b8c69082cb1a4a164c2de4005800a1ffa056c09f047901ee2628dce800f00d42628f41014a004c78a4001803200040038581070d00a6014818b071500a6099851500a212143858dbd1d9e08440784007800e00041e38018801300a42a140078032000409480ad0de234340038f4b1d4a0912003c007065e002400c807b045206040ec8157041d001e0048001003204a405880ad0de23d2c00340b187020912003cd0d0156085489a82171d0e001a056cec31c12091203dc30d1e96086a03cc4191d85002600482a480770af403d84830c3a39fc3ec40098032120c00c82bd00f6038400c80011e6a0024094803b0032000479a832f014a1bc437c8dc1229a1a8415e842b0bda37d489f85e905b207e42c987e5030245143c2824905aa254201dc1e903760912004c0190c3a16a407a4001803226c401d82c90002021c26380088077000400c803b0a2a0144064807903a602b40b081831be203cc06281110616053c7f986f10472343422c913503562cb2056c001003200ec1738ae900a2145403c81d3006a03242638d8f0146065c37c86f10dee37043b28d0d0f623bf414680ad018a1a9c058850309a2064423581470932126c045815f0c1a0d84303838f0d720be425640b18002006401d807903a6131c01a8282815b41e46a184990322140a03cc0c9026e37c40b082eb018a26342ba8716800300ec00c800100f2067c2638e750012085203cc17b0192067c2bc81a5018a06246f8811106cd000601d80ad02f6006403e819f019e10ac2bc81f3020e02c4378871f0f5a09640e681cf1c3a00041a486a500f102c668691b906d902b600c803b1d56126428a8dbd090a04dc02880ab01920bac09280f102c208447bb8057149d00ee01d8241030200ec120803d01461bc42638ae90032350c0ec8502807700ec00c817b1cea091476180fb0de213440ac403b8272090401d82c90fe6021a01dc139048200640c0803d15d20b9c242804d1d861be437886f71b821ec40ab850309a200ec05680c50d4e022c91f860d0936009c0ae80b0815b00ec2948019090a051c68684c715d20b9c02682171a2e1134118800d051a02c46a680ad06d61ae41ad4157898e0a0a09cc353020e03ee17f80fa820f0064026848503e613fc21d84951f3600ea07dc1f901d33b0c7b8820d0de101e607d90c680371c340ea4019815603a400d81390031006e03c801b01d200640838059006a08fc05c822e820f041c1a1413988e216040ab81f0817305fc05c41079d160cf2074c0790032041c0b6813901d105b615c813988e205b2074ce75052d01e609c801901d202ac03c416d8c3e3bca074c1390032006c15e816d0c46134423884fd220a16dc759834d0046005c1c282ab02e6381c71d923b01d214c42e9866f01e104e600c847700320a9426884fd057a05b49224127919a35cc46d41079aba006630c801880db44cc030406b82f60df2016c12702723e0469a8e9880331dec013802d003200540d182991fe6009620e82d6803300b400c829703460f3c14c40198dc201b43708459005a006c13991ad004a04dc00c8049085a47441bf858b0b56041c28b8542805b00b404e833d006a00548b28298805b006c0e0806b052e00b414c406b8dc201ac036c06d00b2117493b850280db074c1d881e880d7099c37084591d8e06540628041038211d415e831b026e1404082805700da01ac8f381f503063da40cb87d51ca618e487f41f585920c747b441c18156130c715419584ce0af418d830b05023924318859303ea0b7c1558f8103820aec842413d8afe1b6a00dc01b032a09ac09e8e59186504f626382750279065609e801b032a396401b825d04c2131c0c082a5248a0a0c14c4195827a006c3bd81948507107468b419585ea0a5a0abc62309d9006e3bd813d00b2006c14181568037006c00a82a482af192411b401b827a055c0b6835908b2117400d8eb3032a147493c82308037140c08c801a86b3131c20d87728507005493b824082ff065c2234157857a0a9209ec13d02ae05fc5e18b830377130c20e828282ff16540ab813d02fe2e145da801506b22e820bfc41b02fe0dec5bf417f80ca130c020801502fe03445bd417f898640620abc17f027a055c1c981bb2266) (ReplayFast.packedGroup 6 0x3e7c2d480df09fe036a04ec001011200cc83886f90082466c04c80010112018405790710dea1ddc383848f009609b418487f7246a04340888175018d022604486f9013a029a044c0010112026413280d301b23a1c14340d98b2646ec37040d3800237042f480d3021a02746e283170d4e0a1c06280010c1a022404c82650e4e0a3414086e304f607b42d4813481a700043718dc10112026413280d3018a0a0472486310b2607b42f2827b0c1a0a3439340d39b821a9c72a85e900021834044809904ca45e204ec17b0139022606986e30111034e37c8ff2811300043958dc101b20a1c2cd803f0112034c062408980020364143859b062e043404e817b24d604dc01f80a90de21c5402484ff230a089c044809d01d705ec67140d9807e02740bd80a90dee1ec406c80e9a13a031206cc001007e02740bd80a90dee1c8c37c86e30e5637040de82bd05e601bc03e827301b2037c2058627228a07bc13d8fdf0b260a7414d83611f9e17a410386a105f20d0436d83b304aa15d43b0872f0f8235ac0ce81ce81b300046ae8063007e0f2404e40d383de0b4a04ec001013a02ba048d1c5049d00c6740830e801701541024003800200e400182b901760cf4370804103a61164092817b217e02a41b181e88007000400182450072060401e800b018a0a9c09c86f90de215e4371871503a61d1c89f8215213607a2005c0030002091401e81810072027c18980a90df21bc4371913f03d201d426990051b2e11ac24b91cb051a065c8be810b1d8209ec13e87f30be6054c00981ed06c20854203830300a63a04018823302a206a41d940038002036406980390626000c79a8215001607a48688497222a08cc09884c50121002e79a8215083a12fc68b8a31007e002a001c00103a603640698039024a0cb4062800304de07a2001c311083a12fc68b8493000600fc38c8f9902a606cc10a40d98a2a014406980d9087e11ac1d181e881b3034c2c980951b85034e0bd818d1e6a074a068d13f041d033e000913f0e1a106c60a4077864e0ccc03b83b880f312cc8d840598b06189c20a8dee805f10540894029818a064c17d8e3903c500960538d072089002e03c815280030164017802500020d54127800b233200bc012800106aa093c10280cf046a00a4187817b05fd033e017800106aa002c067809d061d033e0208001005e0d547bd8204817337340d140ab85823aaa048c12f018900be246800a803303ac15d80f08017006481b800a8033002c215801900fa00bc8998158805f00bc005842b0032024405c8c9b192204dc0208253015502e600580b920e21bc4686842b00320ec47e3828f19b102e61cf802e8123002c2cd802f026e0124005842b0032024405c907101ee341437c86f109fe1b34395820305f203c4064909f044502e6048800b0856006402083791935024612480908157202c0694091805e04dc024800b20e203dc37c86f509fe1cac3bb843308b204140768161011307bc1c8402f801610ac00c8025005e40dc2158019004a0dc2017c3551899002e01280010112018401780ab052e090418791eb090a04dc02b809b00160242055c02f0112000401280ab049e49c437f8e5f21e102ae0178089015605ec1cf82c6815704dc02484850a2a10fc04d808f8b9e009a017c089098e0094010823705a2067c0e191eb071605e402b8161005d022689984c700b217440128089185e488464a40898002023c910808903323352047c02501d2311a044c001244231cc66a808903e615e401f84ff034a32cc7fb808e80b30d5402c407984420312032c30b0189016603c8065000200d402c802501561fd462c80d1187200541c440ab80ca000401a80590156131c068925f061e02e411140ab80ca000403c80ab019e106c2638f40819f0164263803501a2033c64081851c121bc46869135032e1c22055c3d500c901e60328001006a016411f802500f2088c9108c2a80f300d402c802500f2093c3fa80d11872139c0128059006a01e412784cb18ba009402c803500f2093c3fa80d11872391c4058c4c80f3488479a8f79061d01960008025171208cc9108bc7098e01945d28015071901961198025171248845e38041098e3f9406886f100ca2f2c26584712275009603c80ab08e2000401284cb24f6372a063c507166a3f0406c402580f202ac26587ed004a0d549318ca8815700940558147018e034e0008cac818f130c20e8f41018d033e00c8ca8818f02ac0638025174200940008ba51fda3b0a063c0ab00f200940638d4b0032034c65680cf004a01e46a5801902b9034e03c80c71a9602ac01280d302ae01e46a5802502be090c64a4157a06e3292069c079019f122c06740c781a602ac063815682bb326c7a88ca882af3b0c3788d0d1eb6060400080251e1a326a063c0790002031c0008593015600940a383171951051e069841d2445034e01280ab1d861bc40008213195902ae05580d2811302247f240e9a4ae1202069c001243a01e42138ceb03e60dbc1b940cf84e641ea055cdcb01131bc4686829f1f8d01e61aa8001004a03a41874025828e00f4052802500f20004044823500f2000400a85950589022603c80010112046c10284770dee1ec43788d0d05d20c1c0678f9f089213fc24d8d0b226a1684111819703023bdc2ad831906a1022603c8001040a))) (q (q (ReplayFast.packedGroup 6 0x1ae3c082d480d34574723807900c500ce019806b010a1bc489f807900d1021601992210109030626285211c323f9c06080150ef601ba060c77b006502363bd808c815b102c09e40199f020062002c4c5000a3c1a001c77b000500e601e8038813b12cc9414091897e345a042cec3013901ee3bd80ad00f615e4037407b815a125426a84d3010a024405d841d000202c42bc807a816706d414c40b18b52014c77c40ad82ee000c01a8495096a02c4056804901920114268808d000e00cc00a80af08d6064404781811d86345c37c86f50dee004c2108011083e370437187070f6209ec14e829b0166153435186a501ba045406b40b38ab6114c2f440ad82ee000c058857509aa134c102800703b6005420a8299005e189c02c80ad229902c620e84b51e8102b63498fef05c23a1c12f40918af2140a042c57901e901ee187823100f6053a033c335046101960088e808043000c01084ff0085017e22b81d6807f00f401085151e460002012c001004a30441a985ed203602443784025800200fc012808e80af41340fc403fa43a0002012c24f1e4602ec122904d243207e2000c00109fe010c14b4001804a08d400082a4804b00041688021000e0ae2000c001004a08bc01082b9006a131405781711fc21bc489f80e11d89009601082b9000202bc02a829704ba0984057812904d6426c14c803501fa091c062400180420ae405782351c12000437c86f10dee09ac37187b1004a00fc0628369213a0a5a01fc0af055a3fdc0d181ef04fe0d8430e858909563ad401f4025846a187411a80210572382437880af055a009430185b7007d009613080af046a008415c8e0906561bc426a82ad004a0f8413080af227e06dc14c8327066e01c41dc4025815e3a6c01f4001846a008415c80af0002046414b8ea9032e069c3f9822e800308d413080af00020cac14b400180420ae470480570dee1ec415e8175000207bc0d1802501d1000611a80210572021422c80351c121bd437680830dee1c8c37c86e3015e09ec13f83c300021b7c20e90bf05310006116817505420adc0608001068e15e40e84057846a02bc02b8eb6804b009416880af00aa048c11a402580420ae475d86f50dda00d4057806504d6046403390050532017c0418249015a18f415f8024815b02bc80282990dee1c8c37881cb032e3a9c056406780420ae4032826b02323aec37a86ed0df21b8c14680b1051a0af404a802580420ae4126824b04a23aec37c8dd300ca09ac3f08dc10dea0b341f382bd05420adc1528235004a3484508865d0b0e04842ce8067063d02c601a8cf10105019601082b91d761be43718065002e013c0d181fd0de202bc8028d4905321354056c41d1d0208d2032c02105723aec37880af00ca401401f406580420ae475d86f10e2a1be43718dd3057a0a3413d8ec1001e07b40d180ad046a20548df8065016102b612e8261015e135415880d3004601c40598f970159034e05780e7016e08bc0cb90428003000439f40c980020bca063c00105b502e600082a2815f000414340a780022f4204ec00117a9026e0008226813300045ed409780022fc2047c0010219023600080de81130004607406f800202ba035c001180901a60008c0680c700045f9406180020262026c0010119012e0008a848093000403740458002018a020c00114fd00e60008038806700040194021807a023c010403fa27e0a62010c041009a00f4277802103de0184034803f00963c5c3de830f046a1be437886f50dee1cac38a87070f6201ac1118045049e012409b91ad0492080417c80eb01e101ae026803d09de0104010804b1e2e07bc11a87bd0dee1ec401f86f90e5601841878069012e0e5409b91ad19be4212025c03d09de018403581830112461c0624021807a13bc0104041807a13bc0268041004300841688dcd0589010601e84ef009a018402580c50136027405380411dfe02a487880fb0111029e0538296813b026c026803d09de0184035809d014f43c437c86f10dc640e4692409d852e0104785409b809a012c062803d09de01841878235023643c437886f50dee1c5438387b10136088c0228309049d026e01e804d046a13bc030830f1fee025e8b9824e809700f4277807d00c201a4025830f05d20c1c11a811b07d205f487880410de21bdc38a87230f62025c1118579008645cc0e88e350a0a093c08880f9032e0e540648d6f03ee479c1a78268812f00f4277806102ce0c3a025c03d09de018402580e3052d012e148803d00d215e405c804b091e0a2a047c4ef054902260c08322809b482c02680891b7a121421d84950936121401e84ef00c20a142c9808f0136053c8e98096813700f4277807d007e029437c8dc10dc6464c1628db50bca3b042f4822d0be205ac512409782f2348408d408f9236013403490f3011e025a044c09b07c219fc044803d123631e401e809b09de018424282851b7a0f8404480690c5e3ddc0a08d65036e009c35f86c7076e13ec062409b807a01a4026848521ea10ea047c5cf20ad022601e84ef00d236f4096808f0c5d00f6000808900c202bc01990f10df21b8c01e826d0132439c15280de807b0004044803300c202bc04e828721e21bd438386f90dc6123c867810d007a026c04c90e72326481c06f409b8002026c088804d011200cc16d808d068a) (ReplayFast.packedGroup 6 0x107400781dd0016005414c8017041e00443d284ef000600d40b880a90de21bd47628707032e0f1c2c18059082a189c8a681f903ce00a41d782e0801f002c00a8e870531002601984ef000600d400b8009041e0814740800e801300cc005801509de000c01a8017001208bc89f800f8de23f82004c0330906002c2778003006a005c89f86f1015203cc198821d0a2a04cc004400b8066005c00580870ef613bc0018e090df21bc4371913f0a0641341878e810026004413d828d1d36065c6d6400b80661dec005801700aa088c2778003006a0294378904d01a1002e019800b02ca13bc001877b006a028c37887150032066c0a5801b001e413404881dc801f00cc0b284ef000600d405186f10e2a0534784800f017e066c6e886f90e561dec03480010066014428a84d509de000c3bd82bd00de00d430e8aef1fa6011c24d8593040e0be4078802f0059006e019816509de000c01a80a30de21c54005819b029637443bd904d012207e200cc033001613bc0018165006a028c37887150df21b8c156877b057a01bc00b819b1ba205341b080190002006c0a4913f018a07e4140849708d63a6c294818f041606a41da401b80661dec00580190002014c2778003006a066c0b280a30dee1c8c37887150df21b8c28a8149018a0c2c2bc8774803300cc2778003006a3c2405f816501461bc438a8dd103361dec00d801900ae00ca00cc033009e006c02f84ef000600d405186f10e2a1be437182ad057a01bc30e8267055e0524062830b1c9243342c983f90031002e019816500aa13bc001877b006a005c05186f90de21b8c38a800b00021b84011819b1e1237440a68459001e0114840852900d2046c133814904f6031414682811c923a6c15a820b05b901a601986e109de000c01a80a30dee1c8c37c872b057a166c93582071a0a19940408de50395002e3bd80690016107401984ef0006059401a87a51a2d01a601e803309de000c0b2803500aa1dec05186f70f621bc43c9871505d20af4037849708d61474294917d03363c246e880bf008a1454028843f03be0ad46a6806880ab00cc3bd8054809b235402688b280df089418d400b8066002c07a403b857a0acc195402f8066492c3f7402b806614d4920400b801600ca012c8b31176071c45c402380660154102801b806613bc90c8002802f00cc011802f002e189c02382bd0636006c9228503097e10742778f410005005e01984ef00063f9c37b87b102f6006c26a82ad0fd2008c313802f008e0af418d909d1c3a0314350840b0bf61abc35c8017064e06bc2fe40178066008c27780031fce1bdc3d8909d018a05ec70e86a5006a0f2c27f86f10f261be43718047057a0c6c92282ad0bda051467a90cd002e12fc0ee8ec103de09fc1e1910b0eb61d743fe87410fce1a1405c82d9045a27f200bc0330af20ab426a82bd00460c6c2b685730a3a065c01580bd0076005c03980251f02461200dc03300de065c0d781b10066008c313802f008e0af418d8cf50036015426280f509a601d450284770b7640145df85dd210235346f7828d0a3a14c417285750ade0d7c3dc82190e6e041a00dc0330046189c0178047057a0c6c2778003061e3f9c00d86f10dee281423b85bb0f261ec48408d4d0a3a01a2037c03309de000c01a80230c4e00bc02382bd063601bc02a84c501ea134c50284770b7601dc74d85b5210235346f785270aea02940d286f1018a1e4c6fd810e80df00cc011802f061e365c00dc0230f4a081420e801a805f00cc15e80230636069c017832b00b20f6c05a406b806606bc065406982f615e470e85710d424692023c03300be011c0b482e880c723440aa88c6809b07244674023806608942678061009a0334315857f00c6008c59840638c6a18fc6798ac71329008e019857f099e18ac275849b09320894030804d019a3adc156905700460cec6a684c105c2028417182e104ae0a22030c03300e206bc05b404d8066133c15481b11c6d0116019824100aa093a01ec09f00671dec0194039823e0bf433185e88067018401c8035014a00f4019804d015e0af4378913f06ca0112030c03d054a00ca026c03d0066013406380390dc2486422c8fbb0089012e70486f91ba61844167824d0dea1bb401a80830692380416582951b82386c3788de907e21db43c2913f05a9012620f803501061b740e484f521290106149824b059500ce0468003006a13140198e090c2237d437c86f11c321a943518dc10fc244fc74085210bca34c4210800d083e164c030878d0092012c09d804080c3382437c872b169601ac79c403380060234060803300c23f9c03180691c8e025a034cfe71d86488472380a680c73f9c057806f1d7606040c18171011e0314095809a80c3030401986f10dea1bdc89f8e8100ca1c1c3d88063008a02bc2358069018a060c353909d0ab601bc27f8e87078e3b9c030808f0222024a034c0c1015e011423580490192107c210803500d205ec70e807990721a94351806b8fd601aa034c06f248e160c1a5808f030211ac02680c70ab613fc6ee860d229a14f435586a90a4e194473f8f3c80c71bdc3d886f1227e0214034847d00f209e4044909d00c5021637884c5019e11c476f40698de244fc910806900f20262034c47d0de244fc37c8dc100d213fc25285930bd21794350860d0159)) (q (ReplayFast.packedGroup 6 0xeb40064015802200040de877b00be125401480b100e6120c21c80130042001403d801f00c6009c36286cb003100163bd800100120fa406281bd00be00440148073090612540588439002610f400e850d0a26009c03f84a30942003c00f8021000a172401d85911bf6194400686c5002a04240c7400d8ef6001400081bd07ca00342a286d7031e14ac1ed806a802700043bd8021000a06f44d4852f0a6e005c257802d066e004a00bc01f0ef6001400081bd0bb2005c011818f028a00ba011c0010ef600241f488db03fe35cc46640178ef6000400483e9018a0f941ed86d707360e7446440118ef6000400483e9018a06f402f8021000a009c3068011031e05140308017022200dc0168357004a120c01985d9005e0e64011402f8ef6000400483e9018a0084017824d00460ebc01a81a11ae6251201ac0010ef60084004824d07ce0fa41f58035129a2494495865d0e6a442a01ac0010ef60084004824d07ce0fa48948d730ff224740fd8926805f1dec000800907d2031401783af11d100ce3bd8001001206f402f80210b2616a487e803180021dec010800902c6046a017c0010ef600241f383e911ee23b447c88ef01ca417a012c77b00dd008e000877b004200241f4891111fa471c474401780221dec000800907d2031401383e5002e0ebc3658032802f00443bd8001004e183402380210046046408b80250392010c362893d224a196400b402580220f9436b8575000d008e00081bd0ef600241f480c5000a063c0a283e707d622fc46086550d0e1fe43ab910b116e0e6445a40198ef60004004802107ce0fac7f386f1000e205c45f88c31182195434387f9101e153a003c0010ef600847f386f70f621bc400483e9018a009c306801f008e0f9c1f58119022e001c0218e1d0cbe005c343891110a2253c1d48e81124a1acc781805c802f1dec00c8017000200847f386f50dda1be46e986f100120f9c1f587f90ff635ac02d8d7f049608ac024850a80231dec013801f0022003436286cb0029007e3bd8005000206f41a940158ef60004004802107ce0fac40e926f11be23743fc880f1c1203fc801401180021dec010800907d200140de803700b2231c016824d06ae049a006c00107ca00940e2804c800f1a8c2ac40018ef600040018009008e009c306806f003e0f942c1800d000e09346a3828d030200d401787a505060812003c06f008e08d424181810012000c70486f70f621bd438386f10e2a1be46e0801506ee160c01a80270c1a0f9408d8f9f00a602c427f808b09321a8436b83db0022001c0618d9d2206035c0df833f1ada00e2006ce090df21f846e98dc10de213147408041227e4114690800d0d421a9401186d7024239f200fc0091c121be46e086f1002e007c00c8e81208a3484210800d083e1a9435180230f19005600180270c1a382437c8dc11caa0312000c77b002a011c00082ed00360bbc76186f90de237040378483061e00c489f90450842107c03c403b86520ce4009403780b20d740164033921222d40e48900805b01f40a1401380fa004a001c06d0005008e0258014802300440ad401f800a093a00dc00504810066002825a802f001411d40158ef600260238023001200b400c8015002e001400d81810066004400f8071006e009c2c1860d03ca03140c3811d081a044405186f10dea3a04032870710ba21ac43c80d5077e1c4200ac023001200cc00f84c5000a006c3a287f31d8610740cb86f9002a1f8401d828d004e11b430691ff00ad00ce0118009005a0064002801b00e200dc0c080330cea0052019c069004500b6011802d001201ba016c0230012120c00f80211fce1bc43c98579098a44fc016801480471dec01140058066001401e8033000a00fc2818021002a3f4c8bd85930202077201fc0050066011c1e38298807b011c14c4033807a017c039800b001e0014019846d00a2015c02a85bb01563f4c00185c70b86013c47a892f1f02020445e403d807a467c02380450b5a145401181b90469001e0bb8003000e088a002c03f000a47cc010405f808e000201fc3c702ee000c2208047016500160238001007e000c02f814f000a0b0a02fc04722f60002019c05f00650016002806680e7001404a4071800a0e0a037c0050549009e002802680d309bc0194059820600ca02bd17d006501568308032809f472c01940478066001405d4045940a00ca01ed04d006500ee74d8032805f4014019402da1ba00ca015cd49006500a626a803280470014168401f800a0b1200dc005046d00660028230802f00141044015800a076a009c00504ed00460d38032801f134c019400b80ea00ca004c09d006500160058e470066002c01d8033002e00246cb8197200a0a340088005043e05c400740058066002c00484d3019a01d488782bd00de0014802828d222a103c2778003006a005c76086e30df202a40798271060a0bc2008c033007a001400582bd00de002488a840f00ea443c26980cd1b2e115c1318f2f003e0bc2007c03309de000c01a80a90df21bc437187151f05001601980c5001e0024802828d066200cc2778003006a02a437c80050dc63a5a007c0330012401414684ef000600d400b822302de00cc00580091b2e065c15e806f222a04fc207800f049e07ac0c58305005603ba007c0170fe6088a004c0330012) (q (ReplayFast.packedGroup 2 0x11c0028235023602c489f8495040a002c015400580020024039831480031dec0008009037a017c00f8021002212540148027016200142c985cf006200cc12681c9118e23cc3628006800b1dec00081bd00be00241f480c50022125401480b1090601cc250800f003e008421c850d002600140318015002e) (ReplayFast.packedGroup 1 0x77b00120004010806f00060c3c00d82911d8613142f04001804e18640008009004e183470486f91ba60b3414682cf0de2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30295 : (runProg 6 (evenMask 217) (s30295,get4 s30295 0) p30295).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 49] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h6 h8 h21 h38 h46 h47 h52 h54 h72 h85 h108 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u22 := (R u54 (R u21 (R u6 Z1105 6) 21) 54)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u45 := (R u47 (R u46 (R u37 Z2278 37) 46) 47)
  have u110 := (R u46 Z2329 46)
  have u111 := (R u47 Z2382 47)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s30295 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3862,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u22 22),Z5417,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u128 Z1642 128),Z7093,(R u128 Z1642 128),(R u128 Z1642 128)⟩,Z2853⟩,⟨⟨Z161,(R Z4254 u22 22),Z161,Z161⟩,⟨Z1132,Z6114,Z1132,Z1132⟩,⟨Z1857,Z7360,Z1857,Z1857⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1331,Z6366,Z1331,Z1331⟩,(R u46 Z2122 46),Z3386⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z5107,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨Z1507,Z6753,Z1507,Z1507⟩,(R u108 Z2479 108),Z3652⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z3982 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R (R Z5491 u22 22) u124 124),Z932,Z932⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7173,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4406,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1167,Z6170,Z1167,Z1167⟩,⟨(R u101 Z1895 101),Z7436,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z3158⟩,⟨⟨(R Z590 u44 44),(R (R Z4832 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1378 91),Z6486,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2185,Z3470⟩,⟨⟨(R u47 Z734 47),(R Z5190 u124 124),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨Z1538,Z6784,Z1538,Z1538⟩,(R u116 Z2571 116),Z3697⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4020 u8 8) u72 72),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u91 Z979 91),Z5871,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1765,Z7207,Z1765,Z1765⟩,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),(R (R Z4749 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1208,Z6236,Z1208,Z1208⟩,⟨(R u37 Z1970 37),Z7529,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u128 Z3293 128)⟩,⟨⟨(R u108 Z611 108),(R (R Z4888 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1396 27),Z6536,(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R u108 Z2272 108) u124 124),Z3540⟩,⟨⟨Z784,(R Z5316 u22 22),Z784,Z784⟩,⟨(R u27 Z1560 27),Z6837,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2646,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4128,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1025 116),Z5991,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1831,Z7293,Z1831,Z1831⟩,(R u57 Z2953 57)⟩,⟨⟨Z488,(R (R (R Z4769 u8 8) u22 22) u72 72),Z488,Z488⟩,⟨(R Z1251 u72 72),Z6314,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7695,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z3322⟩,⟨⟨Z671,Z5075,Z671,Z671⟩,⟨Z1447,Z6621,Z1447,Z1447⟩,(R u47 Z2389 47),Z3598⟩,⟨⟨(R Z824 u72 72),Z5352,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),Z7053,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2740 101),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3868,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z909 u22 22),(R Z5443 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1646,Z7110,Z1646,Z1646⟩,Z2857⟩,⟨⟨(R Z166 u8 8),Z4267,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z6132,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7399,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4806 u8 8) u22 22) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1349,Z6372,Z1349,Z1349⟩,(R u46 Z2136 46),Z3417⟩,⟨⟨Z703,Z5150,Z703,Z703⟩,⟨Z1516,Z6762,Z1516,Z1516⟩,(R Z2511 u53 53),Z3658⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z3991 u8 8) u22 22) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R Z5584 u124 124),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7180,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u116 Z2904 116)⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R Z4543 u124 124),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1182,Z6186,Z1182,Z1182⟩,⟨(R u101 Z1899 101),Z7451,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u128 Z3188 128)⟩,⟨⟨Z596,(R (R Z4842 u8 8) u72 72),Z596,Z596⟩,⟨(R u91 Z1382 91),Z6498,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u108 Z2205 108),Z3491⟩,⟨⟨Z753,(R Z5218 u22 22),Z753,Z753⟩,⟨Z1543,Z6796,Z1543,Z1543⟩,(R u116 Z2583 116),Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4028 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z989,Z5946,Z989,Z989⟩,⟨Z1789,Z7229,Z1789,Z1789⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4753 u8 8) u22 22) u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1223 u22 22),Z6254,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z1974 37),Z7633,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u128 Z3300 128)⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4898 u8 8) u72 72) u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1400 27),Z6540,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u101 Z2320 101),Z3563⟩,⟨⟨Z796,(R Z5325 u22 22),Z796,Z796⟩,⟨(R u27 Z1570 27),Z6848,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u116 Z2680 116),Z3784⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4140,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z5995,Z1029,Z1029⟩,⟨Z1845,Z7298,Z1845,Z1845⟩,(R u121 Z2978 121)⟩,⟨⟨Z501,(R (R (R Z4784 u8 8) u22 22) u72 72),Z501,Z501⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6318,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2060 u72 72),Z7733,(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3341⟩,⟨⟨(R u46 Z675 46),(R Z5085 u124 124),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1470,Z6733,Z1470,Z1470⟩,(R u47 Z2401 47),Z3614⟩,⟨⟨(R Z828 u72 72),Z5362,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1620,Z7060,Z1620,Z1620⟩,(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z920,(R Z5457 u22 22),Z920,Z920⟩,⟨(R u128 Z1650 128),Z7120,(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u54 Z2863 54)⟩,⟨⟨Z181,Z4308,Z181,Z181⟩,⟨(R u21 Z1152 21),Z6136,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1878 37),Z7409,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z565,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z565,Z565⟩,⟨Z1355,Z6452,Z1355,Z1355⟩,Z2152,Z3433⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5171,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R Z1526 u22 22),Z6769,(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2537,Z3666⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4000 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z947 27),Z5770,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R Z1734 u38 38),Z7191,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2925 57)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4724 u124 124),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1194,Z6198,Z1194,Z1194⟩,⟨(R u101 Z1904 101),Z7501,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u47 Z3225 47)⟩,⟨⟨Z603,(R (R Z4869 u8 8) u72 72),Z603,Z603⟩,⟨(R u91 Z1387 91),Z6503,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2256 108),Z3512⟩,⟨⟨Z764,Z5234,Z764,Z764⟩,⟨Z1548,Z6818,Z1548,Z1548⟩,(R Z2618 u52 52),Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4039 u8 8) u72 72) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1006,Z5970,Z1006,Z1006⟩,⟨Z1813,Z7239,Z1813,Z1813⟩,(R u121 Z2945 121)⟩,⟨⟨Z471,(R (R Z4758 u8 8) u72 72),Z471,Z471⟩,⟨Z1228,Z6285,Z1228,Z1228⟩,⟨(R u101 Z1996 101),Z7643,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u128 Z3310 128)⟩,⟨⟨Z645,Z4911,Z645,Z645⟩,⟨(R u27 Z1404 27),Z6569,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u46 Z2345 46),Z3575⟩,⟨⟨(R Z803 u8 8),Z5329,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z7038,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2692 116),Z3810⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4168,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1033 116),Z5999,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u108 Z1849 108),Z7332,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u121 Z2982 121)⟩,⟨⟨Z509,(R (R Z4788 u8 8) u72 72),Z509,Z509⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6342,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2064,Z3372⟩,⟨⟨(R u46 (R u6 Z680 6) 46),(R Z5093 u22 22),(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨(R Z1495 u85 85),Z6738,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u47 (R Z2405 u45 45) 47),Z3620⟩,⟨⟨(R u1 Z840 1),(R Z5370 u124 124),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1629 u64 64),Z7072,(R Z1629 u64 64),(R Z1629 u64 64)⟩,Z2815,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,(R Z5472 u22 22),Z927,Z927⟩,⟨Z1659,Z7135,Z1659,Z1659⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z191,(R Z4334 u22 22),Z191,Z191⟩,⟨(R u21 Z1160 21),Z6140,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1891 101),Z7426,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z576,(R (R Z4822 u8 8) u72 72),Z576,Z576⟩,⟨(R u27 Z1363 27),Z6460,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2163,Z3446⟩,⟨⟨Z726,(R Z5180 u124 124),Z726,Z726⟩,⟨Z1534,Z6779,Z1534,Z1534⟩,(R u54 Z2559 54),Z3690⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4011 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z970 91),(R Z5814 u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1759,Z7200,Z1759,Z1759⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z349 u72 72),(R (R Z4740 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1198 u85 85),Z6225,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7510,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u108 Z607 108),(R (R Z4882 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1391 91),Z6528,(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u108 Z2264 108),Z3521⟩,⟨⟨(R Z774 u111 111),Z5308,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1553,Z6827,Z1553,Z1553⟩,(R u116 Z2627 116),Z3752⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4052,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5982,Z1018,Z1018⟩,⟨Z1818,Z7255,Z1818,Z1818⟩,(R u57 Z2949 57)⟩,⟨⟨Z482,(R (R Z4764 u8 8) u72 72),Z482,Z482⟩,⟨Z1236,Z6308,Z1236,Z1236⟩,⟨Z2028,Z7658,Z2028,Z2028⟩,(R u128 (R Z3315 u124 124) 128)⟩,⟨⟨Z666,Z5066,Z666,Z666⟩,⟨(R u91 Z1425 91),Z6593,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u46 (R (R Z2353 u38 38) u45 45) 46),Z3591⟩,⟨⟨Z809,Z5341,Z809,Z809⟩,⟨(R u91 Z1591 91),Z7043,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R u116 Z2697 116) u124 124),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4179 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z6102,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u108 Z1853 108),Z7345,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u27 Z518 27),(R (R Z4797 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1307,Z6361,Z1307,Z1307⟩,(R u121 Z2093 121),Z3378⟩,⟨⟨(R u6 Z685 6),(R Z5098 u22 22),(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1501,Z6748,Z1501,Z1501⟩,(R u47 (R u46 Z2439 46) 47),Z3639⟩,⟨⟨(R Z878 u85 85),(R Z5400 u124 124),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1634,Z7083,Z1634,Z1634⟩,(R Z2830 u53 53),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z905 u22 22),(R Z5431 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1643,Z7107,Z1643,Z1643⟩,Z2854⟩,⟨⟨(R Z162 u8 8),Z4259,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6122,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7362,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z546 91),(R (R (R Z4803 u8 8) u22 22) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1344,Z6369,Z1344,Z1344⟩,(R u46 Z2124 46),Z3388⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z5113,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨Z1510,Z6754,Z1510,Z1510⟩,(R u128 (R u108 Z2480 108) 128),Z3653⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3984 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R Z5499 u22 22),Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7176,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2895⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R Z4460 u124 124),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1173,Z6174,Z1173,Z1173⟩,⟨(R u101 Z1896 101),Z7442,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u54 (R u46 Z3166 46) 54)⟩,⟨⟨Z592,(R (R Z4834 u8 8) u72 72),Z592,Z592⟩,⟨(R u91 Z1379 91),Z6488,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u47 Z2188 47),Z3472⟩,⟨⟨(R u47 Z739 47),(R Z5191 u124 124),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1539,Z6785,Z1539,Z1539⟩,Z2577,Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4022 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z980 91),Z5907,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1773,Z7213,Z1773,Z1773⟩,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),(R (R Z4750 u8 8) u72 72),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1210,Z6238,Z1210,Z1210⟩,⟨(R u37 Z1971 37),Z7531,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u128 Z3294 128)⟩,⟨⟨Z612,(R (R Z4890 u8 8) u72 72),Z612,Z612⟩,⟨(R u27 Z1397 27),Z6537,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R (R u108 Z2273 108) u124 124),Z3545⟩,⟨⟨Z787,(R Z5318 u22 22),Z787,Z787⟩,⟨(R u27 Z1564 27),Z6839,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2674 116),Z3776⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4131 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1026,Z5992,Z1026,Z1026⟩,⟨(R (R Z1839 u44 44) u52 52),Z7295,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,(R u57 Z2955 57)⟩,⟨⟨Z497,(R (R Z4776 u8 8) u72 72),Z497,Z497⟩,⟨(R Z1252 u72 72),Z6315,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R (R Z2037 u8 8) u38 38),Z7697,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3326⟩,⟨⟨Z672,Z5076,Z672,Z672⟩,⟨(R u21 Z1449 21),Z6622,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u47 Z2390 47),Z3602⟩,⟨⟨(R Z825 u72 72),Z5356,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1603,Z7056,Z1603,Z1603⟩,(R u54 Z2764 54),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z911,(R Z5444 u22 22),Z911,Z911⟩,⟨(R u128 Z1647 128),Z7116,(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2858⟩,⟨⟨(R Z167 u8 8),Z4271,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1147 u70 70) u118 118),Z6133,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u108 Z1862 108),Z7401,(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z3105⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4807 u8 8) u22 22) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1350,Z6393,Z1350,Z1350⟩,(R Z2141 u44 44),Z3420⟩,⟨⟨Z709,Z5159,Z709,Z709⟩,⟨Z1519,Z6764,Z1519,Z1519⟩,(R u121 Z2516 121),Z3660⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3992 u8 8) u22 22) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z938 27),Z5676,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1712,Z7186,Z1712,Z1712⟩,(R u128 Z2905 128)⟩,⟨⟨Z300,(R Z4612 u124 124),Z300,Z300⟩,⟨Z1183,Z6190,Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z7453,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u108 Z598 108),(R (R (R Z4846 u8 8) u72 72) u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1383 91),Z6499,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2222 u111 111),Z3495⟩,⟨⟨Z755,Z5230,Z755,Z755⟩,⟨Z1544,Z6797,Z1544,Z1544⟩,(R Z2592 u118 118),Z3724⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4032 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,Z5958,Z995,Z995⟩,⟨Z1791,Z7230,Z1791,Z1791⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),(R (R Z4754 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6257,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1985 101),Z7634,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u128 Z3304 128)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4899 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u27 Z1401 27),Z6561,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u101 Z2322 101),Z3564⟩,⟨⟨(R Z798 u8 8),(R Z5326 u22 22),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1571 27),Z6854,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2683 116),Z3786⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4147,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u116 Z1030 116),Z5996,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u108 Z1846 108),Z7299,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2979 121)⟩,⟨⟨Z506,(R (R Z4785 u8 8) u72 72),Z506,Z506⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6319,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2061 u72 72),Z7739,(R Z2061 u72 72),(R Z2061 u72 72)⟩,Z3352⟩,⟨⟨(R u6 Z676 6),Z5086,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1476,Z6734,Z1476,Z1476⟩,(R u47 Z2402 47),Z3615⟩,⟨⟨(R Z829 u72 72),Z5363,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1623,Z7066,Z1623,Z1623⟩,(R u54 (R (R Z2779 u22 22) u38 38) 54),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z922,(R Z5462 u22 22),Z922,Z922⟩,⟨(R u128 Z1651 128),Z7126,(R u128 Z1651 128),(R u128 Z1651 128)⟩,Z2869⟩,⟨⟨(R Z188 u72 72),Z4312,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1155,Z6137,Z1155,Z1155⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),Z7423,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45) u53 53)⟩,(R u121 Z3132 121)⟩,⟨⟨Z566,(R (R (R Z4811 u8 8) u22 22) u72 72),Z566,Z566⟩,⟨Z1356,Z6454,Z1356,Z1356⟩,(R u108 Z2157 108),Z3434⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5175 u124 124),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1527,Z6770,Z1527,Z1527⟩,Z2541,Z3668⟩⟩,⟨⟨⟨Z35,(R (R Z4004 u8 8) u72 72),Z35,Z35⟩,⟨(R u27 Z954 27),(R Z5811 u124 124),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),Z7192,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨Z343,(R (R Z4733 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1195 u85 85),Z6201,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1932 101),Z7502,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u108 Z604 108),(R (R Z4872 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1388 91),Z6504,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2258 108),Z3515⟩,⟨⟨Z771,Z5281,Z771,Z771⟩,⟨Z1549,Z6819,Z1549,Z1549⟩,(R u116 Z2621 116),Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1011 u52 52),Z5972,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1814,Z7240,Z1814,Z1814⟩,Z2946⟩,⟨⟨Z475,(R (R Z4759 u8 8) u72 72),Z475,Z475⟩,⟨Z1229,Z6294,Z1229,Z1229⟩,⟨(R u101 Z1997 101),Z7644,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z647,(R Z5058 u22 22),Z647,Z647⟩,⟨(R u91 Z1421 91),Z6570,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u46 Z2348 46),Z3577⟩,⟨⟨Z804,Z5333,Z804,Z804⟩,⟨(R u91 Z1585 91),Z7039,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u116 Z2694 116) u124 124),Z3811⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4172,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u116 Z1034 116),Z6000,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1850 116),Z7333,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2998 u124 124)⟩,⟨⟨Z510,(R (R Z4792 u8 8) u72 72),Z510,Z510⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6344,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u57 Z2067 57),Z3373⟩,⟨⟨(R u46 Z681 46),(R Z5095 u22 22),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1496,Z6739,Z1496,Z1496⟩,(R u47 (R Z2406 u45 45) 47),Z3632⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5371,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1630 u64 64),Z7073,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2824,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z5476 u22 22),Z929,Z929⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7137,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u116 Z2891 116)⟩,⟨⟨(R Z192 u72 72),(R Z4343 u22 22),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u21 Z1161 21),Z6161,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1892 101),Z7432,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z577,(R (R (R Z4823 u8 8) u72 72) u124 124),Z577,Z577⟩,⟨(R u27 Z1367 27),Z6462,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R Z2168 u110 110),Z3447⟩,⟨⟨(R u47 Z728 47),Z5181,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨Z1535,Z6781,Z1535,Z1535⟩,(R u54 Z2560 54),Z3691⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4012 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),Z5816,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1760,Z7203,Z1760,Z1760⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z350 u72 72),(R (R Z4744 u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1199,Z6226,Z1199,Z1199⟩,⟨(R u37 Z1961 37),Z7514,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z3252⟩,⟨⟨Z608,(R (R Z4885 u8 8) u72 72),Z608,Z608⟩,⟨(R u91 Z1393 91),Z6533,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u108 Z2267 108),Z3524⟩,⟨⟨(R Z775 u111 111),Z5312,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u27 Z1554 27),Z6829,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2630 116),Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4063 u22 22),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u116 Z1019 116),Z5986,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1819,Z7257,Z1819,Z1819⟩,(R u57 Z2950 57)⟩,⟨⟨Z483,(R (R (R Z4765 u8 8) u72 72) u124 124),Z483,Z483⟩,⟨Z1238,Z6310,Z1238,Z1238⟩,⟨(R Z2032 u38 38),Z7665,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u128 (R Z3316 u124 124) 128)⟩,⟨⟨Z668,(R Z5070 u124 124),Z668,Z668⟩,⟨(R u91 Z1426 91),Z6594,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u46 (R (R Z2354 u38 38) u45 45) 46),Z3593⟩,⟨⟨Z815,Z5345,Z815,Z815⟩,⟨(R u91 Z1592 91),Z7044,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R u116 Z2698 116) u124 124),Z3817⟩⟩,⟨⟨⟨Z139,(R Z4180 u124 124),Z139,Z139⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z6106,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1854 116),Z7351,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u27 Z522 27),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1324,Z6362,Z1324,Z1324⟩,(R u121 Z2106 121),Z3380⟩,⟨⟨(R u46 (R u6 Z686 6) 46),(R (R Z5099 u22 22) u124 124),(R u46 (R u6 Z686 6) 46),(R u46 (R u6 Z686 6) 46)⟩,⟨Z1503,Z6749,Z1503,Z1503⟩,(R u47 Z2444 47),Z3641⟩,⟨⟨Z883,Z5401,Z883,Z883⟩,⟨(R u128 Z1636 128),Z7085,(R u128 Z1636 128),(R u128 Z1636 128)⟩,(R Z2832 u53 53),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z906 u22 22),(R Z5432 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1644,Z7108,Z1644,Z1644⟩,Z2855⟩,⟨⟨(R Z163 u8 8),Z4260,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z6129,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u108 Z1859 108),Z7368,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1345,Z6370,Z1345,Z1345⟩,(R u46 Z2134 46),Z3390⟩,⟨⟨Z698,Z5114,Z698,Z698⟩,⟨Z1512,Z6755,Z1512,Z1512⟩,(R u128 Z2481 128),Z3654⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R Z5507 u22 22) u124 124),Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7177,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4512,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1180,Z6176,Z1180,Z1180⟩,⟨(R u101 Z1897 101),Z7444,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u54 (R u46 Z3175 46) 54)⟩,⟨⟨Z593,(R (R (R Z4835 u8 8) u72 72) u124 124),Z593,Z593⟩,⟨(R u91 Z1380 91),Z6494,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2194 u44 44),Z3475⟩,⟨⟨Z751,Z5192,Z751,Z751⟩,⟨Z1540,Z6791,Z1540,Z1540⟩,(R u116 Z2581 116),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4024 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z982 91),Z5919,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1787,Z7227,Z1787,Z1787⟩,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z421 1),(R (R Z4751 u8 8) u72 72),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1219,Z6246,Z1219,Z1219⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7537,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u128 Z3298 128)⟩,⟨⟨Z618,(R (R (R Z4891 u8 8) u72 72) u124 124),Z618,Z618⟩,⟨(R u27 Z1398 27),Z6538,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R u108 Z2274 108) u124 124),Z3546⟩,⟨⟨Z789,(R Z5320 u22 22),Z789,Z789⟩,⟨(R u27 Z1565 27),Z6840,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2676 116),Z3778⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4134,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1027,Z5993,Z1027,Z1027⟩,⟨(R (R Z1842 u44 44) u52 52),Z7296,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z2956 57)⟩,⟨⟨Z498,(R (R Z4777 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1253 u72 72),Z6316,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2058,Z7703,Z2058,Z2058⟩,Z3327⟩,⟨⟨(R u6 Z673 6),Z5077,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R u21 Z1455 21),Z6624,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u47 Z2391 47),Z3603⟩,⟨⟨Z826,(R Z5360 u124 124),Z826,Z826⟩,⟨Z1606,Z7058,Z1606,Z1606⟩,(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,(R Z5445 u22 22),Z913,Z913⟩,⟨(R u128 Z1648 128),Z7118,(R u128 Z1648 128),(R u128 Z1648 128)⟩,Z2859⟩,⟨⟨Z175,Z4300,Z175,Z175⟩,⟨Z1148,Z6134,Z1148,Z1148⟩,⟨(R u116 Z1863 116),Z7402,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),(R (R (R Z4808 u8 8) u22 22) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1353,Z6394,Z1353,Z1353⟩,(R u108 Z2145 108),Z3425⟩,⟨⟨(R Z718 u70 70),Z5165,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1521 u22 22),Z6765,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u121 Z2523 121),Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3996 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z941 27),Z5678,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,Z7188,Z1726,Z1726⟩,(R u57 Z2923 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4614,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1184,Z6194,Z1184,Z1184⟩,⟨(R u101 Z1902 101),Z7459,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u108 Z600 108),(R (R Z4852 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),Z6501,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 Z2250 108),Z3496⟩,⟨⟨Z758,Z5231,Z758,Z758⟩,⟨Z1545,Z6798,Z1545,Z1545⟩,Z2594,Z3742⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4035 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,Z5962,Z1001,Z1001⟩,⟨Z1799,Z7236,Z1799,Z1799⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4755 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6258,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1987 101),Z7635,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u128 Z3305 128)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R (R Z4901 u8 8) u72 72) u124 124),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R u27 Z1402 27),Z6562,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u46 Z2341 46),Z3566⟩,⟨⟨(R Z799 u8 8),Z5327,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1572 27),Z6861,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2685 116),Z3787⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4154,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1031 116),Z5997,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1847 116),Z7305,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z2980 121)⟩,⟨⟨Z507,(R (R Z4786 u8 8) u72 72),Z507,Z507⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6320,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2062 u72 72),Z7746,(R Z2062 u72 72),(R Z2062 u72 72)⟩,Z3353⟩,⟨⟨(R u46 Z678 46),(R Z5088 u22 22),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1483,Z6736,Z1483,Z1483⟩,(R u47 (R Z2403 u45 45) 47),Z3616⟩,⟨⟨Z830,Z5364,Z830,Z830⟩,⟨Z1627,Z7068,Z1627,Z1627⟩,Z2806,Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3886,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z924,(R Z5469 u22 22),Z924,Z924⟩,⟨(R u128 Z1652 128),Z7128,(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u54 Z2875 54)⟩,⟨⟨(R Z189 u72 72),(R Z4314 u22 22),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1157,Z6138,Z1157,Z1157⟩,⟨(R u101 Z1889 101),Z7424,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z567,(R (R (R Z4812 u8 8) u22 22) u72 72),Z567,Z567⟩,⟨Z1357,Z6456,Z1357,Z1357⟩,(R u108 Z2158 108),Z3441⟩,⟨⟨(R (R Z723 u70 70) u110 110),Z5177,(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨Z1528,Z6771,Z1528,Z1528⟩,(R u54 Z2547 54),Z3670⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4007 u8 8) u72 72),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u91 Z964 91),Z5812,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),Z7193,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z347 u72 72),(R (R (R Z4736 u8 8) u22 22) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1196 u85 85),Z6202,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1958,Z7503,Z1958,Z1958⟩,(R u128 Z3239 128)⟩,⟨⟨Z605,(R (R Z4874 u8 8) u72 72),Z605,Z605⟩,⟨(R u91 Z1389 91),Z6525,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u108 Z2260 108),Z3517⟩,⟨⟨(R Z772 u111 111),Z5283,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1550,Z6820,Z1550,Z1550⟩,(R u116 Z2623 116),Z3749⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z4044 u8 8) u72 72),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R Z1014 u52 52),Z5974,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1815,Z7248,Z1815,Z1815⟩,(R u57 Z2947 57)⟩,⟨⟨Z480,(R (R Z4761 u8 8) u72 72),Z480,Z480⟩,⟨Z1231,Z6302,Z1231,Z1231⟩,⟨(R u101 Z2000 101),Z7650,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨Z656,Z5059,Z656,Z656⟩,⟨(R u91 Z1422 91),Z6571,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u46 (R (R Z2350 u38 38) u45 45) 46),Z3579⟩,⟨⟨Z806,Z5338,Z806,Z806⟩,⟨(R u91 Z1586 91),Z7041,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R u116 Z2695 116) u124 124),Z3813⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4175,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u116 Z1035 116),Z6021,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1851,Z7334,Z1851,Z1851⟩,Z2999⟩,⟨⟨Z511,(R (R Z4795 u8 8) u72 72),Z511,Z511⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6354,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u57 Z2074 57),Z3375⟩,⟨⟨(R u6 Z682 6),(R Z5096 u22 22),(R u6 Z682 6),(R u6 Z682 6)⟩,⟨(R Z1498 u85 85),Z6740,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2435,Z3633⟩,⟨⟨(R u65 Z859 65),Z5372,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1631 u64 64),Z7074,(R Z1631 u64 64),(R Z1631 u64 64)⟩,(R Z2827 u53 53),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3979 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,(R (R Z5478 u22 22) u124 124),Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7143,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u116 Z2892 116)⟩,⟨⟨(R Z193 u72 72),(R Z4347 u22 22),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u21 Z1163 21),Z6162,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u101 Z1893 101),Z7434,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z588 u44 44),(R (R Z4826 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1371 27),Z6464,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2170,Z3449⟩,⟨⟨(R u47 Z731 47),Z5182,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1536,Z6782,Z1536,Z1536⟩,(R Z2565 u52 52),Z3694⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4014 u8 8) u72 72),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z973 91),(R Z5866 u124 124),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1761,Z7205,Z1761,Z1761⟩,(R u121 Z2934 121)⟩,⟨⟨Z352,(R (R Z4747 u8 8) u72 72),Z352,Z352⟩,⟨Z1201,Z6228,Z1201,Z1201⟩,⟨(R u37 Z1962 37),Z7522,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u108 Z609 108),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1394,Z6534,Z1394,Z1394⟩,(R (R u108 Z2270 108) u124 124),Z3525⟩,⟨⟨Z777,(R Z5313 u22 22),Z777,Z777⟩,⟨(R u27 Z1558 27),Z6830,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2632,Z3757⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1021,Z5989,Z1021,Z1021⟩,⟨Z1822,Z7263,Z1822,Z1822⟩,(R u57 Z2951 57)⟩,⟨⟨Z484,(R (R Z4766 u8 8) u72 72),Z484,Z484⟩,⟨Z1249,Z6312,Z1249,Z1249⟩,⟨(R (R Z2033 u8 8) u38 38),Z7688,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3317⟩,⟨⟨Z669,Z5072,Z669,Z669⟩,⟨(R u91 Z1428 91),Z6595,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u46 (R Z2355 u38 38) 46),Z3594⟩,⟨⟨Z816,(R Z5349 u124 124),Z816,Z816⟩,⟨(R u91 Z1596 91),Z7045,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R (R u116 Z2699 116) u124 124),Z3820⟩⟩,⟨⟨⟨Z141,(R Z4195 u22 22),Z141,Z141⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z6110,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1855 108),Z7353,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4800 u8 8) u22 22) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1329,Z6363,Z1329,Z1329⟩,Z2112,Z3382⟩,⟨⟨(R u46 Z687 46),(R Z5100 u22 22),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1504,Z6750,Z1504,Z1504⟩,(R u46 Z2450 46),Z3642⟩,⟨⟨Z885,(R Z5412 u124 124),Z885,Z885⟩,⟨Z1640,Z7086,Z1640,Z1640⟩,Z2841,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z908 u22 22),(R Z5441 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u128 Z1645 128),Z7109,(R u128 Z1645 128),(R u128 Z1645 128)⟩,Z2856⟩,⟨⟨(R Z164 u8 8),Z4263,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z6130,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u116 Z1860 116),Z7375,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1347,Z6371,Z1347,Z1347⟩,(R u46 Z2135 46),Z3415⟩,⟨⟨Z700,Z5136,Z700,Z700⟩,⟨Z1513,Z6756,Z1513,Z1513⟩,(R u57 Z2490 57),Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z5508 u22 22),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7178,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4539,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1181,Z6178,Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z7445,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u54 (R u46 Z3178 46) 54)⟩,⟨⟨(R u108 Z595 108),(R (R Z4836 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1381 91),Z6497,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2198 108),Z3488⟩,⟨⟨Z752,Z5206,Z752,Z752⟩,⟨Z1541,Z6794,Z1541,Z1541⟩,(R u116 Z2582 116),Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4027 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z985,Z5923,Z985,Z985⟩,⟨Z1788,Z7228,Z1788,Z1788⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z434 65),(R (R Z4752 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6250,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7544,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u128 Z3299 128)⟩,⟨⟨Z621,(R (R Z4896 u8 8) u72 72),Z621,Z621⟩,⟨(R u27 Z1399 27),Z6539,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R u108 Z2275 108) u124 124),Z3550⟩,⟨⟨Z793,(R (R Z5324 u22 22) u124 124),Z793,Z793⟩,⟨(R u27 Z1566 27),Z6846,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2677 116),Z3780⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u116 Z1028 116),Z5994,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z7297,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R u121 Z2977 121)⟩,⟨⟨Z499,(R (R Z4783 u8 8) u72 72),Z499,Z499⟩,⟨Z1254,Z6317,Z1254,Z1254⟩,⟨(R Z2059 u72 72),Z7710,(R Z2059 u72 72),(R Z2059 u72 72)⟩,Z3339⟩,⟨⟨Z674,Z5081,Z674,Z674⟩,⟨(R u21 Z1467 21),Z6732,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u47 Z2392 47),Z3613⟩,⟨⟨(R Z827 u72 72),Z5361,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1614,Z7059,Z1614,Z1614⟩,(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z918,(R Z5452 u22 22),Z918,Z918⟩,⟨Z1649,Z7119,Z1649,Z1649⟩,(R u54 Z2862 54)⟩,⟨⟨Z177,(R Z4303 u124 124),Z177,Z177⟩,⟨(R u21 Z1151 21),Z6135,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7403,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z3112 57)⟩,⟨⟨Z560,(R (R (R Z4809 u8 8) u22 22) u72 72),Z560,Z560⟩,⟨Z1354,Z6450,Z1354,Z1354⟩,(R u108 Z2147 108),Z3432⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z5169 u124 124),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R Z1525 u22 22),Z6767,(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u121 Z2529 121),Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3999 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z945 27),Z5703,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1733 u38 38),Z7190,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u57 Z2924 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4616,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1193,Z6196,Z1193,Z1193⟩,⟨(R u101 Z1903 101),Z7466,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3211⟩,⟨⟨Z602,(R (R Z4864 u8 8) u72 72),Z602,Z602⟩,⟨(R u91 Z1385 91),Z6502,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u108 Z2253 108),Z3508⟩,⟨⟨Z761,Z5233,Z761,Z761⟩,⟨Z1546,Z6804,Z1546,Z1546⟩,(R Z2616 u52 52),Z3743⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4036 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5966,Z1003,Z1003⟩,⟨Z1812,Z7238,Z1812,Z1812⟩,(R u121 Z2944 121)⟩,⟨⟨Z459,(R (R Z4757 u8 8) u72 72),Z459,Z459⟩,⟨(R (R Z1227 u8 8) u22 22),Z6262,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1988 101),Z7641,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u128 Z3306 128)⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R (R Z4902 u8 8) u72 72) u124 124),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R u27 Z1403 27),Z6564,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u46 Z2342 46),Z3572⟩,⟨⟨(R Z801 u8 8),Z5328,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1580 91),Z7037,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2686 116),Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4156,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,Z5998,Z1032,Z1032⟩,⟨Z1848,Z7312,Z1848,Z1848⟩,(R u121 Z2981 121)⟩,⟨⟨Z508,(R (R Z4787 u8 8) u72 72),Z508,Z508⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6341,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2063 u72 72),Z7774,(R Z2063 u72 72),(R Z2063 u72 72)⟩,Z3359⟩,⟨⟨(R u6 Z679 6),(R Z5090 u22 22),(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R Z1494 u85 85),Z6737,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u47 (R Z2404 u45 45) 47),Z3619⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5366,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1628 u64 64),Z7070,(R Z1628 u64 64),(R Z1628 u64 64)⟩,Z2811,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3975 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z925,(R (R Z5470 u22 22) u124 124),Z925,Z925⟩,⟨Z1653,Z7129,Z1653,Z1653⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z190 u72 72),(R Z4327 u22 22),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1158,Z6139,Z1158,Z1158⟩,⟨(R u101 Z1890 101),Z7425,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z570,(R (R Z4813 u8 8) u72 72),Z570,Z570⟩,⟨(R u27 Z1362 27),Z6458,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u108 Z2159 108),Z3443⟩,⟨⟨Z724,Z5179,Z724,Z724⟩,⟨Z1531,Z6777,Z1531,Z1531⟩,(R u54 Z2558 54),Z3689⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4008 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),Z5813,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1758,Z7194,Z1758,Z1758⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z348 u72 72),(R (R Z4739 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1197 u85 85),Z6203,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1959 37),Z7504,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u108 Z606 108),(R (R Z4876 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1390 91),Z6526,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2262 108),Z3519⟩,⟨⟨(R Z773 u111 111),Z5305,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1552,Z6821,Z1552,Z1552⟩,(R u116 Z2626 116),Z3750⟩⟩,⟨⟨⟨Z88,(R (R Z4048 u8 8) u72 72),Z88,Z88⟩,⟨Z1016,Z5976,Z1016,Z1016⟩,⟨Z1817,Z7249,Z1817,Z1817⟩,(R u57 Z2948 57)⟩,⟨⟨Z481,(R (R Z4762 u8 8) u72 72),Z481,Z481⟩,⟨Z1232,Z6304,Z1232,Z1232⟩,⟨Z2011,Z7652,Z2011,Z2011⟩,(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨Z665,Z5065,Z665,Z665⟩,⟨(R u91 Z1423 91),Z6572,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u46 (R (R Z2351 u38 38) u45 45) 46),Z3589⟩,⟨⟨Z807,Z5340,Z807,Z807⟩,⟨(R u91 Z1590 91),Z7042,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2696 116),Z3814⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4178 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,Z6022,Z1036,Z1036⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7335,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z515 27),(R (R (R Z4796 u8 8) u72 72) u124 124),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6358,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R Z2086 u45 45),Z3376⟩,⟨⟨(R u46 Z684 46),(R Z5097 u22 22),(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1500,Z6746,Z1500,Z1500⟩,(R u47 (R u46 Z2437 46) 47),Z3635⟩,⟨⟨(R u65 Z866 65),Z5388,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1632 u64 64),Z7080,(R Z1632 u64 64),(R Z1632 u64 64)⟩,(R Z2829 u53 53),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3980 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R Z5480 u22 22),Z931,Z931⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7150,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u128 Z2893 128)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4354 u22 22),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1164 21),Z6164,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1894 101),Z7435,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z3155⟩,⟨⟨(R Z589 u44 44),(R (R Z4831 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1377 27),Z6485,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u47 Z2181 47),Z3469⟩,⟨⟨(R u47 Z733 47),Z5188,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1537,Z6783,Z1537,Z1537⟩,(R u116 Z2570 116),Z3696⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z4016 u8 8) u72 72),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z977 91),(R Z5869 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1762,Z7206,Z1762,Z1762⟩,(R u121 Z2935 121)⟩,⟨⟨Z406,(R (R (R Z4748 u8 8) u72 72) u124 124),Z406,Z406⟩,⟨Z1206,Z6234,Z1206,Z1206⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7523,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u128 Z3292 128)⟩,⟨⟨(R u108 Z610 108),(R (R Z4887 u8 8) u72 72),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1395 27),Z6535,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2271 108),Z3539⟩,⟨⟨Z783,(R Z5314 u22 22),Z783,Z783⟩,⟨(R u27 Z1559 27),Z6831,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2639,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1022 116),Z5990,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1825,Z7270,Z1825,Z1825⟩,(R u57 Z2952 57)⟩,⟨⟨Z485,(R (R Z4767 u8 8) u72 72),Z485,Z485⟩,⟨(R Z1250 u72 72),Z6313,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7689,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3321⟩,⟨⟨Z670,(R Z5073 u22 22),Z670,Z670⟩,⟨(R Z1446 u124 124),Z6596,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u47 Z2388 47),Z3596⟩,⟨⟨Z822,Z5350,Z822,Z822⟩,⟨(R u91 Z1597 91),Z7051,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2738 101),Z3823⟩⟩,⟨⟨⟨Z151,Z4239,Z151,Z151⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z6113,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1856 116),Z7354,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z534,(R (R (R Z4801 u8 8) u22 22) u72 72),Z534,Z534⟩,⟨Z1330,Z6364,Z1330,Z1330⟩,Z2117,Z3384⟩,⟨⟨(R u6 Z688 6),(R Z5101 u22 22),(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1506,Z6752,Z1506,Z1506⟩,(R u128 (R u108 Z2478 108) 128),Z3644⟩,⟨⟨Z898,(R Z5415 u124 124),Z898,Z898⟩,⟨(R u128 Z1641 128),Z7087,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2850,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30295 ok30295)
