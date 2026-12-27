import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s19887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135023667417153620) (lf 57349) (lf 57349)) (node (lf 516135) (lf 9445777877827245113356) (lf 516135) (lf 516135)) (lf 9371954918370892693662) (lf 3326217)) (node (node (lf 1206988891270258692) (lf 1135023663994601556) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106115557073053) (lf 140753058660456) (lf 106115557073053) (lf 106115557073053)) (lf 136904835915945) (lf 3375461)) (node (node (lf 14832345243) (lf 900812295054360606) (lf 14832345243) (lf 14832345243)) (lf 1468229558381068294) (lf 2056437) (lf 139651064135806)) (node (node (lf 7315267629) (lf 8559919828922833928200) (lf 7315267629) (lf 7315267629)) (lf 122609976533143) (lf 141304224719069) (lf 1008900883859898412))) (node (node (node (lf 1335435) (lf 1035953271707844708) (lf 1335435) (lf 1335435)) (node (lf 8120705081) (lf 8707854079378573721626) (lf 8120705081) (lf 8120705081)) (lf 15504007331) (lf 3424553)) (node (node (lf 1237139) (lf 8486258964412544385052) (lf 1237139) (lf 1237139)) (node (lf 8523341883) (lf 120959433146436) (lf 8523341883) (lf 8523341883)) (lf 16040960235) (lf 3408249)) (node (node (lf 999903581552459926) (lf 1026930677478359080) (lf 999903581552459926) (lf 999903581552459926)) (lf 745539) (lf 7852433461) (lf 1135014318682636312)) (node (node (lf 129754989961356) (lf 122054918258696) (lf 129754989961356) (lf 129754989961356)) (lf 1794139) (lf 14093889002893577404478) (lf 954870335466537012))) (node (node (node (lf 4764803079) (lf 783712106733486108) (lf 4764803079) (lf 4764803079)) (node (lf 11585104751533025091610) (lf 122057602613296) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 1099005867797004484) (lf 3522875)) (node (node (lf 954862087519273092) (lf 8412499009715336232988) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11806492703664705601592) (lf 140753461313646) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1135037413930401964) (lf 3441023)) (node (node (lf 15503581351) (lf 8265096202707324796972) (lf 15503581351) (lf 15503581351)) (lf 1794187) (lf 140754200461544) (lf 1144021518205829148)) (node (node (lf 26941189365801) (lf 9445795890026731372552) (lf 26941189365801) (lf 26941189365801)) (lf 68725987057749) (lf 70927023841345) (lf 1135014320964337722))) (node (node (node (lf 92919001391241) (lf 783720902826508332) (lf 92919001391241) (lf 92919001391241)) (node (lf 68723839311925) (lf 120959567364166) (lf 68723839311925) (lf 68723839311925)) (lf 1044962122311188646) (lf 3162443)) (node (node (lf 10404368998033204142098) (lf 1135017067730141212) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 581699) (lf 8707854103567829532742) (lf 581699) (lf 581699)) (lf 7449976881) (lf 107215269789760)) (node (node (lf 128104984289417) (lf 9298276008120105762874) (lf 128104984289417) (lf 128104984289417)) (lf 8043744303020015894674) (lf 2072701) (lf 963877533915988008)) (node (node (lf 106114751766697) (lf 108861046964236) (lf 106114751766697) (lf 106114751766697)) (lf 9298167940976408625308) (lf 141304224751841) (lf 123158725681248)))) (node (node (node (node (lf 286727) (lf 1026938375871692886) (lf 286727) (lf 286727)) (node (lf 1515671) (lf 103364428267546) (lf 1515671) (lf 1515671)) (lf 794719) (lf 3293453)) (node (node (lf 7527046280383705464964) (lf 1135033559599251558) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 139100905971885) (lf 107763951239216) (lf 139100905971885) (lf 139100905971885)) (lf 128108474212521) (lf 3408231)) (node (node (lf 12684861581) (lf 9298113863140357341214) (lf 12684861581) (lf 12684861581)) (lf 7896134315035445444742) (lf 2056403) (lf 878296495538143256)) (node (node (lf 33538393350157) (lf 1114120) (lf 33538393350157) (lf 33538393350157)) (lf 122060220711062) (lf 141304224522429) (lf 1116999921515298860))) (node (node (node (lf 7158066364012550996100) (lf 1135032463510175844) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953526453) (lf 1540156) (lf 12953526453) (lf 12953526453)) (lf 107598678076773038304280644) (lf 3309867)) (node (node (lf 12147957907) (lf 6420241642551826022428) (lf 12147957907) (lf 12147957907)) (node (lf 12953575611) (lf 122059079008326) (lf 12953575611) (lf 12953575611)) (lf 16846282987) (lf 3539321)) (node (node (lf 15167963299) (lf 8486457129393218813992) (lf 15167963299) (lf 15167963299)) (lf 1695949) (lf 16712114357) (lf 878297595318222876)) (node (node (lf 385063) (lf 7305703361494888349704) (lf 385063) (lf 385063)) (lf 14967087323) (lf 141304358985951) (lf 1026927929504596020))) (node (node (node (lf 13355786375) (lf 963856091828633628) (lf 13355786375) (lf 13355786375)) (node (lf 137451705688218) (lf 108864268189756) (lf 137451705688218) (lf 137451705688218)) (lf 13208364209916567371814) (lf 3408193)) (node (node (lf 10671562903) (lf 9371729701549977747484) (lf 10671562903) (lf 10671562903)) (node (lf 106115691421873) (lf 8781641067768174051376) (lf 106115691421873) (lf 106115691421873)) (lf 7449927727) (lf 83572548526104)) (node (node (lf 26940786663433) (lf 9298167914032467279916) (lf 26940786663433) (lf 26940786663433)) (lf 15906480325) (lf 140754200363192) (lf 109964250300446)) (node (node (lf 4362477615) (lf 96766418878476) (lf 4362477615) (lf 4362477615)) (lf 12839492374438441861204) (lf 8658067577) (lf 963877535526600768))) (node (node (node (lf 6198790635083801870468) (lf 1008900884195442732) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 68723570810909) (lf 130855172161606) (lf 68723570810909) (lf 68723570810909)) (lf 66527500755045) (lf 3342667)) (node (node (lf 102815008792731) (lf 8265105201110486532124) (lf 102815008792731) (lf 102815008792731)) (node (lf 1859779) (lf 9445732885811436437596) (lf 1859779) (lf 1859779)) (lf 909361) (lf 117657408987222)) (node (node (lf 1044931881915957384) (lf 1035953272043389028) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 7852433477) (lf 114852675792889672658419804) (lf 1035935127954047016)) (node (node (lf 7084346957107568115856) (lf 130851279847436) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 69825498701855) (lf 1157564759124410592) (lf 136352865214584)))) (node (node (node (node (lf 548899) (lf 1144031966183538774) (lf 548899) (lf 548899)) (node (lf 104465954029718) (lf 129752707727386) (lf 104465954029718) (lf 104465954029718)) (lf 141302345490653) (lf 3244303)) (node (node (lf 18119770142) (lf 8412426952121298173980) (lf 18119770142) (lf 18119770142)) (node (lf 9298010295745849426076) (lf 129754184122416) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1049465172316979368) (lf 3375473)) (node (node (lf 990895282651873420) (lf 7822194198753371848744) (lf 990895282651873420) (lf 990895282651873420)) (lf 110514274869385) (lf 8389599349) (lf 109964250251288)) (node (node (lf 103915728511117) (lf 129751499767816) (lf 103915728511117) (lf 103915728511117)) (lf 5839167513) (lf 139104127525053) (lf 109964250431534))) (node (node (node (lf 9463472261) (lf 1135033563021803622) (lf 9463472261) (lf 9463472261)) (node (lf 12953526441) (lf 1818718) (lf 12953526441) (lf 12953526441)) (lf 130307497681093) (lf 3424565)) (node (node (lf 12147957893) (lf 8264916049926136627228) (lf 12147957893) (lf 12147957893)) (node (lf 12819325103) (lf 122060555403356) (lf 12819325103) (lf 12819325103)) (lf 8389500973) (lf 3391869)) (node (node (lf 6912598055) (lf 8486529186987256873000) (lf 6912598055) (lf 6912598055)) (lf 1679499) (lf 16443547861) (lf 954870333855924252)) (node (node (lf 131404458762415) (lf 8707745983091911983112) (lf 131404458762415) (lf 131404458762415)) (lf 14967070931) (lf 141304358756543) (lf 1144021519816441908))) (node (node (node (lf 1188963496369373188) (lf 1116978479159509020) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35738222026781) (lf 130854501072956) (lf 35738222026781) (lf 35738222026781)) (lf 128108608643239) (lf 3547567)) (node (node (lf 1253401) (lf 9150422815860589019164) (lf 1253401) (lf 1253401)) (node (lf 141300197695665) (lf 8781713125362212110384) (lf 141300197695665) (lf 141300197695665)) (lf 1144045712696983758) (lf 86871083409438)) (node (node (lf 10920940896786378440712) (lf 9298194936729743179822) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 15906480269) (lf 8523833403) (lf 774711504212951080)) (node (node (lf 4362477609) (lf 122055186694156) (lf 4362477609) (lf 4362477609)) (lf 123709890928797) (lf 8658034753) (lf 1026927930309902400))) (node (node (node (lf 7379454317793767399558) (lf 1135001673762045996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 106115557187741) (lf 129757136912476) (lf 106115557187741) (lf 106115557187741)) (lf 8121032805) (lf 3260753)) (node (node (lf 8043618172539877081226) (lf 9150611967044938924060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1459221259480481796) (lf 8707908159957497610334) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1056873) (lf 125353990381668)) (node (node (lf 3959808045) (lf 9298276022413756923988) (lf 3959808045) (lf 3959808045)) (lf 134705007206597) (lf 114852675792886373586534460) (lf 783720902490964012)) (node (node (lf 864788446778294416) (lf 8707754992490189996044) (lf 864788446778294416) (lf 864788446778294416)) (lf 123710025162911) (lf 1157563659344150720) (lf 1008922874092453972)))) (node (node (node (node (lf 1597573) (lf 1135030260728823904) (lf 1597573) (lf 1597573)) (node (lf 3825639449) (lf 108861986488346) (lf 3825639449) (lf 3825639449)) (lf 1859683) (lf 3277083)) (node (node (lf 96766755176584) (lf 6862945485923151052828) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362592287) (lf 120958896275516) (lf 4362592287) (lf 4362592287)) (lf 1925227) (lf 3391859)) (node (node (lf 52231030431771) (lf 900822191330246696) (lf 52231030431771) (lf 52231030431771)) (lf 110514207752328) (lf 8389566565) (lf 1026904287253135384)) (node (node (lf 103365905588364) (lf 103363220307976) (lf 103365905588364) (lf 103365905588364)) (lf 8120967253) (lf 9445872513899808129212) (lf 1135014320159031342))) (node (node (node (lf 13221601413) (lf 1144052853146370172) (lf 13221601413) (lf 13221601413)) (node (lf 16711622825) (lf 2097280) (lf 16711622825) (lf 16711622825)) (lf 134706081079493) (lf 3522871)) (node (node (lf 954848893111255172) (lf 9371720694350722990108) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 17114325167) (lf 140752387571806) (lf 17114325167) (lf 17114325167)) (lf 139104127590573) (lf 3539325)) (node (node (lf 15503532199) (lf 9372062974519473537064) (lf 15503532199) (lf 15503532199)) (lf 1695883) (lf 8658034793) (lf 1116978478823964700)) (node (node (lf 130854635831471) (lf 8707854069482969071624) (lf 130854635831471) (lf 130854635831471)) (lf 16846119067) (lf 1148555359906676926) (lf 1026922978950807610))) (node (node (node (lf 110511187370119) (lf 774711504548495400) (lf 110511187370119) (lf 110511187370119)) (node (lf 68723570860077) (lf 127556503011396) (lf 68723570860077) (lf 68723570860077)) (lf 131407143526599) (lf 3342661)) (node (node (lf 101165338640520) (lf 954873082634993692) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231151792) (lf 9445732872617296904260) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1144045712428351662) (lf 107213927612460)) (node (node (lf 128104984289447) (lf 9150539925943575281722) (lf 128104984289447) (lf 128104984289447)) (lf 2752608) (lf 16980598971) (lf 878304193193394216)) (node (node (lf 97318524526737) (lf 140746884644876) (lf 97318524526737) (lf 97318524526737)) (lf 8265136760400524181660) (lf 141304359002305) (lf 1135014321366990912))) (node (node (node (lf 1155085) (lf 123158725263456) (lf 1155085) (lf 1155085)) (node (lf 139100906021037) (lf 129757271130206) (lf 139100906021037) (lf 139100906021037)) (lf 136904835916005) (lf 3195229)) (node (node (lf 51131384569883) (lf 9298194926834138529820) (lf 51131384569883) (lf 51131384569883)) (node (lf 8412670170696942895236) (lf 8781713156148537688168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1007733) (lf 136349106659448)) (node (node (lf 1342130966965354530) (lf 9298276032309361573990) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 1098999269653364932) (lf 139105067180253) (lf 878307491996762156)) (node (node (lf 16443220149) (lf 8707863078881247084556) (lf 16443220149) (lf 16443220149)) (lf 9371954918371161194702) (lf 3383707) (lf 1035944475614822484))))) (node (node (node (node (node (lf 286725) (lf 1144030866671910996) (lf 286725) (lf 286725)) (node (lf 1396149973103722518) (lf 8781713105571002810380) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 9371950412022486253726) (lf 3178765)) (node (node (lf 95118293082253) (lf 1008923973939626070) (lf 95118293082253) (lf 95118293082253)) (node (lf 139101174472877) (lf 130857722298476) (lf 139101174472877) (lf 139101174472877)) (lf 128108608430249) (lf 3391845)) (node (node (lf 103914386186381) (lf 9150341752166807830558) (lf 103914386186381) (lf 103914386186381)) (lf 127008023060679) (lf 2007267) (lf 878287699444989976)) (node (node (lf 4094009357) (lf 8707493781512778776584) (lf 4094009357) (lf 4094009357)) (lf 122060220809414) (lf 141304224719037) (lf 1026915282369413164))) (node (node (node (lf 1597579) (lf 1117018061242564708) (lf 1597579) (lf 1597579)) (node (lf 3825541145) (lf 8707908122574102265882) (lf 3825541145) (lf 3825541145)) (lf 8634112179769926238370) (lf 3457321)) (node (node (lf 1269907) (lf 9150341751067296202780) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 122058944790596) (lf 4228243487) (lf 4228243487)) (lf 15906726115) (lf 3424633)) (node (node (lf 122058542669978) (lf 1035937876733116456) (lf 122058542669978) (lf 122058542669978)) (lf 876611) (lf 16980582645) (lf 1144021517937393688)) (node (node (lf 1433647) (lf 129751499767816) (lf 1433647) (lf 1433647)) (lf 6376104027) (lf 14093889002893577273406) (lf 963877534721294388))) (node (node (node (lf 581639) (lf 837755302262030364) (lf 581639) (lf 581639)) (node (lf 104466222637210) (lf 127555160834096) (lf 104466222637210) (lf 104466222637210)) (lf 1099008066820260036) (lf 3309885)) (node (node (lf 2080579607) (lf 8486285986010308657180) (lf 2080579607) (lf 2080579607)) (node (lf 11806492703664705601584) (lf 8560181059691454447664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1135037413527748780) (lf 3473791)) (node (node (lf 15503515783) (lf 9150539918246993887276) (lf 15503515783) (lf 15503515783)) (lf 1925259) (lf 1153058410180968632) (lf 878294296917508126)) (node (node (lf 3288719405) (lf 84671790792716) (lf 3288719405) (lf 3288719405)) (lf 53332555767837) (lf 8658083961) (lf 1144021520219095098))) (node (node (node (lf 110511187435657) (lf 837764098355052588) (lf 110511187435657) (lf 110511187435657)) (node (lf 68723839311917) (lf 122059079008326) (lf 68723839311917) (lf 68723839311917)) (lf 1071983720075411622) (lf 3195211)) (node (node (lf 10404369013426501156891) (lf 8412670146501176623132) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1614019) (lf 8707863110767084290118) (lf 1614019) (lf 1614019)) (lf 909417) (lf 13423370384)) (node (node (lf 128105521160329) (lf 1008922878186094676) (lf 128105521160329) (lf 128105521160329)) (lf 1744981) (lf 70926889492573) (lf 1008913530189774888)) (node (node (lf 97318390276241) (lf 120955675049996) (lf 97318390276241) (lf 97318390276241)) (lf 1826911) (lf 141304224751809) (lf 125357748478052)))) (node (node (node (node (lf 548871) (lf 1035945575126450262) (lf 548871) (lf 548871)) (node (lf 1564839) (lf 108861986488346) (lf 1564839) (lf 1564839)) (lf 794717) (lf 3326221)) (node (node (lf 7527046286980775231620) (lf 6420178592157042720796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 139100905971869) (lf 108863462883376) (lf 139100905971869) (lf 139100905971869)) (lf 136904835670185) (lf 3424615)) (node (node (lf 14832345229) (lf 9298194927933650157598) (lf 14832345229) (lf 14832345229)) (lf 8486430125394151096454) (lf 1859795) (lf 878300893584719896)) (node (node (lf 59927477755949) (lf 103363220307976) (lf 59927477755949) (lf 59927477755949)) (lf 999917328870719638) (lf 139104664527069) (lf 1135014320024813612))) (node (node (node (lf 872488965) (lf 1144039659006836836) (lf 872488965) (lf 872488965)) (node (lf 12416622761) (lf 1605700) (lf 12416622761) (lf 12416622761)) (lf 13134604257418583777378) (lf 3326251)) (node (node (lf 10537345157) (lf 6862963500321660567580) (lf 10537345157) (lf 10537345157)) (node (lf 12953575599) (lf 129755660517446) (lf 12953575599) (lf 12953575599)) (lf 1941613) (lf 3187075)) (node (node (lf 1368103) (lf 9150539916047970631720) (lf 1368103) (lf 1368103)) (lf 1679555) (lf 16980549861) (lf 109961632899100)) (node (node (lf 516143) (lf 8560081958509419560968) (lf 516143) (lf 516143)) (lf 14832853203) (lf 141304358985919) (lf 1035935128759353396))) (node (node (node (lf 13355901063) (lf 1008892088102420508) (lf 13355901063) (lf 13355901063)) (node (lf 1548349) (lf 120958896275516) (lf 1548349) (lf 1548349)) (lf 13208364209916567142438) (lf 3440961)) (node (node (lf 14429659287) (lf 900822190524940316) (lf 14429659287) (lf 14429659287)) (node (lf 141300197744829) (lf 8707863098672456384560) (lf 141300197744829) (lf 141300197744829)) (lf 8523735087) (lf 107212585435160)) (node (node (lf 57727649128457) (lf 9372080991117006307372) (lf 57727649128457) (lf 57727649128457)) (lf 13758931085) (lf 2056315) (lf 963877533244899358)) (node (node (lf 35737416605737) (lf 103363488743436) (lf 35737416605737) (lf 35737416605737)) (lf 12839366271999406669852) (lf 8658067553) (lf 1008911878976176192))) (node (node (node (lf 7379382255801213173892) (lf 1026915282704957484) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95509714830349899919622172) (lf 140750776959046) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 57731273498665) (lf 3178833)) (node (node (lf 6862900449933387776138) (lf 9371909845535072895004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 8781695135152958406748) (lf 1613893) (lf 1613893)) (lf 893033) (lf 117660831580246)) (node (node (lf 1044936279962468488) (lf 1117018065336205412) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 121510330785989) (lf 114852675792889672658419772) (lf 1116999921246863400)) (node (node (lf 864788446912544936) (lf 140746884644876) (lf 864788446912544936) (lf 864788446912544936)) (lf 69825364418591) (lf 1157564759124410560) (lf 138551888470140)))) (node (node (node (node (lf 1106053) (lf 1026943869671735392) (lf 1106053) (lf 1106053)) (node (lf 1515577) (lf 130852219371546) (lf 1515577) (lf 1515577)) (lf 15101313244) (lf 3326223)) (node (node (lf 97316510998665) (lf 9371657643955939688476) (lf 97316510998665) (lf 97316510998665)) (node (lf 1564735) (lf 140749300564016) (lf 1564735) (lf 1564735)) (lf 9150634525732254580904) (lf 3441009)) (node (node (lf 1302559) (lf 7822203205952626606120) (lf 1302559) (lf 1302559)) (lf 128106595147913) (lf 8121131109) (lf 954870333587488792)) (node (node (lf 130304812916909) (lf 130851011411976) (lf 130304812916909) (lf 130304812916909)) (lf 8120967255) (lf 9445872513900345131228) (lf 1026916381881040942))) (node (node (node (lf 1122437) (lf 1144040762276560998) (lf 1122437) (lf 1122437)) (node (lf 12953526425) (lf 1900648) (lf 12953526425) (lf 12953526425)) (lf 134706081112293) (lf 3473717)) (node (node (lf 14295670937) (lf 8486276978811053899804) (lf 14295670937) (lf 14295670937)) (node (lf 12819325087) (lf 129757136912476) (lf 12819325087) (lf 12819325087)) (lf 68726792429613) (lf 3416479)) (node (node (lf 11342766243) (lf 9150611973642008690728) (lf 11342766243) (lf 11342766243)) (lf 1695939) (lf 16443547829) (lf 963877533110681628)) (node (node (lf 104465417232550) (lf 8781532959386884407304) (lf 104465417232550) (lf 104465417232550)) (lf 16846151899) (lf 140204578824415) (lf 878307492936286266))) (node (node (node (lf 1188972292462395396) (lf 1134992877669023772) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 68723839311931) (lf 108864805060676) (lf 68723839311931) (lf 68723839311931)) (lf 131407277777095) (lf 3178821)) (node (node (lf 1677910025) (lf 9297996768450533867548) (lf 1677910025) (lf 1677910025)) (node (lf 869299194305118384) (lf 8560280145480326545468) (lf 869299194305118384) (lf 869299194305118384)) (lf 1144045712696983726) (lf 107212988088350)) (node (node (lf 89464347826477860678582280) (lf 9298276001523035996206) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14966972615) (lf 17114833147) (lf 878296496611885096)) (node (node (lf 11215908654132681343016) (lf 127552744914956) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 139103322218653) (lf 8657838145) (lf 1035935129564659776))) (node (node (node (lf 7379454317793767399556) (lf 1144008873016803372) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 139101174472891) (lf 130856648556636) (lf 139101174472891) (lf 139101174472891)) (lf 7047258153) (lf 3293521)) (node (node (lf 1286173) (lf 9298185919634883772444) (lf 1286173) (lf 1286173)) (node (lf 125908377215173) (lf 8781695136252470034526) (lf 125908377215173) (lf 125908377215173)) (lf 860209) (lf 125357412974692)) (node (node (lf 1342104577880981538) (lf 9372062998708729348180) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 14832804037) (lf 141304224768237) (lf 878297596391964716)) (node (node (lf 1482805) (lf 8560280119092047478796) (lf 1482805) (lf 1482805)) (lf 140202833862815) (lf 3252619) (lf 1008922877850550356)))) (node (node (node (node (lf 1138823) (lf 1135030264486920288) (lf 1138823) (lf 1138823)) (node (lf 8120639541) (lf 120956614574106) (lf 8120639541) (lf 8120639541)) (lf 6913040483) (lf 3293467)) (node (node (lf 11812348044) (lf 900812294920142876) (lf 11812348044) (lf 11812348044)) (node (lf 8523358271) (lf 129754989428796) (lf 8523358271) (lf 8523358271)) (lf 7449976939) (lf 3424627)) (node (node (lf 122608365592731) (lf 7822257249148155150376) (lf 122608365592731) (lf 122608365592731)) (lf 1044945627757707400) (lf 8389566549) (lf 1026927927625547800)) (node (node (lf 129754989985965) (lf 107761266884616) (lf 129754989985965) (lf 129754989985965)) (lf 6510256153) (lf 9335178535360133824700) (lf 878304193998700596))) (node (node (node (lf 1613957) (lf 1144052856904466556) (lf 1613957) (lf 1613957)) (node (lf 16711622809) (lf 107763951239216) (lf 16711622809) (lf 16711622809)) (lf 9003074085041039229124) (lf 3359035)) (node (node (lf 954862087519273106) (lf 900815593455075356) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 17114325151) (lf 140753058660456) (lf 17114325151) (lf 17114325151)) (lf 1135037413930598604) (lf 3359103)) (node (node (lf 11745419427) (lf 900815594528817196) (lf 11745419427) (lf 11745419427)) (lf 1794243) (lf 13872528070710125199416) (lf 1116999920441557020)) (node (node (lf 1071961176731410598) (lf 8781641045777941495816) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 9224371956933029675162) (lf 2105473) (lf 1026927929907249210))) (node (node (node (lf 84122371432581) (lf 783718703803252776) (lf 84122371432581) (lf 84122371432581)) (node (lf 68723570860061) (lf 129755526299716) (lf 68723570860061) (lf 68723570860061)) (lf 131407143297191) (lf 3162439)) (node (node (lf 1269787) (lf 1008916278163537948) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 8707908145663846449220) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 9372022478413690945710) (lf 107214061830190)) (node (node (lf 128104447402121) (lf 9298113878533520130106) (lf 128104447402121) (lf 128104447402121)) (lf 5839167571) (lf 17114816731) (lf 878307491728326696)) (node (node (lf 106114751783081) (lf 96766418878476) (lf 106114751783081) (lf 106114751783081)) (lf 9298167940976811344028) (lf 141304358969569) (lf 1144021520621748288))) (node (node (node (lf 147336437276676) (lf 126457260146790) (lf 147336437276676) (lf 147336437276676)) (node (lf 106115557138605) (lf 130856782774366) (lf 106115557138605) (lf 106115557138605)) (lf 128108608659657) (lf 3277149)) (node (node (lf 51131384569869) (lf 9298275991627431346204) (lf 51131384569869) (lf 51131384569869)) (node (lf 8412670172895966150788) (lf 9445795942803289505896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 958563) (lf 136352529252472)) (node (node (lf 1417261) (lf 5682227753418909384712) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 139105067180221) (lf 109964250415148)) (node (node (lf 134153036562613) (lf 9445732841830971326476) (lf 134153036562613) (lf 134153036562613)) (lf 8265145767599913156766) (lf 3178761) (lf 1117009265149542484))))) (node (node (node (node (node (lf 548869) (lf 1008923977362178134) (lf 548869) (lf 548869)) (node (lf 1564857) (lf 1261594) (lf 1564857) (lf 1564857)) (lf 1843297) (lf 3195149)) (node (node (lf 6346382602072256233604) (lf 1117015862554853472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 139101174472861) (lf 140753327095916) (lf 139101174472861) (lf 139101174472861)) (lf 136904835899593) (lf 3457381)) (node (node (lf 121506572230797) (lf 9297942726354516951070) (lf 121506572230797) (lf 121506572230797)) (lf 127007083520135) (lf 2007251) (lf 878288798956634136)) (node (node (lf 7315365933) (lf 9445363544462503018504) (lf 7315365933) (lf 7315365933)) (lf 122060220809366) (lf 141304224653533) (lf 1026927928967725100))) (node (node (node (lf 1597587) (lf 1117018065000661092) (lf 1597587) (lf 1597587)) (node (lf 8120639529) (lf 9445777885523826507802) (lf 8120639529) (lf 8120639529)) (lf 1876069) (lf 3162411)) (node (node (lf 1728659) (lf 9297915703657241051164) (lf 1728659) (lf 1728659)) (node (lf 8523341871) (lf 129755526299716) (lf 8523341871) (lf 8523341871)) (lf 16846266603) (lf 3449251)) (node (node (lf 122058542669974) (lf 1117002670025932840) (lf 122058542669974) (lf 122058542669974)) (lf 876635) (lf 16712114405) (lf 756690508633669660)) (node (node (lf 401455) (lf 130851011411976) (lf 401455) (lf 401455)) (lf 6241869851) (lf 14093889002892771967038) (lf 1008913530995081268))) (node (node (node (lf 10134560903) (lf 109961632940060) (lf 10134560903) (lf 10134560903)) (node (lf 137451705696443) (lf 129754184122416) (lf 137451705696443) (lf 137451705696443)) (lf 1099008067021611204) (lf 3350935)) (node (node (lf 5838675991) (lf 9150368772665060474908) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705568816) (lf 8707755012281399296048) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1957999) (lf 3539327)) (node (node (lf 8486285992611741450374) (lf 9298113870836938735660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8634058124478226382986) (lf 140754200461496) (lf 878296495940796446)) (node (node (lf 35737416622121) (lf 84671790792716) (lf 35737416622121) (lf 35737416622121)) (lf 68725987057693) (lf 8658083937) (lf 109964250579008))) (node (node (node (lf 110512261177481) (lf 109962706681900) (lf 110512261177481) (lf 110512261177481)) (node (lf 68723839311901) (lf 127556637229126) (lf 68723839311901) (lf 68723839311901)) (lf 1908841) (lf 3260747)) (node (node (lf 10404369013426366930962) (lf 9150539909450900865052) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1630403) (lf 8781713137456840015942) (lf 1630403) (lf 1630403)) (lf 1056879) (lf 116557897359444)) (node (node (lf 828759099802173576) (lf 1135023667752697940) (lf 828759099802173576) (lf 828759099802173576)) (lf 5704933445) (lf 70926889361469) (lf 1026913083346157608)) (node (node (lf 106114751766673) (lf 122055186694156) (lf 106114751766673) (lf 106114751766673)) (lf 69825498701911) (lf 141304224555201) (lf 125357748936804)))) (node (node (node (node (lf 286739) (lf 1117010368419266646) (lf 286739) (lf 286739)) (node (lf 1564823) (lf 120956614574106) (lf 1564823) (lf 1564823)) (lf 8657838173) (lf 3162383)) (node (node (lf 18119639046) (lf 7895918118056491204636) (lf 18119639046) (lf 18119639046)) (node (lf 139100905906333) (lf 120958090969136) (lf 139100905906333) (lf 139100905906333)) (lf 1117020816129425608) (lf 3309933)) (node (node (lf 14832607389) (lf 9372080983420424912926) (lf 14832607389) (lf 14832607389)) (lf 8486466157489704943750) (lf 137455329886418) (lf 878304192119652376)) (node (node (lf 59926672416781) (lf 120955406614536) (lf 59926672416781) (lf 59926672416781)) (lf 6510272597) (lf 139104664527037) (lf 1144021519279570988))) (node (node (node (lf 4630585349) (lf 1144039662764933220) (lf 4630585349) (lf 4630585349)) (node (lf 12416622745) (lf 1622086) (lf 12416622745) (lf 12416622745)) (lf 130307766132963) (lf 3178801)) (node (node (lf 12147990681) (lf 900814493943431196) (lf 12147990681) (lf 12147990681)) (node (lf 12953575583) (lf 130855172161606) (lf 12953575583) (lf 12953575583)) (lf 8389501029) (lf 3219847)) (node (node (lf 3154452519) (lf 9298113868637915480104) (lf 3154452519) (lf 3154452519)) (lf 1794253) (lf 16980549845) (lf 109964250284060)) (node (node (lf 909359) (lf 8707655911099364409352) (lf 909359) (lf 909359)) (lf 16846135515) (lf 141304358887647) (lf 1116999922052169780))) (node (node (node (lf 13356032135) (lf 1026906486611935260) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026805) (lf 127555966140476) (lf 35738222026805) (lf 35738222026805)) (lf 131407277777123) (lf 3473729)) (node (node (lf 14429708439) (lf 7822257242551085383708) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744817) (lf 8707908134668730171440) (lf 141300197744817) (lf 141300197744817)) (lf 69826438291503) (lf 85771571781660)) (node (node (lf 10920940896786848227366) (lf 9297996778346138517550) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 15906611405) (lf 8523849851) (lf 1116999920575774750)) (node (node (lf 3288703017) (lf 107761535320076) (lf 3288703017) (lf 3288703017)) (lf 12839492374438441861148) (lf 8658067521) (lf 1008913531800387648))) (node (node (node (lf 7379454313395251101828) (lf 1035922481959714860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106115557187765) (lf 122060555403356) (lf 106115557187765) (lf 106115557187765)) (lf 8121032807) (lf 3211601)) (node (node (lf 8043492070650799079562) (lf 9298167905236374257692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1459221260487139394) (lf 9445777921807710224476) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1056877) (lf 123154967126112)) (node (node (lf 8560118009301034123400) (lf 1117019164847833190) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14832804051) (lf 114852675792889672658288700) (lf 1135014319756378152)) (node (node (lf 797232803100295312) (lf 6936768482219049484300) (lf 797232803100295312) (lf 797232803100295312)) (lf 12913288357932669026334) (lf 1157564759124213952) (lf 139651400097918)))) (node (node (node (node (lf 1138821) (lf 1117015862219309152) (lf 1138821) (lf 1138821)) (node (lf 4362543157) (lf 96767358402586) (lf 4362543157) (lf 4362543157)) (lf 17181712606) (lf 3162395)) (node (node (lf 96766755176584) (lf 6346436651858344083484) (lf 96766755176584) (lf 96766755176584)) (node (lf 4362592315) (lf 107764756545596) (lf 4362592315) (lf 4362592315)) (lf 1117020816129196200) (lf 3457393)) (node (node (lf 52228882915351) (lf 9297942731852075089960) (lf 52228882915351) (lf 52228882915351)) (lf 128106595131529) (lf 8121131093) (lf 963877532842246168)) (node (node (lf 130304007577741) (lf 140746616209416) (lf 130304007577741) (lf 130304007577741)) (lf 6510272537) (lf 9445872513900345131196) (lf 1026927929101942830))) (node (node (node (lf 13221568645) (lf 1135043458626453624) (lf 13221568645) (lf 13221568645)) (node (lf 16711688377) (lf 1933420) (lf 16711688377) (lf 16711688377)) (lf 130307766132933) (lf 3522869)) (node (node (lf 14295670941) (lf 9150359765465805717532) (lf 14295670941) (lf 14295670941)) (node (lf 17114325179) (lf 130856648556636) (lf 17114325179) (lf 17114325179)) (lf 13429788191944845590572) (lf 3441021)) (node (node (lf 11745435815) (lf 9150620980841263448104) (lf 11745435815) (lf 11745435815)) (lf 1794255) (lf 16443416757) (lf 1008892087766876188)) (node (node (lf 1071961176731410598) (lf 8707754990291166740488) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14967070875) (lf 1153061709118554302) (lf 109964250529850))) (node (node (node (lf 84122371432583) (lf 1144000076923781148) (lf 84122371432583) (lf 84122371432583)) (node (lf 33539064504365) (lf 120959433146436) (lf 33539064504365) (lf 33539064504365)) (lf 131407277777063) (lf 3195205)) (node (node (lf 10268893321) (lf 9371783744745506291740) (lf 10268893321) (lf 10268893321)) (node (lf 9445602264933595545776) (lf 8781641074365243818044) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1076488969238724782) (lf 107213659177000)) (node (node (lf 10920940896786848227336) (lf 9372080992216517935150) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 16040714439) (lf 16980599019) (lf 783718703467708456)) (node (node (lf 97318524526761) (lf 129751768203276) (lf 97318524526761) (lf 97318524526761)) (lf 139103053717661) (lf 141304359002361) (lf 1116998270033264704))) (node (node (node (lf 1155211) (lf 1026916382216585262) (lf 1155211) (lf 1155211)) (node (lf 103916399665325) (lf 140752253354076) (lf 103916399665325) (lf 103916399665325)) (lf 66527500738601) (lf 3342673)) (node (node (lf 33537051025421) (lf 9371972895929856196636) (lf 33537051025421) (lf 33537051025421)) (node (lf 7822338331541218279556) (lf 8781713150650979549278) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1056817) (lf 126453502009446)) (node (node (lf 1342130966160048162) (lf 9372081013107238862932) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 16443482325) (lf 141304224768221) (lf 878300894926897196)) (node (node (lf 1387172460931514421) (lf 8707854071681992327180) (lf 1387172460931514421) (lf 1387172460931514421)) (lf 140202699612375) (lf 3318163) (lf 1026937272601968724)))) (node (node (node (node (lf 1597575) (lf 1144037463741677664) (lf 1597575) (lf 1597575)) (node (lf 4362543145) (lf 129752707727386) (lf 4362543145) (lf 4362543145)) (lf 15504023779) (lf 3375401)) (node (node (lf 11812348040) (lf 7822176177757792567324) (lf 11812348040) (lf 11812348040)) (node (lf 4228341807) (lf 140750105870396) (lf 4228341807) (lf 4228341807)) (lf 893035) (lf 3252619)) (node (node (lf 104464276209814) (lf 9297996775047603634216) (lf 104464276209814) (lf 104464276209814)) (lf 1044945627757707400) (lf 8389566517) (lf 1035935126880305176)) (node (node (lf 129754184654988) (lf 108860778528776) (lf 129754184654988) (lf 129754184654988)) (lf 8120868889) (lf 9445872510601273245884) (lf 878307492533633076))) (node (node (node (lf 1105927) (lf 756690508969213980) (lf 1105927) (lf 1105927)) (node (lf 1531963) (lf 108863462883376) (lf 1531963) (lf 1531963)) (lf 1099008067021611234) (lf 3391803)) (node (node (lf 954862087250788484) (lf 7822203199355556839452) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1581121) (lf 130857722298476) (lf 1581121) (lf 1581121)) (lf 1135037413930598572) (lf 3383707)) (node (node (lf 15503515811) (lf 7822257251347178405932) (lf 15503515811) (lf 15503515811)) (lf 1925315) (lf 141303956283625) (lf 1134992877333479452)) (node (node (lf 130854635823270) (lf 8707908112678497615880) (lf 130854635823270) (lf 130854635823270)) (lf 1810525) (lf 70927023841401) (lf 1035935129162006586))) (node (node (node (lf 92919001325701) (lf 864783497096069160) (lf 92919001325701) (lf 92919001325701)) (node (lf 35738221977645) (lf 130855037943876) (lf 35738221977645) (lf 35738221977645)) (lf 1071984270166999238) (lf 3211591)) (node (node (lf 32437673631771) (lf 1026930676673052700) (lf 32437673631771) (lf 32437673631771)) (node (lf 1153027620096901296) (lf 8781695121958818873412) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 8657952877) (lf 107214464483380)) (node (node (lf 101716705222793) (lf 9371900854828492554298) (lf 101716705222793) (lf 101716705222793)) (lf 14430150867) (lf 17114816699) (lf 109964250382376)) (node (node (lf 97318524493969) (lf 103363488743436) (lf 97318524493969) (lf 97318524493969)) (lf 9298167940976811278492) (lf 141304358969537) (lf 116561655914580))) (node (node (node (lf 147337511018500) (lf 1008922874427998292) (lf 147337511018500) (lf 147337511018500)) (node (lf 106115557138589) (lf 129757942218856) (lf 106115557138589) (lf 106115557138589)) (lf 128108608659625) (lf 3162463)) (node (node (lf 10537361549) (lf 9372062967922403770396) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 9445804952201567518828) (lf 1630279) (lf 1630279)) (lf 1007715) (lf 138548129915004)) (node (node (lf 4094042157) (lf 76974940848136) (lf 4094042157) (lf 4094042157)) (lf 6376054855) (lf 139105067049149) (lf 954857688331354156)) (node (node (lf 516153) (lf 8707908114877520871436) (lf 516153) (lf 516153)) (lf 9371954918371161194654) (lf 3211529) (lf 1117009268907638868))))) (node (node (node (node (node (lf 155655) (lf 1026938372113596502) (lf 155655) (lf 155655)) (node (lf 1515687) (lf 96767358402586) (lf 1515687) (lf 1515687)) (lf 6510338141) (lf 3244301)) (node (node (lf 7526974222789667537028) (lf 1135030261064368224) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915996946589) (lf 103365904662576) (lf 103915996946589) (lf 103915996946589)) (lf 136904835899561) (lf 3359079)) (node (node (lf 121508719730843) (lf 9150539910550412492830) (lf 121508719730843) (lf 121508719730843)) (lf 8486466157489772093634) (lf 2056419) (lf 878294296514854936)) (node (node (lf 7315234829) (lf 84671522357256) (lf 7315234829) (lf 7315234829)) (lf 118211594469526) (lf 141304224653501) (lf 1116987274916986924))) (node (node (node (lf 1597603) (lf 1135032459752079460) (lf 1597603) (lf 1597603)) (node (lf 8120639513) (lf 1441840) (lf 8120639513) (lf 8120639513)) (lf 59930430971973) (lf 3195179)) (node (node (lf 10537345171) (lf 9371702679952213475356) (lf 10537345171) (lf 10537345171)) (node (lf 8523341855) (lf 130855037943876) (lf 8523341855) (lf 8523341855)) (lf 16040943843) (lf 3473785)) (node (node (lf 15235080355) (lf 1135017068535447592) (lf 15235080355) (lf 15235080355)) (lf 181426532859970) (lf 16712114389) (lf 878294296783290396)) (node (node (lf 7449485359) (lf 7231916385199915925512) (lf 7449485359) (lf 7449485359)) (lf 6376087579) (lf 141304358985967) (lf 1026919680415924276))) (node (node (node (lf 11208302727) (lf 954848892573876252) (lf 11208302727) (lf 11208302727)) (node (lf 137451571470490) (lf 130853695766576) (lf 137451571470490) (lf 137451571470490)) (lf 1892455) (lf 3375425)) (node (node (lf 5838725143) (lf 9297942725255005323292) (lf 5838725143) (lf 5838725143)) (node (lf 11806492703664571351088) (lf 8707854091473201627184) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 8523735143) (lf 136348770959427)) (node (node (lf 1384489) (lf 9371900847131911159852) (lf 1384489) (lf 1384489)) (lf 14832738501) (lf 136905574121656) (lf 878300893987373086)) (node (node (lf 3288719401) (lf 1146892) (lf 3288719401) (lf 3288719401)) (lf 68725718556701) (lf 8658083905) (lf 954870336271843392))) (node (node (node (lf 110512261243017) (lf 954857688666898476) (lf 110512261243017) (lf 110512261243017)) (node (lf 68723570810925) (lf 129755660517446) (lf 68723570810925) (lf 68723570810925)) (lf 7047274597) (lf 3293515)) (node (node (lf 10404369013426501148690) (lf 9298113862040845713436) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1728707) (lf 8707863122861712195676) (lf 1728707) (lf 1728707)) (lf 8657952817) (lf 116561319952468)) (node (node (lf 1044936280432255142) (lf 1135030264822464608) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 6241820741) (lf 68726792364093) (lf 1026927928699289640)) (node (node (lf 106114751733905) (lf 129751768203276) (lf 106114751733905) (lf 106114751733905)) (lf 53332690001951) (lf 141303956119745) (lf 126457260564582)))) (node (node (node (node (lf 548883) (lf 1135024766928781398) (lf 548883) (lf 548883)) (node (lf 1368215) (lf 127553684439066) (lf 1368215) (lf 1368215)) (lf 1056865) (lf 3211535)) (node (node (lf 18119770118) (lf 8264852999531353325596) (lf 18119770118) (lf 18119770118)) (node (lf 7084401006900703232156) (lf 122057602613296) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1117020816129425576) (lf 3285391)) (node (node (lf 121508719730829) (lf 900814494748737576) (lf 121508719730829) (lf 121508719730829)) (lf 128106595147973) (lf 2007157) (lf 878307490654584856)) (node (node (lf 59927477723149) (lf 127552476479496) (lf 59927477723149) (lf 59927477723149)) (lf 8120885333) (lf 139104664395965) (lf 878300895061114926))) (node (node (node (lf 4630618117) (lf 1117019164512288870) (lf 4630618117) (lf 4630618117)) (node (lf 16711622837) (lf 1802332) (lf 16711622837) (lf 16711622837)) (lf 128108474425541) (lf 3391797)) (node (node (lf 14295474329) (lf 7822194192156302082076) (lf 14295474329) (lf 14295474329)) (node (lf 17114341567) (lf 140750776959046) (lf 17114341567) (lf 17114341567)) (lf 7315693613) (lf 3375485)) (node (node (lf 6912548903) (lf 9371900844932887904296) (lf 6912548903) (lf 6912548903)) (lf 1925325) (lf 16980549813) (lf 954848892238331932)) (node (node (lf 131403519221927) (lf 8781442887394336833544) (lf 131403519221927) (lf 131403519221927)) (lf 14832853147) (lf 141304358887615) (lf 1135014320561684532))) (node (node (node (lf 1122313) (lf 1035913685866692636) (lf 1122313) (lf 1122313)) (node (lf 35738222026797) (lf 129754989428796) (lf 35738222026797) (lf 35738222026797)) (lf 128108608643271) (lf 3522881)) (node (node (lf 7895918115861830975622) (lf 8412553052910864777244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 141300197728433) (lf 8781695110963702595632) (lf 141300197728433) (lf 141300197728433)) (lf 140203773452463) (lf 107212853870620)) (node (node (lf 10920940892388331929608) (lf 9150539919346505515054) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14832738445) (lf 8389615675) (lf 1135014319085289502)) (node (node (lf 4362477613) (lf 120955675049996) (lf 4362477613) (lf 4362477613)) (lf 139103322218709) (lf 8658034785) (lf 1026926277485690944))) (node (node (node (lf 7379454317793297612932) (lf 1116987275252531244) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106115557187757) (lf 127558113624156) (lf 106115557187757) (lf 106115557187757)) (lf 7047274537) (lf 3244369)) (node (node (lf 8043618171440365453450) (lf 9371954881531346681884) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459212463387459588) (lf 8781713149551467921500) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 892977) (lf 123158389719136)) (node (node (lf 1044936280432255112) (lf 9150621005030519259220) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 14295916741) (lf 114852675792889672121417788) (lf 1144021519011135528)) (node (node (lf 864788446912512144) (lf 8707655913298387664908) (lf 864788446912512144) (lf 864788446912512144)) (lf 140202833862871) (lf 1157564758855778496) (lf 963886881576763476)))) (node (node (node (node (lf 1204357) (lf 1117015865977405536) (lf 1204357) (lf 1204357)) (node (lf 3825639465) (lf 107762474844186) (lf 3825639465) (lf 3825639465)) (lf 17181712604) (lf 3195163)) (node (node (lf 9731932296) (lf 6420223628153316507676) (lf 9731932296) (lf 9731932296)) (node (lf 4362592303) (lf 108864268189756) (lf 4362592303) (lf 4362592303)) (lf 1117020815994978472) (lf 3482023)) (node (node (lf 6375596059) (lf 9297969753449839362088) (lf 6375596059) (lf 6375596059)) (lf 127556839325892) (lf 8121131061) (lf 1008913529116033048)) (node (node (lf 130304812884109) (lf 96766150443016) (lf 130304812884109) (lf 130304812884109)) (lf 8120885273) (lf 9445872513900345000124) (lf 1116999921649516590))) (node (node (node (lf 1155205) (lf 1144050657881211000) (lf 1155205) (lf 1155205)) (node (lf 12416524441) (lf 1949806) (lf 12416524441) (lf 12416524441)) (lf 134705812644037) (lf 3359031)) (node (node (lf 810733705035399300) (lf 9297933718055750565916) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12819226783) (lf 129757271130206) (lf 12819226783) (lf 12819226783)) (lf 139104127639781) (lf 3473789)) (node (node (lf 11342766215) (lf 9298194933431208296488) (lf 11342766215) (lf 11342766215)) (lf 1925327) (lf 2039929) (lf 1026906486276390940)) (node (node (lf 130853696299174) (lf 8560280116893024223240) (lf 130853696299174) (lf 130853696299174)) (lf 14698569883) (lf 1153061709118423230) (lf 963877535123947578))) (node (node (node (lf 92919001325703) (lf 774706006990356510) (lf 92919001325703) (lf 92919001325703)) (node (lf 68723570860085) (lf 122058944790596) (lf 68723570860085) (lf 68723570860085)) (lf 128108608413863) (lf 3227973)) (node (node (lf 12416393353) (lf 900825489059872796) (lf 12416393353) (lf 12416393353)) (node (lf 1153027620231151800) (lf 8707908141265799938108) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1144045712696787118) (lf 94567664803884)) (node (node (lf 97318121824393) (lf 1135017069743407162) (lf 97318121824393) (lf 97318121824393)) (lf 16040845519) (lf 16980599003) (lf 878300894658461736)) (node (node (lf 106114751783085) (lf 130851279847436) (lf 106114751783085) (lf 106114751783085)) (lf 9298167940976811344076) (lf 141304359002337) (lf 1116999922857476160))) (node (node (node (lf 1269899) (lf 1135002773273673774) (lf 1269899) (lf 1269899)) (node (lf 103916399599773) (lf 127558247841886) (lf 103916399599773) (lf 103916399599773)) (lf 8121032745) (lf 3178845)) (node (node (lf 51129237069837) (lf 9150620974244193681436) (lf 51129237069837) (lf 51129237069837)) (node (lf 8412634141899923931268) (lf 9445804944504986124382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13577380159482921549872) (lf 126456924602470)) (node (node (lf 1342130966965370924) (lf 9150621013826612281444) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 16443416773) (lf 141304224768189) (lf 878304193461829676)) (node (node (lf 169332575764533) (lf 8781641047976964751372) (lf 169332575764533) (lf 169332575764533)) (lf 140202699579551) (lf 3547567) (lf 1026937276360065108)))) (node (node (node (node (lf 1204363) (lf 1035953267949748324) (lf 1204363) (lf 1204363)) (node (lf 4362543129) (lf 130852219371546) (lf 4362543129) (lf 4362543129)) (lf 15369789603) (lf 3408169)) (node (node (lf 96766755176584) (lf 8412471988117571960860) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228341791) (lf 108864805060676) (lf 4228341791) (lf 4228341791)) (lf 909419) (lf 3375481)) (node (node (lf 122056462254230) (lf 963880282695057448) (lf 122056462254230) (lf 122056462254230)) (lf 127556839309448) (lf 7852564565) (lf 1116999920173121560)) (node (node (lf 1062952877965025420) (lf 120955406614536) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 8120967193) (lf 2089087) (lf 109964250480692))) (node (node (node (lf 73735) (lf 774704907478728732) (lf 73735) (lf 73735)) (node (lf 4094124059) (lf 120958090969136) (lf 4094124059) (lf 4094124059)) (lf 1062977070778040516) (lf 3440955)) (node (node (lf 954862087519223940) (lf 7895990175650529263644) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 96718788228421268288241712) (lf 140753327095916) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1067481769849749676) (lf 3408255)) (node (node (lf 11745419399) (lf 9297996777246626889772) (lf 11745419399) (lf 11745419399)) (lf 1925339) (lf 141303956185273) (lf 1135014318951071772)) (node (node (lf 1450033) (lf 8781713103371979554824) (lf 1450033) (lf 1450033)) (lf 53332555817045) (lf 8658083965) (lf 1116999922454822970))) (node (node (node (lf 110511187370117) (lf 109962438246440) (lf 110511187370117) (lf 110511187370117)) (node (lf 35738221977629) (lf 140750642741316) (lf 35738221977629) (lf 35738221977629)) (lf 1071984270166999206) (lf 3227975)) (node (node (lf 50031738724379) (lf 1117002669220626460) (lf 50031738724379) (lf 50031738724379)) (node (lf 565315) (lf 9445777908613570691140) (lf 565315) (lf 565315)) (lf 909421) (lf 107214867136570)) (node (node (lf 128105521225897) (lf 9298194943326812946490) (lf 128105521225897) (lf 128105521225897)) (lf 14698602707) (lf 9372081034554964132026) (lf 954870334661230632)) (node (node (lf 106114751783057) (lf 107761535320076) (lf 106114751783057) (lf 106114751783057)) (lf 9298154428528259072156) (lf 141304358772929) (lf 117661167542358))) (node (node (node (lf 147337511141389) (lf 1035944472192270420) (lf 147337511141389) (lf 147337511141389)) (node (lf 139101174472885) (lf 130857453863016) (lf 139101174472885) (lf 139101174472885)) (lf 136904835915977) (lf 3318163)) (node (node (lf 12684861595) (lf 9372080982320913285148) (lf 12684861595) (lf 12684861595)) (lf 1468220762288046086) (lf 1666398940121808978) (lf 138551552508028)) (node (node (lf 3288702989) (lf 8190984947447971807240) (lf 3288702989) (lf 3288702989)) (lf 122609976631495) (lf 141304224719085) (lf 954870334929666092)) (node (node (lf 466983) (lf 8781695091172493295628) (lf 466983) (lf 466983)) (lf 9371954918371161129118) (lf 3227913) (lf 1135023663659057236))))))
set_option maxRecDepth 524288 in
private def p19887 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad615a855d0b712d462198b5097eb0ca419b84be97e7128425f4bf185de196c3294bef862201240354bed8b5a0fe25f5c19b01150c1e2298306963f0d5c58f4b91834a2e44307808e9723189c24e81a51722198a5f4c0b90a662f9e11681fa8c5718ac3344be5869600e40434be388e6014a5f0c36f0a19190632086c497bf00d4024831100d92f7601f805097b708f40bc4bd9814603b25ebc02b00f52f561a3803b06e60bea5e9c37d0d592f461878600902b0d5440a4b91802205d25c5c03f01192e1e1aa8308960300fc0d6808e8d6700fc04740e18aba0ad41224007822e0384003808c8d63114c185415d82ae057410846ad80860bfa355c08f001205d2352c1a5162d1a7601f869b834a023a2f9c2df0be51a660198b8685df0b7c17742ed85be0bb2178c2df05e10c06170830085ff0b8417f4697852a2c02328c355171519161ab8b908c83194432044ff8d4a13fa315c6450c55184e32286128cc71ab433146858d2e1a12341c6b30d3119fe35986b08cfb1acc341463d8d6618f2321c67f0c85197e34e865e8cc31aac33046658d5619f227fc69b09fd0c9e33283268cc7198c19346678cce0c9a330c661064d2f3e01a82f6880301d42004b81854a2e02075c07701d503be03b80ee81e301dc078430d85ca0c32183c2e5060d03b603b80ec86c30b9c1b0408b80ea022a042c07501090bd617182f486130b94184442385d2108a17dc2e305f50be617182f885ef0b8c17b408980ea0222043c075010d2c962438b24961b0b8c5864bcd86aa0d125dfc3ad177d2f2e194833507b12f1e21784370a192e1602182e10bfa183c32e805100a6023404782ff018a0a8c0968b84808b01145e34bc9830e01f25e3c04704212e16347805104462c62300c2e3170901ce322860080e301c40098072978b14ac2ca4bc380821a3a5e0c52b0b352efe1d5850c8c730034072416382c60842101c2030ca218e230bc6ad0c2d2ef624b8495083a118a525c9cb1413292c07b8a08977717f4302c6ad0c092ee61738344976f156c2db4a0d855a2edc09249c3941a03ec07c89c2941b273c07a8a0c976f08241694bb58a1a129c17483448d171a943454bb386ba143234cc69909fd2ec601b80fd014602fa5d7c00302f12eb61718315170917ce01784270be52eae33c866c975308341694b2980ea2ca25d3c37106d6129a5d1c2e317452e961b983d6974700ec17d4ba1826a06d2071c6ad0c2e038a5cfc2430abd129e25484a70a192e7611482d2973716b426b4b998ab209125cbc2e90a192e5611982d28c17191430546798d5a19e25c8c3a90b5a2e425c9c3a9172310441ff459d80ee028c2ce4b8f805601f240ac45309a91a3e01580528c33205405c45838d1e1862071c23f01c515de2bb85830a192e362058a6c9717114c187830a95d3103c204840b15d12e2600f801706a2022a5c3c16301ae01ba5c2c03b068e0dcc17a4b83825e2bfa346c67f0d1910061a5808a87fb100419a83fc8c6f0ad431b427584ea07ea5c0c54d0b7e132c2d04b7f80a2183630686ab0bf52df601f8b7b80fa181435685fd00a119a6334832696f30b7c017835905de2dde32a866c96eb00bc5b9c07d16e30d645b7c60b0c8a19d25b6c22f016d2dae159824285ab0abc16a45ff8d3a17fa5a7c1b30282134235dcb4f0d752cf659e81f496d308ec58e409580c6025206ec0dd04812d9e104820502392d9632386bd8d7a1aea070c3a7022e038232ac6ad0ca92d7616f802f16ba01ea593c48b164d2d8e0668b6186ba0e1a5afc2df00fa2d761778b5b8c16191432c4b598cbe1a743084b5780ea026a327c64f0ca21ae2318c6a50c6118ee35e863a96ab01dc03a89d1022e270a5a9c13908c12d46216850c969704d40d947d5857213523e5c7d50ba2173c3e54b19829a080c58c861c8c6b0ad45a545f78bee18d25a7c6bd0d3d2d365a281528c471a5c3114b4b80ee15741244b498c961a8e35286a2968f14ac2cb4b458c461a5c35341238c5e1a8208fc11f041a048a5a1c5f70c9d2d0615782da8a8714a41178542967f10742304b3d8c9218be359862e8c6f15742db45f98bf218dc1014b3b8c96188635286208d0f1af434346958d2e1a5259cc5530a19205613e80bc8fab1f542e98814966f15742864b359522061c4ed41b98aa616d20dbc1b7041606e22cec3af01d916662ce85010b31091e2ac82469667032c598c35d07092c962928b24888b0b1421fc2031632191a16ec43f0a06111216cc2dd040a0b62597c5df165b0abc2db416d846e05b2595c075006e021a168c2d1059a084232bc69d0cad2ca61a780370216021a2a4c2350a912c3601c8b0c86170b941854b27847215220b7c5010a120de20b4c169040e05ba592c2390a8d2c8e11d8548964308ec2a3467b8a4a1502312c6ab0c4917ce03e86070be6195c17846298d1e19ea2fac5f50c51189e356862696272c4c3134b1f876a0d1258ec5230a892c6e11b81668cb71aac32d4b198d7a18da58bc043011d2c56355860c8c2b1aac30a4b138d5a183a055c3c10a3615b2053c0a7015600a2588c35709b12c3e09c8210961b0d2c17b4b0b84660362267c4cf16130504231493588ce11cc49a4b078272117a582c13909060c0c2304b0388ce106c215415f81960e120acc15f02b20842580c215049a0afa57fc41b0891) (ReplayFast.packedGroup 6 0x9445254d1f86860cc425f86f100ea079404d4719873e1c6268ec64f0ad5346e28b81f49a3308a468bc52f03f534562f182351639344e38c839d0fe934461e984169a1f01d44e38d0b0f0534360b887829397272c0c38a4e9a17061c51a4d098a5e165267cc4cb0b8e15446544c9780ee33e231cc54d0b45189603b8279048d185635e85a0864b2d9464b41778c4a18540bb8173064a18e2683c56d1a0b19fc3504d038aa2168a3e5c5bb01821f2a680c425184533fe2948546858b0874162814c8a8f08bc2a34819845e14a40fd47f18b6e134239ec73d10320f1c3f84cfd86860cc467dc587098133e6158824299ef1644260400b8016023a39ec73d07860f143ff473d8e5e0f0439e4cf585ca0b9c66c46ed8dde1bb401442d5846a177416a4caf820a022a34ec66b162a1a722c7c58f0a19329e1ee83d9068a163c2be836d172d321e07e8b2a894f143425382e919212eae24f8ca68c37012403643238cd62c54628432197560f320bcc33d0051003e190800f0646039411f861b0bea05e2072c23f01f20392606c32d190d080e14f82028ccf12841a68c91176e0d122c1c043162a196c606808e864f12740c2823f064e199c2c185f501ca00346574cf3805a0bba678c40f06b132ee32d8b1500861ab4046837b197533be1cd8cd099db01041804ceb8b0e12f25e1c3a908222f0a674c02b00a1339e1a582f499cb001c3014ce381260c62670c03905f5337e041819e96df0d640bd8b6e8ce319c41ac4bcd85ca2f3266ec03f17161834668430786aa0c1a66dc23305ad3366065838699af083410280d8982300c40434051807e30440284b7b807e00ac5bd4cd598a6048c0fb4cd3868e0bea667c1e505b131a61a3803505f527be08b8b8a8b270f3c296859292db0d3c087808a924b0e1c6348384924725b4492846d124527b62048358831727b4667818a93db27bc0c3818513d927be66389ee99a300b40284b7f807e2dfc04745898b120f6a667c18d198d001e30a8b15000d33362168bbe984700bc6114ccb88b20c32664c18f150d331e54881891535062e0c589e6998b153464d856d0cfe1afa0e2c297038a04b42ab418b831a062c4ee4c538a2e314a661c6a30d25330631d86ae92db11dc237896c96bf00bc5af4cbf807e014a025c04b061532f623f854692432484239847712d524864928471124132ee08983fa997319b465a4cb78c0e181432b866d05de0d641b1840507b50f86021830087b70f6c19683e0996b102c1ac44c38062130a659c351165532c6000808c995f12740bc4cad80820bfa655c40b06ce0d645bb82ee989300bc03d4557843a155a261c351189112f625e832f09852cee2a983ef165d04ee014813b0421155e0a982c596760b122aac5550aae0d12654c2a50b41329e0d38176994b0c4c02486b099470b8c1a383449943154c2eb8592993f15441204c9d8a360f1c2b64c9b8a9a168264cc26103e90b062e0829b0581325e14c82c0992b12842604c938aa616da648c3a906ae0d12647c613162d2c462d68b1089b70cd426d4c8d8c7a187a24cc4990ac21302645c361181d30b62508c2d0689320e3118632989b31345ec442b829a320c2154c89877e0bba643c33f097d32165818c838cfa187a640c33f07b131fe29d8b49057d31f62088bda98f700dc085808a98f3184c1ac4be186ee2f825f6c039032a10d45f64c7781fa2f62608cc1106b12fb604582fb07aa130a5edc35717d92ebe3138605093a061c331807d0742000c5ed80ee81bf189c302849d030e198c03f807d01be2eba63ac43517e531c63028c7118e719b41ac4371894a128c1b8836b0a1931c602086030c0e196c2ff8051072a0bfa33acc7106b1184e309867498e319ac58a8b8a982301cc33a4bc38b0a0f5a2fec02b182217f232fc65f0cdd17f602085fd0cba2f0a637c04100f6180c303865b0bfe2f0a5b7cb6f00f931b61d286628c5b2c543164c6b88ae0842634c3530615319e58a8c5698cb0ed40924c638942135a630c6130cd12ec601c8bb098bf14cc0fd4c5d883a143262dc3b30762310a62cc41f027604a262bc04301192fa60a381ec9763028c5f48bb098ab12743314c1b862a306a0bac49d02e9314e10d853a98a306b458b4c4f857a07ba626c2b301dd312e33f856a9893024c623c195011131161dc83b7188710c421c850c98830e3417f4c3f827a10840944c3d8622180261dc0cd0711058e0ad81629873040461bc0a301dd30d6052837f06c130ce60783449863035c0224c2f894e2c7a60fc2e5183d30b61748bfe98570d342c5837507bd30a62508b1f80ee2c7a613c2b31731309611680d89847304c03d46b186aa1ac2610c0370115307e2508bcc983b161458e40c18a52030260dc349086a2f3a60cc1170121305e05b85350171305603e8c1396b60bc2608c60500f9303e25284a30a19303618081a3088e1352605c561079130261be82fe980f2efc28684a50689301621a8bd498070b8c1a4834497870c042378bc296b3128440a40c1845e151205dc30116b22c5a00bc0c1002e02ea5ddcb8f17761a3a25bc17f00f90bce1a4843108720bcc5df83df096e0d12600c3b70a192ffe1a684bb1773162c2bc8bbf177214325fec2b117312fee08b808c97df00d45f74bf9869a2fde2c284ba8d57182430185f5162a1aaa2dcc6030101)) (q (ReplayFast.packedGroup 6 0x204304864302ee08fc0d18c4f04d530562128c149aa7061c5c7423d847a03aa358c35508a61ac40258d4f02b1350e0d686ab8d5601f22fac07d0c12180c2fa8b151a86023a30dc3130c3535462dc852b092d1ac61aa84530d621254025804d0a7e08446a7c1b10b5e134a2dcc497092a10742214177847e03d40bb85b896b700bc1eb83dd06c603cc5ad4cf7820233da6a6c40916e9352e07a8a4e8b1304342c44273855209cc5cc4d498a56110a6a3c6bb0b41351611482109a8700240ba4bab847e2eaa6a0c387080534fe1d182df18aa34f633687ce9a77159c07c83cc9a730e9c62a4d37826a059a69ac53106f134ce0d184d2894f15d42c084a6902719b432a8cf30cde17fc335865b195a0e444094d31805a32aa697c19b179d34ae229830c9a5316cc2af4d27869e042c1ef4c3781fa30da691c4e913d11a0e341868908d5348632a8cf28d032c0c57f86870d01346626f8a469a270ab414082d29a1f13a45414d0d82120212050c03301aa028405c4d0381fe03ba67ec3a501f20c9a67cc4eb09be2b3a635c36714dd0ac6189869918d60c2a0dac2b1036932be1a78cae99ef0ebc1ef4c3981fa1bc2415c34f105528261d78c38938701e44e18a0889b31364088431b85ca0c6c3714ce7865a0cfc2604b5b81022d6c1774ce183262afa65cc34d0b2232e457e4ccb862e01b2603c34d180d33261a684bb067e0f5a19bc329066d19861d1849f0cc132f651780f7140930061dc8c0099730cfc1ee4ca18a02141c2204c9f819a08422e0c52b08810b062e082c0850f07441434c6f805631ba5d8cbb1169d048e10d812281cb0e94072473d81e61cf2008c5c91a55003e008800e831b06346644bed86a22fb2403c351100d31fe1568cda8b27119c2c94c7b8542340a604c19319f92ff61aa8cca97d3149c65e4b838542327a235c46b17052f3e1a78c7a979b09fc68c4b978bc22da25abc03919cd2d3e1a58ce0866f0cdc2604afd8b220d340c984c0957f164425e4a4b869a33da415c3af1799209e18984630182123a083c591020d1f563ea84d09047107423e8b06880300e4200459d8202167240fc311179d204e0208cd0820f0ebc08383de900f065c044423b847615123fac043188112de01784b68d1f00bc655460d8c1a1a3a3f1c0a900511f3e20383588f730b9c5cb45418a4e15023d3c1a317d11e4e1f985b68ce301046044629879618a433847838c0a32e23b2c03506220bd239bc6530cb22c54039808f038e014a26cc0a301e109e613c8bfc89a7136419b84d28247346c0918c528e330d4404546f1814603aa362c441069210f2160c54d1a3a0b02326c54f0ad918d628c854f095a15aa318c07700ea18964e18a4a8b2704c42648afe8a8f144c23a828f844a14ea123c343067206e65a781b68157091c0dc878301560d0c19884bf0a8d091e0dc8343066212fc1238823015617442e485cf0b861f3c413881310562cec2a988070b260e3c3fa424783721e0c05583430662030425f8247104e345429187cf0a8e171c2e9882b102618d42a98ca10b2a0f4c147454780ea2afc0c389ea848f0cc41a181b9097e091c3c180ab0de20ce425885470c4a1d940f381dd09021f3c3c9881f09aa17342648afc8c4b151c23281b90f0612c405580c10f4e14741338331068612fc12381bf0de2085c0fa8abf0c66173431187cf029a077c09687928a8f06e43c184b106620d0c25f80ab0a921f3c2e68abe837306e4123cb570de106e605586f103ca1f3c12388270c4a1ee40dc824d04a21e9c39b80c1015a02d4689882283731bc40f287cf03b21e4c0f18765043a06fc2a381b9104611dc2e88631095634820dcc547048e209c37881e50f9e078c3b2821d03b21e4c0df80ab00ea148c2a08465034212ac31885c7037220aa318c297057e19340d6869509ed151e12388270de207943e781d90f260a5c0f18765037e02ac00a801f05120a343d3828710462da405b4287843a11dc28b85d118fd06e605583430672148c58e8541040a06e426a847f0fc5091e37881e50f9e07643c9829703c61d9410e81bf0156173412382bf0c9618c43518d2b10460304697424786860cc42b084bb04963482055c6f100ea16ec12380ab0f7218d441582870c4a209c69481e503b21f3c3c9829b17021b145a18d23049606820c5c4e10ad502ae05587cf048e1bc403a818b03ca06720c5c0ab0f9e091c378807503160b3c04d418b8f0601d40c58d0d03be1e4a055c0ab050f091c68740ab8de2091c143871919f2192c31886a31a4e209c2a786490cfe16ec69481bf03c607643b28793043a04b469588230bb6204c05587f50a4e34b423285471a5f34943d34d2d8c420532695c51108ee14ea694c0750339349e2dd80750baa208c69082890f4e314c23b876503c60672690c0750341347e096814c8e33094c1268251104e1e9c39b85d70baa02b44098719104533e614a85bb00ea348c0ce4287852a16ec3788075105633e435f86c50c5e2d0c143873704a2348c04d4287852a091c2dd86f100ea347c4098d21104e094c691819f050e1e9c10a8d258a3a07d2691c1bf03c60afc10e87649a430a341e98d209a3f0af41238075080a17b414681a099f3154414a8cf90b421e4c26281d9036d091e03b8343066212ec2c382470f72161468f87cf1a4301dc03a81110e6e) (ReplayFast.packedGroup 6 0xb0a3aac2bf1692314a3a8c751039a070c3aa47518ea2071c3b84035806a0c44024806e8297052c5194cf989de33e2415c07710552ec607e8bb0989b028c6264c35876230d2008c2250021331e0668cc6994f043465342f385c60bca5c8c18117211fd632d87f499df044c63b469d808616b41ab80bb89ae13440d1844701751846016869d06b200fc34d860f0c2219542ff8cef05dd0ac602482b09a0703f40424ac1885a2b02618c0391861323622c8c8c8d630c3c3584d018ca2004c6184cf78faa06ca5dbc4d10faa2eda678c03b18612cc633d85411745012e0258b30998f0fc459842b790e212b4435418d831a331a0ddc2b70375074e0d281d30d352f4e20483590cbe2f4a675cb4f080212e41ef4c0b969e12ec1b18c0a99c3065c4b64c21832e3082666c40b06460d62638c02b0c0a01ea62ec3b107660cfc1ab85ad192a12fc268857f18b92e9e5d38c7099930aac0d94cb9821a0f725e1c34d178532de09e842108c12ba611a85250bce1512442c1f519060542341c41b0d050cde19b84d691072ba44418885071e21f2646c4a308452d8e1d48bdb16c61912638c2e3068e3242635c1cb057d319e1a68585192901ee07b807a98cb149c2a2485d90ba072442d4bc9855e0aa42af4baf8c0a061c5e4807f000a03cc5d740df8c0a2f2400280de988f068c3594b9b86ae2e6a309c6130d353106250834d192130c61a48435061e0bda616c05d00ae00a203ec02f184601f40798cb68c5b0d2421a84ba83a718b40e94c2b87520f7a60ec1c90db52fd6084840097c706b424f81830d552dde1a68c1e96e32dc45eb4b6986b2319c3354ad78106026a560c433180d2a1616885ee94d714cc286499189be2642527ccab14e1288e27189b69307137c4c14a0b89c626024cac4331999263619a83de8afb00dc2be48d78b0a332245dc4251991209e638807c8f97161425e469986a2311a303c0a31a0517ce112814c8b6f288c11f8ad68b1f138c26f8a7c8713032c1c4458783062a522bec1911a19115e26084bd09461102135c02f0caa09aa227c4e309e22b0213bc57d0b1d07c607880ed04e209dc0f8444d991a054a207c60f0c2219542ff8be305e10c4e6a58a108613319407742b3949e03ec538426b85e2109425e40d583062662052c34d097a339c2f983dc810300bc2c380d5010230540528c6b16bd02965af836316ea10146648585005e01f4302866d19e22a02040c40f01aa161c0178081182a0292053c81901790296052802f04d632ac53040a582c200cc17283130092186c248849700de113c22b80a5056601dc05342b3805e01f4302866d06b2013c03c89c30222226c45681e503b2235c45d85d30389029e01980a3025200a2052c19318562da425e40818b0e00bc60a80d5081e05841a68587014e02941598ce10d32128425d856104d600bc52480811415035e25e84bf17e607c40f684a31a2a2c2424740a58b0e035420780a7069a058401983bf005e01f45af860306c6196c05281e503b20c2406b80630922125c2238c1d07c212ec25085b686132d7c017807d0c0e195c178851f0c06196c58a83630d321314184844d162e0f840988680889b35345314309869a128425d858507520d5c26a8c2d088e113400f802307c20c2405e83d30f9629aa34cc26b0b6f2a1453440a599c20d340b084bd17ea12fc5f98343067a128c0528491092e2c2468a81ea814b16142c5803300c6301c05280bd1a2e081c41340a7869a058401982e506260124248849700de1a64227845716be04a41b18c1d199212ec2db8343014d16de6188b9716ed103e2c3840f16be16dc4c6440f81aa161c0178c1516ea2d7c2028363199216145ba85b7081e2652159c34d141216741598ce1048a2e6425284ba9863005c40c80c11857064c6754b7789762afe19f83de861302e400f80a517fe301c19f8c2a81ab161c55f80d5077e29f2135c02f04d5035606a8308950b127c67b430996be0efc1b38a7081ab2d7c0b08033077e00bc03e86030c0e35345ba865b0cae29e4202840f071a0bc454286ad084a299c189804906a60c2c24b806f0d320c2422784570a7a03546aa4abf8b0e16dc1df89a28b6f00bc2db4a6587360d622c3c1830b0d1e9e231848e8be703cc6804587945205ec01785f50f4e308c03d84250c0a2afc25e866d0b0e17ca3d3c17b0bea00bc07987a7195628ba3d3cabf1972109420282f10cd32ddc1ac460b8ae61432304c03f197e1e9c04745f3947217cc51745f5877e28d22f9c40d06b1129e3358cf080e300cc0368c3100e10efe0c38609005e0b7c2f9807d16be137c301860b14fe127427685f50cb62a043348b7503460e8420283bf0fea29bc5328c4106aa16b41fc84d706fe0d0c19784a68423111c69941ef842206c40f78d57855e135a6aac21105a20dfc2d8850d0aea17b26a1c1a103d92f6640c848e836306bc0d84609830e1824017807d16be137c3018b75146e196c65287f5145903fe07f8bd899ef00bc6a141b1836208424c6c3671319313e47084ad11b9309e2ce8a09184e33da620cd4d14ed129e2538b5a96fb0b3c0604abb8bc20302321c2cf03d518264c4802f030e16de5be8b5f07362dd2213c427157514262298307009613443ea83850a1216da1e4c3a30791020607a808084d701f4021860316ea2d7c32d8c408103))) (q (q (ReplayFast.packedGroup 6 0xc4c44980f300ea08b40fd80b10a06022c042812906561ce639c8136912702ac255819a862703cc31282cd09c2135c1898c5f17f11386194898c86270c4c449889b14261384503489b81ea272427089d691272a1c2708a50910f29c454d80f91421220603a81ee90fb10245c6485390a60f0c1e3896690a7258c1e289649087210c05582d9111a20642f4473980aa02722dbc921092e24d2213c4ef15350b46079887d11010ade0558cc883df08b40fd81370a0604a20bbc18302ed0486156812083c30aac09f8d4481570adc11688e9045a07ec1688331065604dc1168c5f056e0ce405680ab0a5207bc2db81e1187e1ce20f7c22d01b208b416882b70a520cc4195813718be07bc0558067187e123c44d41ef85a20cb415b833106520914056822d06720cbc6018be5084e07bc05580d9062a06844994739891e28ca397c72f0e710b4611681fb0a0a02cc62f8ba3179a206405880ad10a607bc15b80ab110e0b4419c80d900ce016444d861b091e336443d813d0e66224c09b83430975226e52c808113a5221e63f822d03f614140598c5f17462f3440c80b1015a214c0f782b701560ce444d88df119e336c66b806711da186c66c8887082a30ac20b48ed95be02045004887910e0ff44fd808115b1237e1578cda919f1724476489b856e0ce440c80ad03de214239ac7bb11191cbe39783990e69214e59581e50162022a213c245015202b436641ef919e07bc0558853084e24d2429c1ef015623ba2dbc0b1010907be2db822d18be07ba189c31313a916de11685b683df2f640f782b710f60ce40f6430585c60c620f7c0f3048a226c19681ef015203ba0f7c89b065e0cac19481e103ca214c15b80ab045a237c49a8c5f03f62064281848f0f7630fc0f78137060a118a46fc89b069e0d340d0489b83ca03cc0598843119e2cac31283df0676079442188cf03c2214c07980ab016608b41ed83a901b230444778c5f1032105444d848e919f03cc12280a90d99226e3dd82d090a70d04198807700ea03cc059884307be1892421c22d1a2d1b3639286f0859b0cbc55f42b7815609141168be70a1e14bc2948533015a0b3450484270d9a0adc44d81e703c220fc421825910a5226e1de889b11be232c4708c4f002217242a78d050ad10ade4bb84bd15360be40f382b7095e2132366c8ef092e16de0b080d8884f2ca40f28bce859b2f9c299852901560b340f382f9892e28ca166cb07015a02a40588be70a6614a429780ab048a02cc11682f9059a289406c42f985f231fc66d86f1055e1b340f084971396065449a88db0b6e109c46746cd810a1b344224b07845a036451282cd082d272e39286f1139528960ae8070939723bc422497783ca21124b5c403082925a62a28d150bce0f6a477c9d3141e03d452648ed91f6170c47f48db91b6172c2df88ee91b723ec2e788ec91b3236447083c111b524d65268a0f01f229ba2dbca2509da16da499ca0f13a6293411f8183115518c6318872a926324c423b846d114124c6451846f11ed23ae2608ce719151c96156872491d3016406c48b187be105a457c3610abe1432446c2af1a8921ee15581411a891c96184811c8d9b0ab437886248673018c585431d884a11c4457416b913611d446f40ab845a317c40c80ab111e02cc5e6816b066202b41a083df03ce18c436640ab81662f340b58331015a0d041ef822d18be02ac1a1833903f6140c40c8465063a076c5878d57160d0c7605686310e7211d4392416b845a07ec281881918be119418e88b1045a07ec281881918be11940f3816b111a019c43d896b08da25a243dc46710f52236116816b00ae1184172888c9163223c23082e512420c14446cc3f026d0c7605880ad045a317c40c80a9048a2f3418e81330f76223a184c30901d51eee09e888c863b082c3dd8b0f02ba0b8c1728465063a1f9423387e68f77223c0a0833d065612ec44981e5011622bc23887bb0f0a20a412c89ca915f1dac239882491272cac6a14245845a0aa412281fa911f24c449a893312ed22360a1813690fb0f1c1e2887c8e671ccc398838f0e75221e443888d11d20fac477488d87d20f9c4754887911e22341f28892848b1404122484b9102212c1e088469103214c44083c3110d1f8e45888b7078222ba09bc0b10fc504ce09b81329897153c1508c9b0d7e060462541bb826a06ea609c1170ce91ab632f86ac97b701e404d4baf86f60cfc5ed46bb805a304c5c740bb808602ea2d2c0a3175d04ce0998028854b132c2e182a50a761aec2d24b49869a0ea42c28bc307ba0d8c5a44c81865e32026a5c51718a6182e62586a0885b10b4607857f086612f2216c4bf098210cc216860a9a7b107c0944c3b87e230ea283c50b0a0e0eea486ca9b047e2842482c90509962432699c50b0a060de2499c46f126524c623b846d08e224c2686c5510b4112062408b52998313145844c738d2a1b0a54ec04f01b1289654e823f144915c608485709867082c102816498430b8c62d8c32981b316c606464f96ba18143278c72969303cc5ae4afb89420d5c6014629881618a2339c67319691fd63028d3c85e70cd41794771867e160a327c7f50c0515c61a88c208adf173412982bf0c9e18d227cc54f0ad6330412044458456345a213cafb084e2b7a163c56f09f215c2161c21d025e11120fec2c703fa) (ReplayFast.packedGroup 6 0x12420adc181166904a6018808480f3056c116884d00be025405481a700e201e402d827b04fa09b41168247059204a44908309062622b2123cbdb02b5069e1fe8d0a82b7017c04a827d00b609b405487250de232f44224071961601c45be809480e314a402f8095045a33fc2a28071059617740308055023a1242038c529012a08b467f8545059603646a2815b00e1017e02d83fd012a09ec13e826d04fe092c116805f0a52151467f83390b760b3c2f385dd08fe02c404281a70d86091c435887110c621cc436851905270a842638cc4834f0214149405f80be069c19c805b012a09ec1a1405f834e0ce402d809504f609f41e18389184a017c04289e300b60ff40c38ab28787016c20b43898672025413e827f05a1091e3f18389048e25221c4c3c7078a25021a1c41703f1069e19c805b07fa025413d827d04fe08b416780d90162019c02c81a703f20214361829385a2278a123c3c3128907e6434886f0732219a0d3c09505960b3c2ef81a7023a20f20bcca27048e1d4208ec09503f202a4058827b04da09fc43d8d45027a04740ae855f0f7205e20d3c09503f202a4058827b04da09fc247887b1a8a114409e811d02ba22bc67a81798f76057e3a88a2682bb0d0c0bc411d86820cec014405b812a09f4136827f045a106405982cd184a11d40ae805b06760eac1d683a902be2cbc05880a903f225a408e82cb0252019c474848f0052108422f4129892e2c3c246411d88321cb402dc09504da181c04a827f083202cc13e83df065611d461284e10712104405880a9023a016c02b8067026630b4446896b025230fc285892480b7016c04a827f04fa10640598389184a104408e80c107be0cac0ae846504f611d4027826d04960a4c0d382c91a8a04ac3dd849300c621c4431886f10ae20fc42c854f01ba089422641a7818209fc232827b108e08b40d34293818209fc232827b108e08b40df81a785b6026c14982af05562184438886f10ae21cc42c85110b7a069a02dc22d083230941c48411023a0254058827f016609f41ef832b02ba09ec423847509c20ff442081bf05b6082c15782ab12d6016c0bf861b19b2142c0948059097a12ca08ec2ad0239210604a841907121044060827f016609f41ef832b02ba09ec612884708ea0ff424780950f7635141648b348713025413f8419016609f40ae8475184a138416684150bbe0b2c158c09503f202a4058826d04fe08b428182b1071222ba259c87710ea12cc4f3429d909e218414e8862897b2cd40e0885e82bb02a4116809504fe09f420c80b308ea057467a80b1097a33fc6128c69109221041c4841500920b2c0148d45027a20f2420c411146621044478303062d213e430887110de21cc26585110b7e3312424c22d012a09fc13e80b308ea057467a80b1097a33fc1648d450f7620f64478a3282bb025420c883d055e09f4612822d0bbe0b6c060815d111a09fc059847518d213844248063109724845194849845a0114038831705ca1eec186483d812a07e441e4847806225b202dc05b12da026a420c2db0416059c490483d812a09fc13e8419016611d461284e1059a09b4116845f0162140c15682cb12d61cb61d484148d8705fc59a450385d235140228127005112f60998d450592059a23ac33106820f7a22fcbbf115d106604a827d04fe02cc1ed4129825204da189ca0f062629ba1fec09504f609fc25e431381ee274a168c2d110950bee1a482fa856f0ff444140ab86620cac0994095815608b404a829f84160b4a12dc6db038e1b520f7c3990df5037614f80dc813f096c3264095813e119467f809f03de02b418980ab045a0adc62f8094856f1194116816682d71cac3968028812b05ac04a8474848b132c654409f845a345c40c888d013e02ac2f482d8813f08b462f850303de02b41898d45055a0a4c15b888d0156091405982d90b76179c44d809f117a222c46488c51182147c20c8897051e1a7c35e863919360f8c1f584c5098e22fc461815f0712142c181849708bd106661980611081027e11680b30526317c44d809f112223d447188f10e66069c44f8c3300ce23720d3c12d044a0a3c34f86bd0bf218e464d8115034e281a04fc22d01660a4c62f889b083223542a6809e88331464059822d0a9e027c47e8419114e04b4112828f038e1a9c3118429953a054a20ccc3300c2215204fc4ad0a32132c5c086bf0d821b0c33e867f0d161a542b4859309ee071c04f8419113a2134423409f90a2228c030809e88330e3c1b384290832026c424883d109e2c14422489b91a623fc46388e711e623ec2a8851f0996168436086a3051e221e45280d900ce2382440c4ad18e613da426c06101b1210e2428cfe8e67145428d88fa8b6f11dc14741ef862602b461285b7015602c40f7819b010907be18980ad184a16dc055807500aa07bc058832b17d516de0598cb3103201544408cf50e6511d6426885108ea20f2281c0ad0a0505ae0b588dc8a0709146a282ad0de10c4e6a282ad048a03cc37880b3108602ac16c85e501e6140c166832f067a08b444682b7062601d46a28c5f165607bc16c85e711d2015461985b68a0708b405980ab111a0adc42182d90bca0c4c2f380f31a8a140c62f8893110e0d3c66b8c110672018424b892114f9224e1a884ba8a0708b405980ab111a0adc42182d90bca)) (q (ReplayFast.packedGroup 6 0x1af4311867f0b42062c0a9411d845a0364116809505962c3c090814301560f1c059806110fe025413e827b00c204a402d80a901620b2c090814301560f1c1de80b3048e14cc136827f1a8a058c03c86cd02660c4c23687fa81bb0a842638b830c82326a055c095059602cc13f80ab0ffe200406e892d016202a40998d4481bb0254125827f016616ec0a180ab04da256c2ef897507861874123897104f62514165822d039a089423b844c815702542dd824704f609b413f822d015624fc4b080dd0852247206ec09504fe09b4055822d0712255a055c5df0156025413f8839107609ec4a5822d016202a409d84928157050c09085df012a0b2c16785bb04f609f412582a10aa2037434f82930b421afc31e8b8301ee04746a28179026a02c405484d30156022c4eb4179812a09ec2ef82cb059e05e411680d9012a02a405885df059602cc02d853304f609f413f822d0a0601e40d3813b09a6275a08ec5df012a0b2c167822d161e0472149c247012a09fc26584c7052611444a9887b12f10a4e04a827f045a0a4c4a88937026a05940308888852721ec587891481bb18ec35e80dc828708b404a824b04fe09b413e827b048e02cc2dd85df02860a4c45a88b7117214442a782a1053a1a7c35e85a11702131c454887b11650a7645a85b7112a0e244564293852608b404a824b04fe09b413e827b048e02cc2dd85df02860a7447f82b10d3e0ce444342b18aa20a8435e81710b42231c263887b11f10a762a784b10ad61ccc28888e4852708b404a824b04fe09b413e827b048e02cc2dd85df02861ad435b86a30d2a0a4c0a3829d067200440b888c510f624c41584339812a16ec059824704fa09fc47d845111cd0ac60e68011096223dc47e84c709ed0a7645a8011116d0a4e35786bd045a0254125827f04da09f413d8247016616ec16585df02860a7414988b9112a0a8464d8b0f098e22ca14ec8a511fe2c3c15085510b42131c47c42938d5e1af41168095049609fc136827d04f6091c05985bb0bbe050c14e88a705260a8464d887b098e228214ec22d012a09f41c480d900c221120a1c8ab11a6235446688d109621534399856b0d6a1a8c00888990712232a090c5bb048e025413e826d04fe092c14e83fd0242050c46988d1068622620a1c3fd0bbe025416582cf023a050a149c171112d050e09083fd0bbe16ec0598247012a09f413f824b0286228c450889d114e229428a8292828704842ef85bb0166091c04a827d04fe092c0a1873311ca10644734143828616dc34f86a10d7a19fc32688f911fe131c1508d0c828723dc47d829311f9048604a812106720a74167827b04fa073425880b105622b1c38c81e0823b35140a1811c8687004425883428243108419c829d012a16ec123826d04fe08b409089610853073423b822508a21a9c311845f129a21ec4af812f0851117e23b81cd025a17ca090c29d0bbe02542dd827f08be18ec35e80dd0242124e0b889548243025413f85df107609ec16582cf07fa05e411680b1015204ea06ec09504fe092c150855101ba2e0c63d85a101b60f8c090890510f6131c485445f88420ce42dd869f08a2091c04a827f106a09ec2ef82cb059e0ff40bc829d045a02c4054813b02e2254a228c5150b6d108619c829d0bbe025416585bb0166091c136827f049608b4210895b12ea25c40e68477044a0f0c30e844d81b2013c0a9812b1a890f0e2a8863b0d7a03745c18c7b07862422210c3390bbe16ec0598247012a09b4125842112b2257428880110a9a341a210c339053a177c2dd80b3048e0254125854f083225cc25882c70d5e18ec35e80dd170631ec1e18906883302542dd824b0a22193435a86a30b6d0ce61fe85df0b7602cc123809504da09fc1258339125624bc48d892d0542144466284c7099624a443d891287fb0a7404a82cf04f609f411680b101520ac420c806107f910660b280ab011607821c4c06701b10ce614e8095059e09ec13e822d01b20ac41c4833907fb04a40f04389812a092c13f826d048e0ac449389190bbe16ec28d854f0c9a1abc31d86bd01ba0e2449c8903170631ec1e1c0db07c604821c4c38f1202247c1f884128687341416342b1812a177c16580b304f609f413f822d059a104406c8a4b012a09fc13e847509c20b3405480b100b614cc1168503177e0ac421e429d812a02a405885df05960b3c059824700b614cc13d826d04fe092c11680d9053a018c030805502f2047424a8503066f110436282f4853b1b5c14e86d9027501e667a8078848f091c2f380c0848f025405480b30162016c421853304f609f413f822d07b62c2c0608b25059e0b2c2ee81790a06069c1c481e1048e243c0e38a3e848f1dec09d893a83c3278c0bf8a8c834f15c4200844282770aac0f0813a80f30b8c174832b11d6110a038c2af0bba0b6a02fc4a1066d016e059809504f609f4116805f016202a41a1807900ea022c195805b034e0f0c0388493187e1ce20d3c05b012a09ec13e80b100f2022c1958075034e0d0a02dc0950686017c02d82cf03ce150c425405b812a09f4123805f04fe016c1c443c380c202ac0b2438990a6236202dc22d01b208b41a1809500b60e2416d85e700be018442543898596105a1a1c0b1012a09ec13e808500f301e44e3424780b628ba0d3c05f012a0b240f38d450f76) (q (ReplayFast.packedGroup 6 0xb9437d839f07261b2c66c86ea89f311b4237876a89c3149422044cd8272118a25ec6f7098e1c02259c79d04ae1eca24dc76708ee209212ac49b0ef209543ce449b849e09343ba40c384b21dcc3a987750e8a04b440c80ad0f12030c3844499892e1dd43d782590f35125e24b877704ce1f0224bc25504ae1e2a061c2250022030c35444938fae1c3c1cb87c888eb0cac00c80890502021a22fc6dd049a1b7a02cc12d00b218740a6415d8c9e31220a4c51f0292196c0ae42b7867a0cac0c982b688af0b8c172804f08ad116e17182e508af0c64371445185ca0b8c18b444d85c60c6a222c7d90f5e09343e044298fc20e341cd87df19ea1c42210c7f30ffa107e17382e5073e0e4c3898cd90fdd07be0f786ec8833105c40683910e3d105e1c7839d0e2910562df87d880ab0d2402a40338066024c68143fd80ee0ebc5bb43f587ae02d41ee43ed852619b21edc4f115250f3e1ab84d0860f0c3c18343c7883613fa1e1c5530a4617542ca43438b960d0a1d6c2ab03be2e521c4c2bd03a221721bac5590b350db62058a3e83c3089410d8916838314740fa8c830381076e0ed81e08477179c11d40ab83ea02ac58141f78c5e07da1a1c3c1058d0d062e681d1057d0ce625c8bc085130a24222433188e2048a194c297057d09ee114827b05a505d61198b9505b6092c0ba4315825e054a0e0c1c11a3d086610c8d2484071d2c3a683970e09030e0618202828313440a084d6805332dc23082e900510c4e25084d086170db41ba8bb482b7056c36189e685f70eb42aa83de85ef19ec2a08cd285a319b40bd826a840b082410281248243164409042cb98b62bea15bc2b709810b262b9857f0f710ade2bd858d0f710ac61a8803701fa321c0c5809c8207040c0c88400854700bc2c88a4b097605ec60a42a1825a071c2f9429d8262133457f40738cb201cc3298b150c110a4e33c866309320f320c5c1950e3105d62dd812280f30d5c32987710315000e24d8187035a1aac001800100f205d213fc3ed0346167c26b4247807e00b439b422d86be0fd41dd41f9843a31aa0f4c5dd0b690786118813502c9069e68589c68317194c32b8cbb0cde10141ac4179800e19da0afc41116910136026845b06150576274868119d9055e2128bf8828b102c5b9413d96c6320209dc195179d04de2508afc82670d2401d82fb186a0152094c26d03d1047611a85e718c903a6293823a81b309ec5ca40b181d22daa055c6850c6502a60b0861a812b0f3c1bc4085807e017a03ccb13011d017e58a808e80b71944009830f060e0cbc25482f505ee0d745e340598546030c2fc405588723082022c0451849011e5208407147d011602a8095008e0b2c16780ab048e016c299827b04fa09fc11680b30b12017402f804500b1017e397873d03c21df43c083990f0d0176174833d0285016602c80b301560254023858900aa0b3c123827b04fa09fc16881e103f1016602d822d015202c4014841f0166011c299884d00c60cdc0558247012a09fc2f487350929015602d8533012a09ec13e8075025200c40458055065604dc0d340578abe1ee2023c22d00b602a405880b300ae02ac1238533012a09ec13e826d04fe0174164804700b212546a28079008a04f4014815d06620bd4260818a80b3011c04a826d045a09fc13e827b00b614cc12380ab00ae02cc05880a900ba01640318315010a07b406c815d00be110c0a184c1066200a206cc021004e04ea023c09504da09f4116805b015209fc13d8533048e02ac02b80b301620174023805900c607b462c827d04f60474299827f02ba017c36284c10879017e13682c904fa0c2413f83db0a0605e43974047859214cc6a28047144a037419b841d083e051202ec3db05b6082c15682af055601e4378815f00ba047402f805900aa012459f89230626236c1688aec80bf082c14e405d8416017402c829280bb125420e81a700ba110c17a8329065e026c26b861b1779017602f8bbd0136186a02bc05b0a66025413d827f045a0174030806700ae055c05980a901b20bd4099847d02c20b6c1508443098234f40ae42a1855a025413e827f015602cc1ed888d048e142c49282b68267115c16e40d982ae015c02e82a08157016c299809504f609f413f822d016602ac06c80b1015204cc612805702ae22c4150c331053b01e4149cd3d0051055e105815705b504ce149805b01b202a4058822d071202cc299809506820cec196813305ea110c20f8d45185a0b246194293812a09fc13e827b016602ac090841681b302ac059805b0a66025413d827d04fe08b414980d900b20a7420b8415059a138423a83a91946110c1748137883e04da14ecce711620d3420b4293812a09ec13f827d00b614cc12380b3052602ac20b4293859a1804525818b8b720b720bcccbd138d050e171832b0982110a090c2cd14950476200857105b9037615581df05b502ae08e8121028602ac1e385df012a0b2c16785bb0166091c13d826d049635140958c25009e05e4258818b0526037448d89590022089423b8b4c81bb0a74288897301ba2e0c4b7863d10f61afc5c0894e853b153c2b584f90d6a0a843518973002224ba149c0f7139215c4522418b839a070c495892f1236244c288887b1896131c49441799222251c4a1893d0022089423b854d0a220a8434f86a70d42) (ReplayFast.packedGroup 6 0x7401282e5062e0c64245816300ce0fcc1f780ce89170b8c17285f109160c5a12cc42104b20e741cd881684b31c5c12c871e8a43165438a85210e2516562ca8521072a1fca2cac80507361fba2c4c5630a8716242a18805073e20322c4c7170e3e0e4c38a456386760b9c19982e507060e1c06683fe8a930b9c17280cd0715151628e85110f59150e1cb8395102d14861c8838d0e2d147e23a8b9488af009c00c801d004a115a284c089095f056c36c44578a061bb20a6c14d00e21f620fbc07103ee20ea16ec2dd0d0a1e2a16ec4b1095e20a20b0c45705ba058422d450188ca01c42dd82e905ca1bcc24684ad08c6131427b42dd85ca0ba422b8b530dee0b7423684670df60a4437942dd88ae0b941748b530dfe0cf419582e300320b740ea86d9011213042588adb010227f216ec6f7067a0b8c00c83330db613542648add010227fc34c82dd15f2139e25686f288af06fc36a86ff0a02080637d801108ee1a7c35e820108ae1202100c0710b760ba41728201025a04bc27386db0dee1c0458484c5193514060df81ff029f116c23286d500320074027806d090a11fc37986f70a3212b4642814e89cf0ba4172812d025e1b6c26786f689c301c42dd87e90f6a1e7c12b812289030894240449b8d261a4435186bd00221e5c5c08836883f0984129879a863b087418e864b0576107c3df848182a62d1400842bb843a0aea20fc21d040204bc1a082530f790c7635186210022054c097882e85770a541298340856f119403885bb05d20b945848479098a1f9444085a085430a5412982be85230ba417184e080af0abc02b427d880a1b5a12cc399083d09260be8baa83eb14840fa423b88ee0a82119c19319f5082e01782f0837707740dd41f3869231d2026c355009901c62b0807083e30d4460541e986aa14220ebc32d18b907061a38cea81bb0ba4172848080e328e403880dd0b3d06c63df86330f11037651c85c909ce28e40fb807101ba0abc0f4861b03620b6c103823103e207040eb41f185d20b9423284f908c220ba0e0c07103e228e20d8c0710df628e403881e90c3607dc06e84e7067a0cac0f2849b098212c40d881c10c7507a603884e703d2077c37d41e980e228e40f481f1809e02742a141e980e2139c51c81f701ba0abc16d82290f5a147417282e9099e20bc118864d025e13e410982d9049622120ebc07109ce28e40fb80dd055e0b6c11487ad04661c7c118864d04260b6412581c7025a054c30f862f04310706157855d049209c418e41b181c22a6c12c87be81bb172441b407189ce08d40fb82e905ca01c42dc82d704160abc15486af0f7203043d887c308c6143c29282570fda2c9c0f940718362139c11a81f70be628e419e833b06560ccc012824b03821144593847f090a03042a284bb0a1e14040f982af00e20aec0f484d501ba075c2fa847503e2092414889e70ac604344f141f38ede20cc41687b1095a085c05541c183ee1fb4273823500e2070408486368383139c0d8824b046a01c415b81f30382025c37141c1846a17cc00c801d00de01b411d80c1164603740f2852508ca07042fa84ad13cd07063ca87670f0a1ea410b81c083e7079c37141b1947216542738235147207dc28f8071055e0cf419d82e706660b940f9854919b2151423f8501165a16d41fd84d5019206c20f9c4e7046a319451c81f70a3e0abc16b8019004a07cc2c4827d017116262e587a483e707cc33d44e78e4a05342c4879d0a3a28e43e28451164e1214232847f0eb61f443e98217025e12b420d842b09ce1a022e6c1171409162606087248a3f172c40e441582621b6a0fbca3903ee1052235c39d0e41015e19e833b0552015a20ac5c30b7e20d20fbca39082a147c074846b018216243d785210a922ba40fb87ea8b1316fc51c41f7964e11fc0fb446b8b7e20020fbca390b7e20a43d7876d1062085c263846b03ee1a2228fc5bf0b8a206a20ac14d082a28e20a6c2bd147205342c444dd966e1f020a6c6cd029a1fac2428450829b1b3451c88290b9a03a4400851f0fd61144593846508fe1db4418821d03a204bc20d814d0856137430e40e9803200940748c6516da0f4617182e707a21b1215dc2bb0f251b5e38286d68b9b17342e9881a863b0cec01280ef063a03b2396c52d05c60b9c1bc47258b1228e2382c5d30b8e20722b9c5d30ae51bc61ce870e8daf17143ed464185ce0b9432046cd8b9a28e2365c5330885137634384dd08d51b1629383788d870ba417185250885016611180588d6f2f1424746af867a0ccc1558d568d0b12b43c246378656006404381e50115126e2e48788863b0fcc31b431b863a126a0ffc2e3003200741728ccb063505560278318829f05540ff814e8cf7006401280bc8cc70e3c40240958a5a025232cc33d0656121c25d465785562d2a327c3970e0d19363b685c90ed519061f7838288e320bc23888208c7b154c3dc463b82e21efa319c1710f2d186e3cb85c90f3118262e787d68c0f1fa423b875c8bf313c451c45f385c628aa2dec02b171e18145c245b9867a0cec11a8bc905ad167e2cf88170b92206a2cfc5cb0b9e20d22cac7e10b961faa2c6c58d0b8e174441b458d8fb6170c3eb45898b121f642e487d68b1317442e688348ae7174440b45438df6172437f45418fd20e4c3ef450b8e220e7c3f4450385ce))))) (q (q (q (ReplayFast.packedGroup 6 0x12f436f846d0b42314c3aa84fd0d3e097434386d9089209e420a421784020a6c0ea814f088e01a402e85e10b761b7411082e905c609343aa84650b820ad20eac06900ba178437d414f80d201742f0814f0df505be297850c829f08bc0a786f702de0754100806900ba175c2dd87010dba1b5414d8c53050e1a9c12e845f0c461b6413c823b0db507560b78217040201a402e85d70b760cf417482e70666058c23e84d70aee075436e86f30db2097419841d58402017413c81d508be2a1a10bc20100d201742eb85bb01de085c1c6816307e61c0436e84c5052a0a420b7c06900ba175c100852f05d20b9c28685590732152c2dd82e502de1a7c35e8701048a168466086da84fb02d4059870282df017429782e905ce14342ba8201044216ec171853b0a2a05bc373414f80d201742eb814e845f01a402e85d708ca053e01486f680d3009c00c801d004a1bb40a780691471067e12e877680d3017403480898aea16043dc40878ac61cb42904069833e08bc013802500320074376832b0112021c02e827d0dba02b4144806908b509f607786e10ba628e402e801906560224043828d083e140c291827c883f017400c832b0112021c14683f3049a107a13ec0ef0dc2017417482e7150e143412685590dbd08be07786e100ba0064195819f0112021c14681bf0d32115c40c85990786148c36e85bb0e020dd42cd829b0dbe152c222419f81de017417482e7033e06fc37084570a4609f451c85d50e020a6c28682c90aee152c2ac86df088a1b7411781fa889b0634379442185d20b9412285a10f1e13142638b090f5507f621081fc888b093434b84219536191c26f8614883f13bc1648a9a87e7017436f827918390fa63e1824f0f190e6614d82950f850b562b986090f99067e0cf827d829e1bba13bc27d0e0a1f320cfc05d05d20b9c51c857704ee017417482e7033e1564286419f833e080416a838d839e1b6216aca870db2093c36f419f94720174164819e84ef017429785230a5a006401280bd084233d413b8817071a203213bc3990cc5080607786e082c3144c234853a829f03bc2e986e081df01740a786e70a5a080436781610656006404382e905c60b9c077850d04ee05ba077c2e905ce03bc16c4161865600641008087029e017417482e702c20b3c37386cf0a5a03be286833b004a15642ba80ef0c49058602e82d50a5a18f40b043d58b8a170c40b409585c60b9c04a42d5829e1b9a12dc52d0c79080602e814f05c60b9c373852d07aa0de20edc2e905ce076c18d80290a562ce20f7c5c30b9e2072014c2e905ca00a422e414f80ba0ba4013801905ce0074012814f147207bc2a982010dda173c28685230df5080602e81ef16761bac2a982e905ce1434291838f0df507be0a781619472017438085c31a2a1bea0a7c05d004e006400e80250bca178c0f7406d87c60fa41f2874f0a92203a02ec20100da33fc0b0805d029e1bfa100c1610401095e17182e70a6a0de20ffc4ad100106e6412880907820e3c05987f682c3017436a806d00ba085c0b0825b039a0aac13d86d880db1bfc03885bb00da07fc23286fb0dba048c16a805d042e096c15586dd0dfe058419e83330496095c36f80e103710b56036820180ba1b5410086fe83ff01740ff41db89f21da423b882e8157076c222406d80ba02ac16a8525003200740368069090a2c8216ac0ab089a121437140ab81560cf419584bb02c2107c54840d9895a1db2055c05d00320cf419584bb0156092c0b08217046a0b540fb85e701b2067c0438d13067a0cac25d83f3083f139c37f43f386760ccc1ff801d004e00640128ab70e021bb41f486d281b3006419e832b0976058404482dd01b100a619e801900460074199802505ca050401484d0842f1b540e886e0815701741718019003a0b9422d806d062e121437f847f0daa1b7437984e70dee085c28e80aa80d72d4c15a405d80d601740b0865680d701ac37f84610272139a0c6c2e905c61b2a035c05d0dfe01c4035833d0656063425d813907e5066e17482e714d506360b0832b003214240b0818d065600640ce8109010d06360b0819b0319076e20f84b2831b0cac00c808901b3063436c406b80ba04d40b0823102ce11940ed82ab0dfe01c42dd833d0656006400e84710976130432c84890df601ac06c86dd08ea092c1378d4b0a9e1b7a23ac2ab00320074035851f033111c611882ab08e211d41694471833a12ba0c6c18d13cd118637f807100ba0fce09a81610bd60ae40d943c1904a1c6c1cb8808856b11c4233846d10490a462a880679a8e314a02ec333067a019c26b816302c21bfc38086db0dee01c42df8b810d821a2c35185930de604e42f586fb08da314c36e853300ba015c13d4139890e0a42033c067055e05342d882b50bb61bfc09c86e0856b019c17482e7055e05342d5850d0b5e1bfc1e086da80cf1bfc03880670bbe177422b416385d20b9426641398db6072414b80710b760cf4174833305ca1bec288822102c6135409c846108ca120c23e853b198614020b1c2210a2201c42dd82b50dbe094c2b782bf0de6192c41186a30dee11b429d40678dfe01c40b180670dc50f0637081c900e2058419d832b004e006400e80250be21bb406e85270dee0f5c37384c907822b220b1c6db0dc207240b08a4105ca2f4c51e406785c6) (ReplayFast.packedGroup 6 0xa403487e10f8a174c51c80450be21b0c0308045005201a43f087c50ba628e42f887eb05d20b9c17287e5095a1464033875d043a11cc03587e7099e1e4414b856f0f6a2cdc29e8a3280d71f943ae8473083604bc2154067808a1fac2568061005201a43f087c50ba628e42f8805d01ba1f9c233806703ba1e442c984c90d0e1a4427b406785d20b9c1728acd158a14f42868bd30b522b2a030c045005201a43f087c50ba628e42f882e905ce06fc0e881c90eba1e4415c8ba10b4e143429384290fb9011601487c500d21f842e98a390baa1fa417482e70c7a0b242bb852f00ce1e7c0598c530d522d0c12684270d2d00a603487e10052011401487ed00d21f842e28a390bc61fa419e833300d601843c884d70996071c0e1875d0ef6053c0b182890fce1e7c0988c530d3e1a1c35e844909fa0912030c02900c201a43f085c5147203a42f180ca81d301741958019050a0a0c045809a80d700a43f680690fc203a4035413585d20b9426284c716121f9a074c5c51472178c17482e70aee032e02e83ad0a1501ae01487ed00d21f842e28a390bc60ccc030833d05d20b8c3c884d709960b245688cf900d6058c6a4848c80d70b8c6a84061805201740ef81e50f221dec13981710f6901162ec863d1472148c2e787e8805301743f58029008a077c07440458fd601c401485dd00d21f84285806b0fd601c401485dd0fd20abc0658061008a181c0ba879e81d31e44038805d03ca0b3c3bd8171016703843da406b8fd601c401485dd00d201aa030c05d03ce018404e402980d20cec199856307f21f7c01487e70fda1f841f2833d06661344037c4c714f500a63f687e10ac61f7c1f2833b06660fe43f5833d065601ac01484790fca12ec2568a7880d715043f0406980d201bc3f480e900d60884113821b0f8a1c443cf80b3008a1f74065838f0fbd01ae3f487ed0b8628e40a7805d00d61f140f385e504621fac288854d0a761a7c35086bd0cfe2e043c882ab05a6092c2b584b10ef609ec13784e080d71fa43f685c31472053c17482e7057a17ac035869f0d421aa4343862f168604d40b087b50ab205940b7879e82cb05843da855904961fb419e802700320074199802504be09740b5877b07a609e419c84d70f221f940b1829d0fcd0586126824f0f3e0a243bd41358536170c15f81cf0ef60a2468d879e81d301a403787e9029e03a42dd85d70bbe1fac3e28511044214ec35086a90c5e2d0c0b08135045608dc3cf871104c208620b0c05d037e078c0ee877b0f22098c194414f85d20b94232846d16a61f9a09ac06900de1fa407485df0f8a017419e82e906660b940b08061029e2d4c0b687e7026a11b426a879103921324567414f80d201740b0806100de1fa407485df0f8a08842eb87eb0a2216ec17482e708ca14ec3548b43029e07542198165166e04d43da879103920a820eac06900de1fa407485d70fd6177c3e28511044216ec232853b0d4218bc0a7818d19321e7a0a7c7e90a220884232853b0d4e1a540a7416180de1fa403480e90bbe1f1411085d70fd614442dd81610fba0754232853b0d4e1a540ed814f8fca12b40a741db80de1fa403480e90bae1fac28885df0f8a08842dd84650a761a8433f82e905ce14c459b87b50a9e094c2b584ab031a13820eac7eb0a220ba417182e516a61f9c236853b0d3e1a1c0ea87e50a6211020eac2e505d22d4c3f385931a6e1e420b0c711073a1fa20a7c2e905ca119424684cf02c61e4426281c909ed03a602e8a390ba21f140f38231168101be03787ed0bb601c40a787ea80df01a411c806f0fd6178458e406f80d203743f384c700e216fc09c85e70fca1f1425685190536326c35f867d160501a63ae80690fd201bc3f580710b76179c2ed87c50fda08740e8829b01d200a43f384c708de04bc64d8d2d0d8103a603487e900de1fac03885e70f8a176c3f6829b0a9a1d740e8821d0b7603a41a086470d7a2e042d08791098e0adc3f340e98eba01bc3f580690fd201c42f387c50bb61fb414d80e90f3e092c40c40e9843a14741308b3d068101be03487e9003200945cb85e101d22aec05e40698eba14dc23b82f900d228e403885c30fd61fb4295863c80d31d7429b85bb00d21f142f285df0fd61fb428880110a9a1a7c35086bd0cfe2e04037879081df0a9c1f5863880df0aac02e81df0fd6009c00c801d004a01bc2b584ab0962026c3bd808301de05ac2988c9d0fb903be17482e3087612540d98455036d01be02e8019003a092c5ca806f013901a62dd875d044a11dc17482e703a201a43f5852b0bae1fb414d806b0d522d0c15f82c90a1a15d4077818d0f3d03be125852b049a09743da877b09720dd2035c53b0a2a02543ee4069857a089429b82e905ce158400885eb0d421aa43178b4305761ed42ae8b37033614c43cf87dd04c207d2033c46505d20b94295806b03b501760338a3901de017437080690ba21bec0a7c5230c7901a60338a3901de1b842e3870080cf01a402e82e905ce16ec2eb8201029e111c0ea822100ce14bc38084bd05360b24286854b0b421b0435181610899019e034805d0bae1c040ea814f088e0804034805d0bae16ec14d8217071a0fcc2a886dd097a11b4033421783aa053c2dd82170dba08bc36086a308da314a117c20105360754110814f088e01a402e85d70b76)) (q (ReplayFast.packedGroup 6 0x15142dd85df00c21ec438587570f5a15342db83970d3e1e8c35e8cc708420a9c3a3406180c6007408e802705c60b9402e83170632013c03280b300e2177c232806104ce02e40df81df03ca1dcc3c48753025a1202030c0710b7615140b280bf106e1c7c2a682190bee1ae42b5856d095a0ef40308824817f01c42dd82e305ca0c5c23281228173018c00e811d004e0b8c1728317016601c42dd854508ca09a413380b90436335205cc05d0e762b5c3c440b385c60b9402e8317063201942328165023a0b9c41a87210f5e07841cb8517101e19041c3838303ee20ec104820d07c616ec152879903be048c12582d281632e0407787970e9a077c08f809b04f632ba04ac057045207dc2dd805d067a0cec3dc854b0abe15a413682dd03ca0b4a034c80f106a0e5c3904045895a1c6a00ec069003a018c0458095008a01c2045c165004d01a600e806300ba006401285dd00e201a40ef81e50f321e2c04580c1017e09c40b887c080d3177411a82af00d1029e0318095829e20d2045c2af046a177416b40458bbe096200ec2e305ca009c18b809500ba018c0fb85e7004e059405c8131013600740228083016501160b281f70bce011200ec0270262059400e82ab0032009405e80a71739007603181f7012a179c013805d02620274032809b017211942dd801d01061c9c3a0873f0e52036c08d401d80c60254013805d019604c404e8065013611940b2832b0032022c00e8413014e07dc07483e3067a0ccc26b85e705d20b9406c8a9b08c6076c1698209042608a406e80b10286125c0d8850f03aa1ec200ec32b0032022c0fb833d0666135c0b285e705d20b9c1728411021e0414506838301b22a6c23181db003a0aa402b84970a661ebc061879a803b009400e80cf0486351424b870b0f420e443d141318196119404a805d00c607dc2f3802702ca0b8c17281df03ca011409884110632024c04089f117a627e2022c045029e12c43bf839d0e11053e23588008263009c17182e500ba0cf419984d71506338c23282e5010227d466689f08237126c26584f68173009c0b28019004a03cc05c40e9841a0ab406e40cb80ba018c0138165067a0cac00c80250976130421981e500ae09ec05e40bb82d6009a04ac02700ba058c04a40b38e761c0c1ce8730812b025412c40ad84122ea204ac0630032009405e833d067614a43dc855f04da0252053c019004a186204ac019004a029a044c1d10585021e3e681d10ec5019e242802680c7053c04a808900c609dc51c4063812a053c013805d02d6018c0338585010d019e04a814f011202cc065802702d602b4033881901e6017405d819f01060682065c559039d02ee02e82e5152e2a6c0ae84ef13ba024c54340ad85d20b9c2bb408981120174013806503ce0272044c05d00ce0a1404481bf05b2178c04a814f004e027402e80630b110226033828500ba02540a78027067a0ba419982e501120b642f182c9013a03a4169820702ea2a2c18d80bb0f4e28ca044c095029e022451c8d150195022602e802705c60b946718333029e025419d80ad0bc601741398067012a009c19d8025012e018c04480f10a92150a044c28501120442074c05d00c602cc19d82e706660b9410682ad07fe0e2c2a140db8e4e071c3944067804e006401280db02ca03a405b80670aea0302074c095004e05940a7858881b7009c02e82e305ca058404a814f010d02560138019004a059404a80b901d2036c02e8083026103a60b78abb01b6053c02e8a390376163206dc02501b6009c0b28019012a02e206dc16f004e059405a8d110bca17840ee8d110bc217942dd816f0a5e02d41e9805d0516009c0b2814f05c60b9c17282c906ea166c2a583170632104c232806501b6026c0748387041207ea074c33b0666100c1458d1701fa2d9a06dc3e3009e0e6402e833b05ca06fc04981eb0222136406d811b187603a4360863f0b461f0c1f4824081d31a8c31081ef043a054c095818d037a13140748547037107be3b584170ebd05be0b783d3004e059400c80250e5a02f20eec7c70de21f5a0edc05d05c60b9418b831900ca123a0eac2a50f1d073e29187b883770a0c667419f84aa1ecc0cf879a82eb0ba41718d4882df009c00c802502db059405b414f84b6053a0b5c2e50609059602e816385c60b940b0414f804e017417182e5029e05860318318829f154c033867a8273114401341358fb207443b6413185d20b9c1648577034103a641b87d70f121efc1cc824f0b422d940fc40dd86760b9c19982e51a810366103829e808b011441a40cb87aa07bc41b40b385aa17bc51c40ad8ac60fe2035c0d90ecd01a616d814c80cf0ba4173816e80c30b8c1738d34808b12c43c440298a220884305853a804f00a43e280690fc2017419e83330ba628e402285ed0fda17bc14d802703a207240e7875d0f221dec06e813504f20a2426887b50f3e06ec2a88161042a1d2419285a0804f01a43f080290f8a174c51c80450bda17bc29187ed05360ba4013801905ce007401282c90aee14342a585590aea1ed4222879f03fa09440b580ad010d011601480690fc21f142e98a39067a0cac174802700320b9c00e8025008a1fac2f8806100ce12ac25d81390a4a1d7459b850d043a1ed42a582530542192433f856b06860b1c28e87dd078a1e7c05a816a80cf) (q (ReplayFast.packedGroup 6 0xcf400c84bb06760ba417182e700460ccc01280610bda2cdc03680290eda1d643af825306f2329c54d406d80de018400887cd01160e54387402980de01b40308025008a04e40318011029a015c29e832b067a006425d833b05c60b9c03881cb0052021c5af837907ce0f7408589f880e3087403780c705d2018c008814d0272015c29e82e700c217b459b802708fe01142dd87b90a9601c4041825301120a8428c8d1c81130a6400c8063002205342dd82c31041020e14c8063002205342dd82c3106101c614c80c700c600440a685bb05861ef2037c13900c600440a6805705ce0b94036838305d214f403085ed166e00643e4880f0ec220243db81d1053208742b7406d8022018c0a680610bda04e402b853d0b521ee2030c0250272018c008814d00ae14f423285bb05c60b9c17285db004e11fc0b5804f0f7201b42a582a700c20e0c1f184110b460de4360875f00521f1c3fc8621043a0c52030c0630022053402b85db027201bc013847f02d6013c03682a708ca16ec3e4876100c2202a037c0630022053402b85db06760ccc089837b08061014022813906560cf400c84bb05ca009c0b5847f009e134403683eb15c62bd42658c8f06b101b609c846500c600440a685bb0fb61dbc419829900c307440978556804b0184012806b80c600440a680570bb61014022832b067a006425d82e705ca0d9c035838308222b84356835880d70da41b28367008a015c09c801900c600440a685bb101e2024408854d004e15a423f86b5078e202a012c06106c6044c022813900c600440a680570a7a0cac19e8019097616ec19d82e905ce009417280270bda0f5c23f8b3701e20d9c51087b90b520e0c57387c90ec2202c08a8119011101861b3835b06c6044c09c80630022053402b853d003201842ed802708fe05943dc854b07220da4383871d0e461c6c033c4c70d0501861bd804500c60cac19e801909760cec19982e507ae0fec570837d15cd011604580610032018c16e81390022053402b853d08ca017419e833b05c60b9c19982e5008a0e0c1c3820f019a1ee42d48b930abe0de4013816b08fe013c268806700d60efc04989cf00da0d9c0ff406d8032018c008814d0b761f440e2879480d7017400c806305ba0b9c17281390022053402b8045070e14f43dc83830b520ccc013816b05c603345c983790136020c050406783b206d2030c01900c601aa022c01900c2011400c84ad10120e541c8866905d901860318011029a04e402b853d08ca16ec3ec876d026a018416282e905ce0a6c14a84dd10750186031876d00ae04e4097883108fe009a02bc01900c600440a680270be217ac0b286410782015c25681390032123c223806100ce01b40138063002205342f885eb0c82059420c8bf107c101b609c806100ce0064247844700c600440a685f1080a0004034c3590cbe0c02033c02700c600440a685f10bd619040b2840506560cf400c84bb00ba0b944da83590cda19ac32a8b1500da10641778b79000227c4047809303922b12030c2e5004e0b8c0aa405780c600440a685eb004e17c4320816500d1006617480190a620b9c02b8b3705c604e4232806300220534172802702ca0c64244848508f6013c2f8864100c201b4033809f0ed501b6008849280cf074418e406180c601a202bc13900c600440a680670bd500a60e887c68033018c008814d02720ba417380270912121423d85f10bd6059432080190a66066c59b854b0b52029c01487d70ed61c7c40687bf105e087406282bb052a04bc21f4029831a12ac09c8063004e12242328011029a16ec02b875b0eb2094c01440578a220634255806302721194008814d0b760a3c350867f0ad20ef42094019804a009c0b28019017900760088063015500460318011004e007400c802500c205b4195833d00c60074037853109760044030806d00e2015c2f482af06c601740798b5d015e0b7405681e703be190c54d80e1093102b6056810913cd02b61728b95015a2d842a140af80ba07941408cde80df018c00e801100da01c402b85e906760cac17182e705ca0de41ee80af0f7216a41c1854280af01b40388011003a018c19e833b06560b8c17385270bba015c1bc83dd021a04045cf87b880db004400e8063067a0cec199881b016220d411a802718ca2fa42ee88310ac620ec1fc84d100da01ba058c0630022206c17382e50166203c66c80b0816700440318393103502c61cf8720812b0b9c17283f70705018619d832b016a0f7412b4011803a018c17382e5023a009c0b2806104ae004441a8721072e203c3208383082207da008c01d023a009c0308257077a018c29a805705c60b9402e83170632019423282e700e2177c2088383002220dc3b5880d01621afc360867f0d16025427d8519104a11ec41784c7025e112204ac0710bbe20dc2a685bb045202542b6824b18bd02c603885bb00ba00640584011803a009c17382e500c2095c038841107060b8c02e831900ca0594008809f8c9e1d82008c511003a047401382e705ca018412b807108220e0c2ef85bb077a14d403182e3062e0c64027846502ca0894008869f0d4e1a8435e86230cfe025423d80b3072e09f4391871d013e03bc18a870d040606fc1368a0c8167202c097815080c3018c00e811d004e0b8c172805d063201940b280b300e2) (ReplayFast.packedGroup 6 0x441a88a3d0086033c2508c29008e2da41ac8069022619ac2238b15162e30e463b81a301c2136a067c0cf01bb0db41ac40cf948e0c8c51e40b98172031e06d84ef0106299a05cc00f018e00260088351185202e45248a6314c21f3c336866b0c4e2c5407e80a3034a05f434d80910012044c11e8172817300441a88c290172128406787cf171a0d62067c66b162a160c62b833519dd031e0638061010701e4352401d800e19aa007c083140a003c51e8a3f150e0b841d280f9003a29040678a9301b20c9c52240d989421a72067c565081a022e1908358801f036406d808b14ce28140078a48811728141d2804301162e440d286a5121a033c54d40db89de29c206cc083145a28bc06bca05003a13d425080d6803b045c00e40d79462029e34e8a388107020c05380c9948e137c5224083940a027406b80c9183613a404140d7947a291c51f82e1093e31441d28c60819303245348a5314922984124849f05be0e9431540c9818e03240be823f034a1a94067c60f0c2e189c072800d801a05ca065c4e9146d03262748a50818f13a4539400f8302003c67e40c589c6290a061c4eb146503060c88bf481732f4c53640b5832225b2038ca6f00df138c539404189d6137c53f4019803201c40378a2d146601044e385fd1a16138c51b85fd02f631bc1a484a109e228e46338233145e03ec5144041803228cc038806f145a0b84020804f00720d2c03a819517e6062c16580f3146202ac05a8a2e809f13ac51a404189c628da00cc01908ca01c403781bf145a271c2de817b008228dc0f981a6808300644e38a2d08ca01bc0df85bd02f6013c04b8071008202e405fc4df146902e61a4843501ae2c040a3860c803301c451680b900220d2c03a8a3509be13b451b8a39017e03043358359196a1014517837302162f545e582fb086e10bc00c40c180822c5432d808f042233b205fc5ad017b2f4c51840b980e201bc516819517da07cc5178ccd146d01e62058c7880e328ac05c807900e217d405dc9d509d6274a038ca2d00f202e44e38a330bfa138c278817b146e28e46338070817328ac232807900de02044e34079802201e41a780b900ea28b451a8a2b09be13b451b8a3910262f4c1ac8a31080a042c09e8c9080f302e451682e100f2295452d80bb0cda19ac62a8b1507420e9462b8cef140902ee65a8a5480f328b403780b900f202f42c780ba817b00b40df82e1017a13ac2768a6f150201641ac87cf080a02fc53b865d0d3a2ebc65640bb950613ac53f4079805a02e403c84df149d01e6516806f017200b405d80bd09da32ac03c40bf8caa322462a407988ca00b40df804114ea01641ac840510fa0d5c34e8079067e0bbc65d839b0bf6334205ec02d149d02ee0168cab14e502e60378195179e01c205ac3a30f9e101c1f6406f944e01bc058c4ef146902be1d48c7c815b0274594408b830228d2037ca27145a022c03780ad09e613d40578585147102b625584f3008228ac4e384b702fe02b2037c08b015601ba057c06d1466128431640ab80ea18041b9810b17aa0bcc0e0406f89d213d451c858500de28ac51b84a11126109412382f08117289c516808b008213bc53886131969029e2778d0e8117289c516808b014e02ac05780b1016713cc51940b1816200ac4e340b183e605ec0a289c6815f02bc0158d22815f348c0bf81448157273c51f802b02fe209a053ca2d0956022c05780ab145a12ac04580af145a32d405380410cda19bc30285ff00a607345c78cab139902be0208a55139e28fc25b817f0bfa02b635d8603177605245af40ab93921a3c51d40a7805600b44e640a18b5a0f3a045c07100da28b4045809f946602562798a268117128403a8435145e102c65a866d0cd619e432d81f10ce20e8457d8a30811328dc043c4e31465020e2798a7e80e328bc6988a2a80df00b4515406d946e01ae2748a2680cf29cc2748a3e80b300fc335866f162a17fc047808d197e01645ee406594ce13bc51e406389de299a030c4e914d101762028585086210e41a68bbf1749015e2c2834d014a05ec5ad807d067e055a022c4a3180634ca014c5311765009e0858bcf075e00960518037186e03b46268125040a032460b8275016d008e1a68107184d0066221843d068e2f1c5df836b07b100462f9801100ba02ec03280268023022c0088063029a00942f6813900ae14f417382e50f7216a41c180190a4100762038b6880330ba40318011029a04e402b853d05ce00942f68b37008a0cac19e801909760cec171802306660de41fa8ca7003a2a6a012c025080a00a41b183590cda19ac32a8b1519620bba014c08b00c600440a680570bb600a409c801900c21c4439087230e361c4c23f854d0a360d94033871c80c3018c008814d00ae176c2028025008a04e4195833d003212ec19982e500c2200c013847f09a21fe42638b6915c901861c8806a805300941728743005230ec3b080610ebe009c0b283910e0d01860318011029a015c01485db0ede1db400c87670a321d6c022808b07a21c1c393821f04ca0b02014c0630eda00643b38519004a1d0c008875b008a04e40a680570a7a0cac19e84bb0b760cec17482e305ce009c2f6847f166e02543b487590ec2106c2a78253153618d435a84ff06b61d7c65c8378804b011409c80630022053402b853d0656)))) (q (q (ReplayFast.packedGroup 6 0x841aa8453062612843ea804d1a022d64232834d077a003c06284c50056005404c81b30dea04ac22586890cfe0664125859105461bf403d8a888043114c1aa831309421f54026801b061a0d346338bf3192a15e40248c92802b2d640d18d0108ca0ff409b8081152a05dc50b4007800a003c5198015019e0ff40078987026e266407a8007133600bc06a89a119ca01fa003c00f07fa261c09b899901ea31246118603084a001c01089a0802b001400a809e803f27bc50a401586aa0d3400784a1026e024404d817b18ce32545f9858b0af2161c01784311886020c5df836b003e005419b836106061f543f8409b801e28cc5c786030c0a2c54336809b005e0d64278804f13da2ae204dc091001e0ff450b86b313de068c01a8aa281230d541a684a105d602440bd8c9517e6162c21284410416107432984d5162a311a048c0951465020e1aa834d0942307c5ff8439177d00be09b84a1014e0ea40108035003e006c21c8431192e00ba03dc4f5058d00be01785791a51019e1f183fd01b610e42188bbf16ee025c08f8b550da10136250834d00ca020c4ca80da806b0084053801b003e0ea41aa84a1069a318c26a85b308b200bc2c584390a620c7c1eb83ef170d008605380210036007c250834d0976162c2bc8c8d005f0ea4286837f170e0d841b5831e800b003c04880c5133a0d544cf897d005e266c00289a1196a0e8c2038349094219b43358679006a045c4c38105009a2e8a002c3490942019c4c3840b01ee0e941ac866d0c0a01ec03f800501bd00be4be802f1956267a048ca2f138e002401580910286026c2038b7302fe289a04dc109146613cc0848a33013612845448349196a019c3368c711429050e015800f081632d4096cb730cd619bc0bd8b150bfe04463598cbf0346051c04b81ec82132d640d180790d65026e2798a8e812b00fc35d8473177502460158caa809b12ec1b1812c80930dfc5a84035962a199413f8090801f00246528a33001e130c04a400f8012003c6528035138e0124519815f0bf101264e380350012003c1fe8a05069a12841518a31145203d46728c48806b00240078c3d1455003e007814d145d003e01a8a2b0012329402483490eca207c1888431170e0134014800f01362fbc58d8bde806b002401a8355094204240888a550692207c18881430596270c0a44111801204241aa84a1145228ac0a180fb0692207c18881110e560b2a084c355094227341a4881f0622050c08482ca806b28bc01a814d8d1e271a01ac14d14560024652804906921d9440f831108622e1c026835d0052003c01a414d80120d542508a2f138e28c4514840701f6053451587f5189105361d183490eca050c1b18a0502f20f2a0a4c1110e55050e1a48105103d04f6545817d152d04e64f08183152d04d65458189152d00d6599803502ce08241c2413189e62a2a097c0f9003903a6336867901d104b62b080e8824b12841ab81d700c9048e0cb8a4a823b0a8c0cc411b80f6281208cc34917e50456650810f8a0e0eec282844082130444318410799ee1352082c077188a0192080c351169e224c296807d0b2d03c626f89ac81df138c56940ed89e60f6a074c4070791039e1d28d3a817b129405e40e589e227aa070c4f313b5037e0bd8292809f0d2402e804e81bb06bc29f8c9e81b712845fc40d98afe12ea06bc4a11735007600e87ce815702ac54440cf89e6265a065c0370316027465940c789e62a32062c2fd001102261ab8088817b0ecc0324089876612a4032406d86ae0ea41a7807500da12a4085830b1901013e2508bf6806713a45534009801228b200cc18300fd00260048019009e28ca00cc009011212845e98a3106ae03642c184a71471003e0c9857b1929002600780190012306c51a8bad145e102c1ac80330cd902e60018a468023004461440a780223102052c0111581022e0088c0681070044333407d80221552036c011192101a60088c2e80cf004458f406580220d12021c0c5148d003e0078009077e010a031c4eb14b1010e0018a5d09da297c01980430c1e19743368c57162e0c0417f835907ce068c2238b1114ad00ce06f85a51409003e004800f0bea296a007ca2b001200cc007859100c5003e007800880c7018c0bd8b5f16ea01f41b184051175018e135866d06b2101405240339456018c0198009002228d45148081069a138c0ae8a3701ea281461480bc80c728ac0048a29145e03ec0ae40098012271a019c0090332289c4e38a35145613d40368a3918ce003e3478a2e801b06940064009801e2ca400440258ace102c0454009945a003c004857d001e0064004806300ce019401980fd190e0cb419784ed014e0092033c00f003200245178065140a0b8467e8a2880cb00c434c8a3480c7003c00c800900621a64030ca3509be28da004c00900ca289c0348009945a289c5178061001e006401888070012035a030ca270106019a007c00f0126006600c8988801f289c007809d0062018467080b080c3003c06380611492018c008817d034a01d46208a630172003611f83a7022e306430786170c4e0034073406180c2031e00780cb1a5e004403a8c41017902e60138a04801f289c0078571018d01a604180da801f02e40078069148a28f468c80dd0cd62c5432d8c57162e0f8408981a3088e30e407084d280d3) (ReplayFast.packedGroup 6 0x1766788079005601745b7858500ba0d1c2608ce706e20f7c0798b7080f3113c519406780ce01be50184e317a227f2033ccf1010e27a200ec01d00ce2a6a00eccf113c601bc00e8b8e80df180c58a86b300de06b4575407793ee138c4f9406795de27d40158be280bb101402e8bf906e2235a011c3730045017e5df83de80ab17345c5401d83060072029c40915e100d62048ae6803b03bc56a4001803a000401a89a7000a26b406289a906aa005427684eb152626ac2d6845300b6134201ac001003a26bc0788001003a269c06289a9135e33c427189aa803b002400e8001147500760008035003a00a4002805f148900d600080c9003a30c4021401d813200744e48053005600141de8a4509d6290c187830700aa29041da836d006a21e454383f101fd015600283e3002900764e4801d0172291200eccf10085000600e8001008b03144ce4001803a0004515400b804a28ca000c0010016269401280198186268a005c0051349000600089911862138c4c740018002021c6788003134500060008983069233c44c08cb50cda19ac0058353008a01dc604897b130a2cc424f85390d8e31b2005c97f162a06b40058660800301544c580fb0032180c58a849f035a060c3558001011d01564c18cf11415007602a801c808b0ef40c98c0d0089014e0158783023501161a480bd026601145f0404f86de30d201ac18f16e5007600e8a2a804b00941ab830f060e114c1c0837f00b613443ea85b302b22f1c2484025861e1ac401a401d803a025c0128a37007e0ef400289d50056102c65a8ce916e619b4335866f007603440bd8605162a17fc5eb811b0d66023402980f30566028c0d18113028e02dc09480ea804b28dc004801d004a00ac0c38144804b13ac2768a330d6227aa00ec03900ea019c1d28025001201a454181950e3203cc314801d06c629ec5a78c35009d009603383a500f203040128a5080f30024014840b196a19b433c80e709d60304526406780ce01e450f8005143901e603482b1150501a60028a3480530c3c586842f16ae0d2c03a8307002202240144067940a01e400481850ace040c24e84eb00ce0d2c53f8bb106de0d8c1bb806900fa29da033c30f161a109403384b480f3040c51440678d1a19ca012c0f90049015603c8b00809f0d4c02a4047818a278200ac0b1148a01ec00a80b1008e02b461e804e808f02c400a8009008e104c033809d10f213ac1878a42802b0054058807b00fe102451d8a3f05be0d6433680271a72281203fc015016234fc51d407b8162272400a80b100f610241ac866d0c0a354c4cb407b816201ea027c0c5175a013a03dc04d00cf017c032cca51a31017e2758a42809f13ac561404d818a28f2025c4f3137900f60628aaa806b016c0f4401f82d2216200aca8f09de2ada008c30f08a60d540258306801f060c5b9400d800a139451b4007839a070c42d4005800a01d406284a1000e029c007812315522a5c09d8a8b0022286409e800c8023001c0028075014e009a007c00500ea001c053835106aa307c1d5800f00ca029406d400f800a15c4250800f000a001c03a882b0022029c00a89a1130e265c4cc817d0019005600280750942001c41580111466029c0598a8f003e00fc01080aa802301d41a88c1f06aa029c2508195192a319c5dc8459176d001e0028571001200141a880070022013c0338005000e013c519807b01d9001e0078989000a01d41a88c1f07420d540038b5908a601940d18035032a005464a842d01e615841af83b7061a00f4026887d1436304c558404d81060f3402f8676806b00d40334007800a01d41a88c1f07420d54250804d000e046420080f300fe2a645588105143627bc08b80e30c1d001e0028a33032a031c0028195009a28cc00384f3150e2a3c0978a148107101c518404d800a013451980c700ff001400780cb056228c4079801d1409013603a8351183e06545f9804d022901961aa84a108a62eda027c351094201d41ab806501120654027407d81d21f3a033c07506a2307c1aa84a100cd00d603a8351183e0edc1dc83550942114c5db8b51112615fc01a8c00809f0494027407b86aa128403a8351183e0ec404480d70b5a13440a0845903661434155857f0bd61494449406796b2114c033813f020d019e1aa845306260c342ad822c809f12fc5a38ce6809b00dc07e8718809300fc0e9400786aa128403a8351183e04140808007006b0d5422c8423024e041a00ac07506aa12841a88195183e339c03e84bf0a56165c092818b08022e2400980150776043c1af8d2a802b14ac1aa8c01083a2ff43ea8b990612033407540078692041406c8c00800b003c06284a1000a001c4f0899d002a119401a8c05153d00d601f834d01020a8c5458135171e2eec30181c7010900560628007001e26740028a33002a2a7c0988a3313c204dc09c8b8f0c0a19b41ac84f1009e2aba00ac0c5001e001c4ce8a33000a04c451989e1026e04e404a4007801e001c4be801516b234040d189df005f00b401f8b7f011e183c58a86550cd629946794015800e28cc070800f000e25f45198005007e005401089df005e279403380e4804300b42074015801e001c4be8005007e0ff44e28bfb011e27940d18034800f00141a6800f0942001c2328d01004200544cd8081023900562558005000e)) (q (ReplayFast.packedGroup 5 0xc00081bf013200140068cf1029605a40df81b7000e0e240244011837e056c0ce814b003d00360018aa50006000400280328017000c274800080072624308800b00062a4c00684ed1489000e005800d002a000400c80110c8a044c001401180160324006c00b003202b4005801900022724008800d152500462c28057080a0d641688b748017004400580190002009c00185cd1461004600c800b0276000400c800b017e00440c88a37069e01d40448357075200b4085806d080a1044028830b01a2349c68480168023002c5e7801880170064000800b002617d40408097005a00fc04a802102f62e2c039811305e210943e580110b3a0152008c00509c60042009c00b0002004c4e984eb13aa001427189d68027119401689d10812004a005c001001602042fa8005007e00845808a368017006c000800b13ce00144f440038cea33740018b8a803700041df84eb13a600240008019077e137c4eb845309da276420886450b5a02bc588801b019a06bc542401b8c8a02bc5888d4f01b900660008d31145d004e02c8358802313c457b400b835a00ba001c39b1a42183a000c0031512000c000800b000a291402680c3068e1944187801300360bd45d380108017000c00080c500862f44545400180022a34001c00b0006266a005c003008a000c0058025000a0062005c0030002002c5e8800f931e138c4c9400b801600144dc802509d626da005c00b137226ec6788a228017137c4dd40038012003c002800b154a003c005806300060004007800b15420014229834f06aa01d4594803702162f3c05a81e303b22054269833f09520c2c1668c810786175c35b400b801601a2007c00900060004515800f003a00e40858bd1031601e200ec07118622aca007c01d17a20102001c00f000601a4275803f005600d2005c4eb0015003e00189df008e009400280ba800728ac0048001001e000c51b8bd1010d000e55a8003010e33c455940038046000c51b4035830e2eec5bd849d0d5606ac0d4822301a62c62011c03513c62f4404b89e717aa0dcc027803b07520d1c1a98023178610e421882f7181e022c28686e50df215e402f838f073a0f5c08686e90d920fbc66b8b9e801f0024000800f006a007402984df09d62f445794053805627b4204812c806b007426f84eb17a227fa00ec4df1569003e007801d006a01bc5e8802b00a62dcc0bd805c806b064c57e8371021a048200ec01d0069017603d8358806b27d40158ae7006a04b44f6401d99e2064c43e835900f601da007c01d00ce01745e88a9b0056003c029c05309c6102457a407b8cde17fc3358b150056044203cc0871579) (q (ReplayFast.packedGroup 3 0xc5158a3709c613a40408a268003001c0028a370002001c4e384c300d5001e51a80070bea030c06284df0006000454f8ca5154d001e00380c309de00040328008800f00044e380930062030c05480088007000c03484eb0002000c0048ca51465000e51b800100c2306c0434001800e000c2778000800f001c01e80c5000e00140058aac800f00340038003000226c40df84f51382002c4df804b08a6016c0508014801b001c002800f000e33c40028003000213a44d94007802600340088007000600040148d0e8023001c0018001037e0264006815b033a00441878864800f00340038c310027000c0598000800f) (ReplayFast.packedGroup 0 0x8007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19887 : (runProg 6 (evenMask 217) (s19887,get4 s19887 0) p19887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h18 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6293 u16 16) u18 18) u80 80) u82 82)
  have u89 := (R (R (R (R Z6294 u16 16) u18 18) u80 80) u82 82)
  have u59 := (R (R (R (R Z6295 u16 16) u18 18) u80 80) u82 82)
  have u123 := (R (R (R (R Z6296 u16 16) u18 18) u80 80) u82 82)
  have u40 := (R (R (R (R (R Z7403 u16 16) u18 18) u80 80) u82 82) u104 104)
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u39 := (R u40 (R u37 (R u7 Z1962 7) 37) 40)
  have good : Claims4 f s19887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4616,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1371 27),Z7033,(R u27 Z1371 27),(R u27 Z1371 27)⟩,Z2433,Z3359⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4874 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1540,(R (R Z7485 u16 16) u80 80),Z1540,Z1540⟩,Z2682,Z3775⟩,⟨⟨(R u74 Z704 74),(R Z5198 u36 36),(R u74 Z704 74),(R u74 Z704 74)⟩,(R (R Z1788 u36 36) u39 39),(R u121 Z2931 121),(R Z4048 u8 8)⟩,⟨⟨(R u21 Z1099 21),Z6727,(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2214,Z3196,Z4342⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4676,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z1401 27),Z7385,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u121 Z2529 121),Z3510⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5083,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1566 27),(R (R Z7525 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u101 Z2729 101),Z3859⟩,⟨⟨(R Z773 u80 80),(R Z5376 u36 36),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u37 Z1882 37),(R u57 Z2956 57),Z4116⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z6801 u18 18) u82 82),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,Z2276,(R Z3233 u59 59),Z4436⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4754 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1470 u25 25),(R (R Z7429 u16 16) u80 80),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R Z2591 u82 82),Z3596⟩,⟨⟨(R u74 Z511 74),Z5109,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R Z1629 u16 16),(R (R Z7566 u18 18) u82 82),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R Z2803 u120 120),Z3883⟩,⟨⟨(R u91 Z980 91),Z5474,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u101 Z1902 101),(R (R Z3099 u108 108) u123 123),Z4188⟩,⟨⟨Z1202,Z6882,Z1202,Z1202⟩,Z2341,Z3268,Z4508⟩⟩,⟨⟨⟨Z184,(R Z4799 u8 8),Z184,Z184⟩,⟨Z1513,(R (R Z7455 u16 16) u80 80),Z1513,Z1513⟩,(R Z2644 u123 123),Z3661⟩,⟨⟨(R Z640 u5 5),(R Z5155 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7784,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u56 Z2863 56),(R Z4008 u8 8)⟩,⟨⟨Z1034,Z5705,Z1034,Z1034⟩,Z2112,Z3158,Z4284⟩,⟨⟨Z1238,(R (R Z6950 u18 18) u82 82),Z1238,Z1238⟩,Z2381,Z3302,(R Z4564 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4628,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1381 91),(R (R Z7296 u16 16) u80 80),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u44 (R u40 Z2440 40) 44),Z3378⟩,⟨⟨Z296,(R Z4896 u8 8),Z296,Z296⟩,⟨Z1544,(R (R Z7502 u18 18) u82 82),Z1544,Z1544⟩,Z2689,Z3786⟩,⟨⟨(R u74 Z714 74),Z5283,(R u74 Z714 74),(R u74 Z714 74)⟩,Z1813,(R u121 Z2940 121),Z4064⟩,⟨⟨Z1109,(R (R (R (R Z6779 u16 16) u18 18) u80 80) u82 82),Z1109,Z1109⟩,(R (R Z2221 u108 108) u123 123),Z3200,Z4360⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4688,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z1421 91),(R (R (R (R Z7400 u16 16) u18 18) u80 80) u82 82),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2562,Z3524⟩,⟨⟨(R u74 Z488 74),Z5088,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1580 91),(R (R Z7534 u18 18) u82 82),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u101 Z2740 101),Z3864⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),Z5385,(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,(R u101 Z1889 101),(R u121 Z2976 121),Z4136⟩,⟨⟨(R u21 (R u7 Z1160 7) 21),Z6820,(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,(R u101 Z2304 101),Z3240,Z4448⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4760 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1499 u85 85) u89 89),(R (R Z7435 u16 16) u80 80),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R Z2616 u59 59),Z3615⟩,⟨⟨(R u91 Z544 91),Z5114,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1634,Z7676,Z1634,Z1634⟩,(R u56 Z2813 56),(R Z3974 u8 8)⟩,⟨⟨Z995,Z5492,Z995,Z995⟩,(R u101 Z1937 101),(R (R Z3103 u108 108) u123 123),(R Z4216 u36 36)⟩,⟨⟨(R u56 Z1210 56),(R (R Z6934 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R Z2350 u38 38),(R u56 Z3275 56),Z4524⟩⟩,⟨⟨⟨Z188,(R Z4806 u8 8),Z188,Z188⟩,⟨Z1519,(R (R Z7459 u16 16) u80 80),Z1519,Z1519⟩,Z2649,Z3670⟩,⟨⟨Z647,Z5165,Z647,Z647⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7836,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u56 (R u40 Z2869 40) 56),(R Z4018 u8 8)⟩,⟨⟨(R Z1038 u82 82),(R Z5774 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u44 Z2131 44),Z3179,Z4296⟩,⟨⟨Z1248,(R (R Z6957 u18 18) u82 82),Z1248,Z1248⟩,Z2392,(R Z3311 u120 120),(R Z4580 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4648,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7304 u16 16) u80 80),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2464,Z3385⟩,⟨⟨(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),Z5067,(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z324 u5 5) 7) u8 8) u39 39)⟩,⟨Z1551,(R (R Z7509 u18 18) u82 82),Z1551,Z1551⟩,(R Z2696 u120 120),Z3826⟩,⟨⟨(R Z721 u80 80),Z5318,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1848,(R u57 Z2947 57),(R Z4084 u36 36)⟩,⟨⟨Z1135,(R (R Z6790 u16 16) u80 80),Z1135,Z1135⟩,(R u44 Z2227 44),Z3204,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4704,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1425 91),(R (R (R (R Z7406 u16 16) u18 18) u80 80) u82 82),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2573,Z3566⟩,⟨⟨(R u74 Z499 74),Z5095,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1590 91),(R (R Z7552 u18 18) u82 82),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2768 56),Z3874⟩,⟨⟨(R u27 Z954 27),Z5403,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1893 101),(R u121 Z2980 121),Z4156⟩,⟨⟨Z1183,Z6845,Z1183,Z1183⟩,(R u101 Z2313 101),Z3247,Z4468⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4765 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1503,(R (R Z7442 u16 16) u80 80),Z1503,Z1503⟩,Z2624,Z3620⟩,⟨⟨Z565,Z5135,Z565,Z565⟩,⟨Z1650,Z7685,Z1650,Z1650⟩,(R Z2853 u120 120),(R Z3982 u8 8)⟩,⟨⟨(R Z1013 u18 18),Z5579,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u101 Z1941 101),(R u57 Z3118 57),Z4254⟩,⟨⟨(R u56 Z1219 56),(R (R Z6941 u16 16) u80 80),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2368,(R u56 Z3282 56),Z4532⟩⟩,⟨⟨⟨Z192,(R Z4811 u8 8),Z192,Z192⟩,⟨Z1529,(R (R Z7476 u16 16) u80 80),Z1529,Z1529⟩,(R u56 Z2658 56),Z3692⟩,⟨⟨Z670,Z5180,Z670,Z670⟩,⟨(R (R Z1735 u36 36) u38 38),Z7843,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u56 (R u40 Z2876 40) 56),(R Z4026 u8 8)⟩,⟨⟨(R u21 Z1044 21),Z5814,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z2160,Z3184,Z4314⟩,⟨⟨(R Z1253 u120 120),Z7006,(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2415,(R Z3316 u120 120),Z4594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z1397 27),(R (R Z7311 u18 18) u82 82),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2488,Z3446⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z5076,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1559 27),(R (R Z7516 u18 18) u82 82),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2700,Z3835⟩,⟨⟨Z740,(R Z5353 u36 36),Z740,Z740⟩,(R (R Z1866 u104 104) u108 108),(R u57 Z2951 57),Z4098⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6795 u18 18) u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u44 Z2235 44),Z3208,Z4416⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4730,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1429 91),(R (R (R (R Z7410 u16 16) u18 18) u80 80) u82 82),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2584,Z3579⟩,⟨⟨(R u74 Z507 74),Z5101,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1597 91),(R (R Z7560 u18 18) u82 82),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2797,Z3879⟩,⟨⟨(R u91 Z971 91),Z5416,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1897 101),(R u44 Z3069 44),Z4178⟩,⟨⟨(R (R Z1198 u71 71) u85 85),Z6871,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u101 Z2322 101),(R Z3263 u123 123),Z4490⟩⟩,⟨⟨⟨Z176,(R Z4784 u8 8),Z176,Z176⟩,⟨Z1509,(R (R Z7449 u16 16) u80 80),Z1509,Z1509⟩,Z2632,Z3641⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5148 u36 36),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1656 u80 80),Z7762,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R Z2857 u120 120),(R Z3992 u8 8)⟩,⟨⟨Z1022,Z5677,Z1022,Z1022⟩,(R u40 (R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39) 40),(R u121 Z3138 121),Z4268⟩,⟨⟨Z1230,(R (R Z6945 u16 16) u80 80),Z1230,Z1230⟩,Z2377,Z3294,Z4548⟩⟩,⟨⟨⟨Z247,(R (R Z4861 u8 8) u36 36),Z247,Z247⟩,⟨Z1535,(R (R Z7480 u16 16) u80 80),Z1535,Z1535⟩,Z2675,Z3743⟩,⟨⟨Z681,Z5185,Z681,Z681⟩,⟨Z1762,Z7849,Z1762,Z1762⟩,(R u57 Z2915 57),(R Z4038 u8 8)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5866,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R Z2164 u108 108),Z3192,Z4328⟩,⟨⟨(R u74 Z1352 74),Z7028,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2429,Z3341,Z4604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4620,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z7034,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2434,Z3372⟩,⟨⟨Z287,(R Z4876 u8 8),Z287,Z287⟩,⟨Z1541,(R (R Z7486 u16 16) u80 80),Z1541,Z1541⟩,Z2683,Z3776⟩,⟨⟨Z705,Z5205,Z705,Z705⟩,Z1799,(R u121 Z2932 121),Z4052⟩,⟨⟨(R u21 Z1103 21),Z6728,(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R (R Z2217 u108 108) u123 123),Z3197,Z4346⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u27 Z1402 27),Z7392,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2537,Z3512⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5085,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1570 27),(R (R Z7526 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u101 Z2732 101),Z3860⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R Z5377 u36 36),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,(R u37 Z1883 37),(R u121 Z2973 121),Z4120⟩,⟨⟨Z1148,(R (R Z6803 u18 18) u82 82),Z1148,Z1148⟩,(R u37 Z2278 37),(R Z3234 u59 59),Z4440⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4756 u8 8),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7430 u16 16) u80 80),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R Z2592 u82 82),Z3603⟩,⟨⟨(R u27 Z518 27),Z5110,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1630 u16 16),Z7656,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R Z2805 u120 120),Z3884⟩,⟨⟨(R u91 Z982 91),Z5478,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1903 101),(R Z3100 u123 123),Z4192⟩,⟨⟨(R u56 Z1205 56),(R (R Z6917 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,Z2342,(R u56 Z3269 56),Z4512⟩⟩,⟨⟨⟨Z185,(R Z4801 u8 8),Z185,Z185⟩,⟨Z1515,(R (R Z7456 u16 16) u80 80),Z1515,Z1515⟩,(R Z2646 u123 123),Z3663⟩,⟨⟨(R Z642 u5 5),Z5159,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7788,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u56 (R u40 Z2865 40) 56),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨Z1035,(R Z5754 u36 36),Z1035,Z1035⟩,Z2117,Z3172,Z4288⟩,⟨⟨Z1239,(R (R Z6953 u18 18) u82 82),Z1239,Z1239⟩,Z2382,Z3303,(R Z4566 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1387 91),(R (R Z7298 u16 16) u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u44 (R u40 Z2446 40) 44),Z3380⟩,⟨⟨Z298,Z5059,Z298,Z298⟩,⟨Z1545,(R (R Z7503 u18 18) u82 82),Z1545,Z1545⟩,Z2693,Z3787⟩,⟨⟨(R u74 Z715 74),Z5305,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1814,(R u121 Z2942 121),Z4072⟩,⟨⟨Z1110,(R (R Z6782 u16 16) u80 80),Z1110,Z1110⟩,(R Z2222 u123 123),Z3201,Z4364⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1422 91),(R (R (R (R Z7401 u16 16) u18 18) u80 80) u82 82),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2563 u18 18),Z3525⟩,⟨⟨(R u74 Z496 74),Z5090,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1584 91),(R (R Z7536 u18 18) u82 82),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2753,Z3866⟩,⟨⟨Z936,Z5387,Z936,Z936⟩,(R u101 Z1890 101),(R u121 Z2977 121),(R Z4150 u36 36)⟩,⟨⟨(R u21 (R u7 Z1162 7) 21),Z6825,(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,(R u101 Z2307 101),Z3241,Z4452⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4761 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1500,(R (R Z7438 u16 16) u80 80),Z1500,Z1500⟩,(R Z2619 u59 59),Z3616⟩,⟨⟨(R u91 Z548 91),(R Z5128 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1636,Z7679,Z1636,Z1636⟩,(R u56 Z2815 56),(R Z3976 u8 8)⟩,⟨⟨Z1008,Z5508,Z1008,Z1008⟩,(R u101 Z1938 101),Z3105,Z4224⟩,⟨⟨Z1212,(R (R Z6935 u16 16) u80 80),Z1212,Z1212⟩,(R Z2351 u38 38),(R u56 Z3278 56),Z4526⟩⟩,⟨⟨⟨Z189,(R Z4807 u8 8),Z189,Z189⟩,⟨Z1524,(R (R Z7460 u16 16) u80 80),Z1524,Z1524⟩,Z2651,Z3689⟩,⟨⟨Z665,Z5171,Z665,Z665⟩,⟨Z1712,Z7838,Z1712,Z1712⟩,(R u56 (R u40 Z2871 40) 56),(R Z4020 u8 8)⟩,⟨⟨(R Z1039 u82 82),(R Z5776 u36 36),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2148,Z3180,Z4304⟩,⟨⟨(R Z1249 u120 120),(R (R Z6958 u18 18) u82 82),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2401,(R Z3312 u120 120),(R Z4584 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4650,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1394,(R (R Z7305 u16 16) u80 80),Z1394,Z1394⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3390⟩,⟨⟨Z391,Z5072,Z391,Z391⟩,⟨Z1553,(R (R Z7511 u18 18) u82 82),Z1553,Z1553⟩,Z2697,Z3828⟩,⟨⟨Z724,Z5331,Z724,Z724⟩,Z1854,(R u57 Z2948 57),Z4088⟩,⟨⟨Z1136,(R (R Z6791 u16 16) u80 80),Z1136,Z1136⟩,(R u44 Z2229 44),Z3205,Z4398⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4708,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z1426 91),(R (R (R (R Z7407 u16 16) u18 18) u80 80) u82 82),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2578,Z3568⟩,⟨⟨(R u74 Z501 74),Z5097,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1591 91),(R (R Z7554 u18 18) u82 82),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2771,Z3875⟩,⟨⟨(R u91 Z964 91),Z5405,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1894 101),(R u121 Z2981 121),Z4160⟩,⟨⟨(R (R Z1195 u71 71) u85 85),Z6846,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u101 Z2316 101),Z3251,Z4472⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4766 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1504,(R (R Z7444 u16 16) u80 80),Z1504,Z1504⟩,Z2626,Z3632⟩,⟨⟨(R u44 Z574 44),Z5136,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1653 u80 80),Z7719,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R Z2854 u120 120),(R Z3984 u8 8)⟩,⟨⟨Z1014,Z5584,Z1014,Z1014⟩,(R u101 Z1995 101),(R u121 Z3132 121),Z4256⟩,⟨⟨(R Z1222 u8 8),(R (R Z6942 u16 16) u80 80),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2371,(R u56 Z3284 56),Z4536⟩⟩,⟨⟨⟨Z193,(R Z4812 u8 8),Z193,Z193⟩,⟨Z1530,(R (R Z7477 u16 16) u80 80),Z1530,Z1530⟩,(R u56 Z2660 56),Z3694⟩,⟨⟨Z671,Z5181,Z671,Z671⟩,⟨Z1752,Z7844,Z1752,Z1752⟩,(R u56 (R u40 Z2878 40) 56),(R Z4028 u8 8)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5815,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u74 Z2161 74),Z3186,Z4316⟩,⟨⟨Z1307,Z7023,Z1307,Z1307⟩,Z2418,Z3322,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4668,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z1398 27),(R (R Z7314 u18 18) u82 82),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u57 Z2490 57),Z3447⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u104 104),(R Z5078 u36 36),(R (R (R Z403 u71 71) u80 80) u104 104),(R (R (R Z403 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1560 27),(R (R Z7519 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u37 Z2703 37),Z3837⟩,⟨⟨Z766,Z5354,Z766,Z766⟩,(R Z1867 u104 104),(R u57 Z2952 57),Z4100⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z6796 u18 18) u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,(R u44 Z2236 44),Z3209,Z4424⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4732,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u91 Z1430 91),(R (R Z7424 u16 16) u80 80),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2588,Z3589⟩,⟨⟨(R u74 Z508 74),(R Z5105 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1598 91),(R (R Z7563 u18 18) u82 82),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2800 u120 120),Z3880⟩,⟨⟨(R u91 Z973 91),(R Z5421 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1898 101),(R Z3074 u59 59),Z4180⟩,⟨⟨(R Z1199 u71 71),Z6872,(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2325,Z3264,Z4492⟩⟩,⟨⟨⟨Z178,(R Z4785 u8 8),Z178,Z178⟩,⟨Z1510,(R (R Z7450 u16 16) u80 80),Z1510,Z1510⟩,Z2639,Z3642⟩,⟨⟨Z618,(R Z5150 u36 36),Z618,Z618⟩,⟨(R Z1657 u80 80),Z7763,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2858,(R Z3996 u8 8)⟩,⟨⟨Z1025,Z5678,Z1025,Z1025⟩,(R u57 Z2067 57),(R u121 Z3143 121),Z4272⟩,⟨⟨Z1232,(R (R Z6947 u18 18) u82 82),Z1232,Z1232⟩,Z2378,Z3296,Z4552⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4863 u8 8) u36 36),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1537,(R (R Z7481 u16 16) u80 80),Z1537,Z1537⟩,Z2676,Z3746⟩,⟨⟨Z691,Z5190,Z691,Z691⟩,⟨Z1763,Z7850,Z1763,Z1763⟩,(R u57 Z2916 57),(R Z4040 u8 8)⟩,⟨⟨Z1095,Z6715,Z1095,Z1095⟩,Z2170,Z3193,(R Z4332 u36 36)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7030,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2430,Z3351,Z4610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4624,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z7293 u16 16) u18 18) u80 80) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2435,Z3373⟩,⟨⟨Z294,(R Z4886 u8 8),Z294,Z294⟩,⟨Z1542,(R (R Z7487 u16 16) u80 80),Z1542,Z1542⟩,Z2687,Z3780⟩,⟨⟨Z706,Z5233,Z706,Z706⟩,Z1801,(R u121 Z2933 121),Z4056⟩,⟨⟨(R u21 Z1104 21),Z6730,(R u21 Z1104 21),(R u21 Z1104 21)⟩,(R (R Z2219 u108 108) u123 123),Z3198,Z4348⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z1403 27),Z7394,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2541,Z3517⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5086,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1571 27),(R (R Z7528 u18 18) u82 82),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u101 Z2734 101),Z3861⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z5379 u36 36),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,(R u37 Z1885 37),(R u121 Z2974 121),Z4126⟩,⟨⟨(R u21 (R u7 Z1151 7) 21),(R (R Z6804 u18 18) u82 82),(R u21 (R u7 Z1151 7) 21),(R u21 (R u7 Z1151 7) 21)⟩,(R u37 Z2285 37),(R Z3236 u59 59),Z4444⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4758 u8 8) u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7431 u16 16) u80 80),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R Z2593 u82 82),Z3613⟩,⟨⟨(R u27 Z522 27),Z5112,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1631 u16 16),Z7657,(R Z1631 u16 16),(R Z1631 u16 16)⟩,Z2806,Z3886⟩,⟨⟨Z985,Z5479,Z985,Z985⟩,(R u101 Z1904 101),(R (R Z3101 u108 108) u123 123),Z4196⟩,⟨⟨Z1206,(R (R Z6918 u18 18) u82 82),Z1206,Z1206⟩,Z2345,(R u56 Z3272 56),(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z186,(R (R Z4803 u8 8) u36 36),Z186,Z186⟩,⟨Z1516,(R (R Z7457 u16 16) u80 80),Z1516,Z1516⟩,Z2647,Z3666⟩,⟨⟨(R Z643 u5 5),Z5162,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7794,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 (R u40 Z2867 40) 56),(R Z4014 u8 8)⟩,⟨⟨(R Z1036 u82 82),(R Z5759 u36 36),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u44 Z2119 44),Z3174,Z4290⟩,⟨⟨Z1241,(R (R Z6954 u18 18) u82 82),Z1241,Z1241⟩,Z2388,Z3306,(R Z4568 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4640,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z1388 91),(R (R Z7301 u16 16) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u40 Z2449 40),Z3382⟩,⟨⟨(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),Z5065,(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z322 u5 5) 7) u8 8) u39 39)⟩,⟨Z1546,(R (R Z7506 u18 18) u82 82),Z1546,Z1546⟩,(R Z2694 u120 120),Z3816⟩,⟨⟨(R u74 Z716 74),Z5312,(R u74 Z716 74),(R u74 Z716 74)⟩,Z1817,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4076⟩,⟨⟨Z1111,(R (R Z6787 u16 16) u80 80),Z1111,Z1111⟩,(R u44 Z2224 44),Z3202,Z4368⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4692,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1423 91),(R (R (R (R Z7402 u16 16) u18 18) u80 80) u82 82),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2568,Z3545⟩,⟨⟨(R u74 Z497 74),(R Z5092 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1585 91),(R (R Z7537 u18 18) u82 82),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2764 56),Z3868⟩,⟨⟨(R u27 Z941 27),Z5388,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1891 101),(R u121 Z2978 121),(R Z4152 u36 36)⟩,⟨⟨(R u21 (R u7 Z1164 7) 21),Z6826,(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,(R u101 Z2310 101),Z3245,Z4460⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4762 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1501,(R (R Z7440 u16 16) u80 80),Z1501,Z1501⟩,Z2621,Z3617⟩,⟨⟨(R u91 Z557 91),Z5129,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1641,Z7682,Z1641,Z1641⟩,Z2824,(R Z3978 u8 8)⟩,⟨⟨(R Z1011 u18 18),Z5530,(R Z1011 u18 18),(R Z1011 u18 18)⟩,(R u101 Z1939 101),(R u57 Z3106 57),Z4244⟩,⟨⟨(R u56 Z1214 56),(R (R Z6936 u16 16) u80 80),(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R Z2353 u38 38),(R u56 Z3279 56),Z4528⟩⟩,⟨⟨⟨Z190,(R Z4808 u8 8),Z190,Z190⟩,⟨Z1527,(R (R Z7474 u16 16) u80 80),Z1527,Z1527⟩,(R u56 Z2652 56),Z3690⟩,⟨⟨Z666,Z5176,Z666,Z666⟩,⟨(R (R Z1733 u36 36) u38 38),Z7839,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u56 (R u40 Z2873 40) 56),(R Z4022 u8 8)⟩,⟨⟨Z1040,(R Z5780 u36 36),Z1040,Z1040⟩,(R u74 Z2150 74),Z3181,Z4308⟩,⟨⟨(R Z1250 u120 120),Z6971,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R Z2406 u39 39),(R Z3314 u120 120),(R Z4588 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4662,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z1395 27),(R (R Z7308 u18 18) u82 82),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3441⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z5073,(R (R Z400 u71 71) u80 80),(R (R Z400 u71 71) u80 80)⟩,⟨(R u27 Z1554 27),(R (R Z7512 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2698 u120 120),Z3829⟩,⟨⟨Z737,Z5338,Z737,Z737⟩,Z1860,(R u57 Z2949 57),Z4092⟩,⟨⟨Z1137,(R (R Z6792 u16 16) u80 80),Z1137,Z1137⟩,(R u44 Z2230 44),Z3206,Z4400⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1427 91),(R (R (R (R Z7408 u16 16) u18 18) u80 80) u82 82),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2579,Z3570⟩,⟨⟨(R u74 Z504 74),Z5099,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1592 91),(R (R Z7555 u18 18) u82 82),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2778 u38 38),Z3876⟩,⟨⟨(R u91 Z967 91),Z5409,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1895 101),(R u121 Z2982 121),Z4162⟩,⟨⟨(R Z1196 u85 85),Z6853,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u101 Z2317 101),(R Z3259 u123 123),(R Z4476 u36 36)⟩⟩,⟨⟨⟨Z172,(R Z4767 u8 8),Z172,Z172⟩,⟨Z1505,(R (R Z7447 u16 16) u80 80),Z1505,Z1505⟩,Z2627,Z3633⟩,⟨⟨(R u74 Z593 74),Z5137,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1654,Z7721,Z1654,Z1654⟩,(R Z2855 u120 120),(R Z3988 u8 8)⟩,⟨⟨(R Z1015 u18 18),Z5586,(R Z1015 u18 18),(R Z1015 u18 18)⟩,(R u101 Z1996 101),(R u121 Z3136 121),Z4258⟩,⟨⟨Z1228,(R (R Z6943 u16 16) u80 80),Z1228,Z1228⟩,Z2374,Z3291,Z4542⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4820 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1531,(R (R Z7478 u16 16) u80 80),Z1531,Z1531⟩,Z2662,Z3696⟩,⟨⟨Z679,Z5182,Z679,Z679⟩,⟨Z1760,Z7846,Z1760,Z1760⟩,(R u56 (R u40 Z2879 40) 56),(R Z4030 u8 8)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5816,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u74 Z2162 74),Z3187,Z4320⟩,⟨⟨(R (R Z1330 u10 10) u25 25),Z7024,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,Z2420,Z3326,Z4598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4672,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1399 27),(R (R Z7317 u18 18) u82 82),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u121 Z2516 121),Z3508⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u104 104),Z5079,(R (R (R Z404 u71 71) u80 80) u104 104),(R (R (R Z404 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1564 27),(R (R Z7521 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u37 (R u21 Z2710 21) 37),Z3854⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z5361,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,(R Z1868 u108 108),(R u57 Z2953 57),Z4104⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R Z6797 u18 18) u82 82),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,(R u44 Z2239 44),Z3210,Z4428⟩⟩,⟨⟨⟨Z88,(R Z4752 u8 8),Z88,Z88⟩,⟨Z1447,(R (R Z7425 u16 16) u80 80),Z1447,Z1447⟩,(R Z2589 u82 82),Z3591⟩,⟨⟨(R u74 Z509 74),Z5106,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1606,(R (R Z7564 u18 18) u82 82),Z1606,Z1606⟩,(R Z2801 u120 120),Z3881⟩,⟨⟨(R u91 Z977 91),Z5445,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1899 101),Z3089,Z4182⟩,⟨⟨(R (R Z1200 u71 71) u85 85),Z6878,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2329,Z3265,Z4496⟩⟩,⟨⟨⟨Z181,(R Z4788 u8 8),Z181,Z181⟩,⟨Z1511,(R (R Z7451 u16 16) u80 80),Z1511,Z1511⟩,(R Z2641 u123 123),Z3644⟩,⟨⟨Z621,(R Z5151 u36 36),Z621,Z621⟩,⟨(R Z1658 u80 80),Z7764,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u56 Z2861 56),(R Z4000 u8 8)⟩,⟨⟨Z1032,Z5679,Z1032,Z1032⟩,(R u121 Z2093 121),(R u121 Z3144 121),(R Z4276 u36 36)⟩,⟨⟨Z1233,(R (R Z6948 u18 18) u82 82),Z1233,Z1233⟩,Z2379,Z3297,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4869 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1538,(R (R Z7483 u16 16) u80 80),Z1538,Z1538⟩,Z2677,Z3750⟩,⟨⟨(R u74 Z702 74),Z5191,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1765,Z7852,Z1765,Z1765⟩,(R u57 Z2923 57),(R Z4042 u8 8)⟩,⟨⟨(R u21 Z1097 21),(R (R Z6717 u18 18) u82 82),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R u44 Z2175 44),Z3194,Z4334⟩,⟨⟨(R u27 Z1363 27),Z7031,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2431,Z3352,Z4612⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4626,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1380 91),(R (R Z7295 u16 16) u80 80),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u40 Z2437 40),Z3375⟩,⟨⟨Z295,(R Z4887 u8 8),Z295,Z295⟩,⟨Z1543,(R (R Z7501 u18 18) u82 82),Z1543,Z1543⟩,Z2688,Z3784⟩,⟨⟨Z707,Z5282,Z707,Z707⟩,Z1812,(R u121 Z2939 121),Z4060⟩,⟨⟨(R u21 Z1105 21),(R (R Z6765 u18 18) u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R (R Z2220 u108 108) u123 123),Z3199,Z4358⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4686,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z1404 27),(R (R (R (R Z7399 u16 16) u18 18) u80 80) u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2553,Z3519⟩,⟨⟨(R u74 Z486 74),Z5087,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1572 27),(R (R Z7529 u18 18) u82 82),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u101 Z2738 101),Z3862⟩,⟨⟨(R u65 Z872 65),(R Z5380 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R u121 Z2975 121),Z4128⟩,⟨⟨(R u21 Z1152 21),Z6819,(R u21 Z1152 21),(R u21 Z1152 21)⟩,(R u37 Z2291 37),Z3239,Z4446⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4759 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7432 u16 16) u80 80),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2594,Z3614⟩,⟨⟨(R u27 Z531 27),Z5113,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1632 u16 16),Z7675,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u56 Z2811 56),Z3963⟩,⟨⟨Z989,Z5480,Z989,Z989⟩,(R u101 Z1936 101),(R (R Z3102 u108 108) u123 123),Z4204⟩,⟨⟨(R u56 Z1208 56),(R (R (R (R Z6932 u16 16) u18 18) u80 80) u82 82),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2348,(R u56 Z3273 56),Z4520⟩⟩,⟨⟨⟨Z187,(R Z4804 u8 8),Z187,Z187⟩,⟨Z1518,(R (R Z7458 u16 16) u80 80),Z1518,Z1518⟩,(R u56 Z2648 56),Z3668⟩,⟨⟨(R Z644 u5 5),Z5163,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7834,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u56 Z2868 56),(R Z4016 u8 8)⟩,⟨⟨(R Z1037 u82 82),(R Z5772 u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u44 Z2128 44),Z3178,Z4292⟩,⟨⟨Z1244,(R (R Z6956 u18 18) u82 82),Z1244,Z1244⟩,Z2389,Z3309,(R Z4572 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4644,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1390 91),(R (R Z7303 u16 16) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u44 (R u40 Z2452 40) 44),Z3384⟩,⟨⟨(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),Z5066,(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39),(R (R (R u7 (R Z323 u5 5) 7) u8 8) u39 39)⟩,⟨Z1547,(R (R Z7507 u18 18) u82 82),Z1547,Z1547⟩,(R Z2695 u120 120),Z3823⟩,⟨⟨Z717,(R Z5317 u36 36),Z717,Z717⟩,Z1847,Z2946,Z4080⟩,⟨⟨Z1115,(R (R Z6789 u16 16) u80 80),Z1115,Z1115⟩,(R u44 Z2226 44),Z3203,Z4372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4700,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1424 91),(R (R (R (R Z7405 u16 16) u18 18) u80 80) u82 82),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2570,Z3564⟩,⟨⟨(R u74 Z498 74),Z5093,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1586 91),(R (R Z7538 u18 18) u82 82),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2766 56),Z3873⟩,⟨⟨(R u27 Z945 27),Z5389,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u101 Z1892 101),(R u121 Z2979 121),Z4154⟩,⟨⟨Z1181,Z6827,Z1181,Z1181⟩,(R u101 Z2311 101),Z3246,Z4464⟩⟩,⟨⟨⟨Z141,(R Z4763 u8 8),Z141,Z141⟩,⟨Z1502,(R (R Z7441 u16 16) u80 80),Z1502,Z1502⟩,Z2623,Z3619⟩,⟨⟨Z560,Z5132,Z560,Z560⟩,⟨Z1647,Z7683,Z1647,Z1647⟩,Z2850,(R Z3980 u8 8)⟩,⟨⟨(R Z1012 u18 18),Z5556,(R Z1012 u18 18),(R Z1012 u18 18)⟩,(R u101 Z1940 101),(R u57 Z3112 57),Z4248⟩,⟨⟨(R u56 Z1216 56),(R (R Z6940 u16 16) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,Z2367,(R u56 Z3281 56),Z4530⟩⟩,⟨⟨⟨Z191,(R Z4810 u8 8),Z191,Z191⟩,⟨Z1528,(R (R Z7475 u16 16) u80 80),Z1528,Z1528⟩,(R u56 Z2654 56),Z3691⟩,⟨⟨Z669,Z5177,Z669,Z669⟩,⟨(R (R Z1734 u36 36) u38 38),Z7840,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u56 (R u40 Z2875 40) 56),(R Z4024 u8 8)⟩,⟨⟨(R Z1041 u82 82),Z5808,(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u74 Z2152 74),Z3182,Z4312⟩,⟨⟨(R Z1252 u120 120),Z6979,(R Z1252 u120 120),(R Z1252 u120 120)⟩,Z2414,(R Z3315 u120 120),Z4592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4664,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z1396 27),(R (R Z7310 u18 18) u82 82),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3443⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),Z5074,(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1558 27),(R (R Z7513 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2699 u120 120),Z3830⟩,⟨⟨(R u7 Z739 7),Z5350,(R u7 Z739 7),(R u7 Z739 7)⟩,(R (R Z1865 u104 104) u108 108),(R u57 Z2950 57),Z4096⟩,⟨⟨Z1141,(R (R Z6794 u18 18) u82 82),Z1141,Z1141⟩,(R u44 Z2233 44),Z3207,Z4412⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4728,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z1428 91),(R (R (R (R Z7409 u16 16) u18 18) u80 80) u82 82),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2581,Z3572⟩,⟨⟨(R u74 Z506 74),Z5100,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1596 91),(R (R Z7558 u18 18) u82 82),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2784,Z3877⟩,⟨⟨(R u91 Z970 91),Z5410,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u101 Z1896 101),Z3052,Z4166⟩,⟨⟨(R (R Z1197 u71 71) u85 85),Z6870,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,(R u101 Z2320 101),(R Z3260 u123 123),Z4484⟩⟩,⟨⟨⟨Z175,(R Z4769 u8 8),Z175,Z175⟩,⟨Z1507,(R (R Z7448 u16 16) u80 80),Z1507,Z1507⟩,Z2630,Z3635⟩,⟨⟨(R u74 Z605 74),(R Z5138 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1655 u80 80),Z7727,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R Z2856 u120 120),(R Z3990 u8 8)⟩,⟨⟨Z1021,(R Z5670 u36 36),Z1021,Z1021⟩,(R u101 Z1998 101),(R u121 Z3137 121),Z4264⟩,⟨⟨Z1229,(R (R Z6944 u16 16) u80 80),Z1229,Z1229⟩,Z2376,Z3293,Z4544⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4824 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1534,(R (R Z7479 u16 16) u80 80),Z1534,Z1534⟩,(R u56 Z2665 56),Z3742⟩,⟨⟨Z680,Z5184,Z680,Z680⟩,⟨Z1761,Z7848,Z1761,Z1761⟩,(R u56 Z2881 56),(R Z4032 u8 8)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5854,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u74 Z2163 74),Z3188,Z4324⟩,⟨⟨(R (R (R Z1331 u10 10) u18 18) u25 25),Z7025,(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,Z2427,Z3339,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1400 27),(R (R Z7318 u18 18) u82 82),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u121 Z2523 121),Z3509⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z5082,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u27 Z1565 27),(R (R Z7522 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u37 (R u21 Z2716 21) 37),Z3858⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z5374 u36 36),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,(R (R Z1870 u104 104) u108 108),(R u57 Z2954 57),Z4112⟩,⟨⟨(R Z1145 u85 85),(R (R Z6800 u18 18) u82 82),(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u44 Z2242 44),Z3211,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4753 u8 8),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u21 Z1455 21),(R (R Z7428 u16 16) u80 80),(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R Z2590 u82 82),Z3593⟩,⟨⟨(R u74 Z510 74),Z5107,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1628,(R (R Z7565 u18 18) u82 82),Z1628,Z1628⟩,(R Z2802 u120 120),Z3882⟩,⟨⟨(R u91 Z979 91),Z5452,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u101 Z1901 101),Z3096,Z4184⟩,⟨⟨Z1201,Z6881,Z1201,Z1201⟩,Z2330,(R u56 Z3266 56),Z4504⟩⟩,⟨⟨⟨Z182,(R (R Z4789 u8 8) u36 36),Z182,Z182⟩,⟨Z1512,(R (R Z7452 u16 16) u80 80),Z1512,Z1512⟩,(R Z2642 u123 123),Z3645⟩,⟨⟨Z628,(R Z5154 u36 36),Z628,Z628⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7765,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u56 (R u40 Z2862 40) 56),(R Z4004 u8 8)⟩,⟨⟨Z1033,Z5700,Z1033,Z1033⟩,(R u121 Z2102 121),Z3155,Z4280⟩,⟨⟨Z1235,(R (R Z6949 u18 18) u82 82),Z1235,Z1235⟩,Z2380,Z3300,(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4871 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1539,(R (R Z7484 u16 16) u80 80),Z1539,Z1539⟩,Z2681,Z3756⟩,⟨⟨(R u74 Z703 74),Z5192,(R u74 Z703 74),(R u74 Z703 74)⟩,(R (R Z1787 u36 36) u39 39),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R Z4044 u8 8)⟩,⟨⟨(R u21 Z1098 21),Z6726,(R u21 Z1098 21),(R u21 Z1098 21)⟩,Z2207,Z3195,Z4336⟩,⟨⟨(R u27 Z1364 27),Z7032,(R u27 Z1364 27),(R u27 Z1364 27)⟩,Z2432,Z3353,Z4614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19887 ok19887)
