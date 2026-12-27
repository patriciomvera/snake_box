import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s22866 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150593959243499175976) (lf 57349) (lf 57349)) (node (lf 6912598055) (lf 9445732852826087604256) (lf 6912598055) (lf 6912598055)) (lf 1744981) (lf 140204578824415)) (node (node (lf 1155085) (lf 12013649934) (lf 1155085) (lf 1155085)) (lf 35737416622125) (lf 140202699612319) (lf 3359007)) (node (node (lf 14429659287) (lf 17181892736) (lf 14429659287) (lf 14429659287)) (lf 16711622809) (lf 1941739) (lf 3293533)) (node (node (lf 88521357582479) (lf 693632412638461966) (lf 88521357582479) (lf 88521357582479)) (lf 811075) (lf 8389566517) (lf 1008892088102420508))) (node (node (node (lf 1204357) (lf 131956831207468) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218145828) (lf 122056797306916) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 16711868629) (lf 70926620958785)) (node (node (lf 96216999387271) (lf 135800424103968) (lf 96216999387271) (lf 96216999387271)) (lf 417827) (lf 6510223393) (lf 3359023)) (node (node (lf 10268893321) (lf 90169080578056) (lf 10268893321) (lf 10268893321)) (lf 16980074653) (lf 1135039063399416012) (lf 3539303)) (node (node (lf 35736342749209) (lf 1152999578522927118) (lf 35736342749209) (lf 35736342749209)) (lf 180325276262408) (lf 2089207) (lf 1008923973939626070))) (node (node (node (lf 11074117765) (lf 1135039060915486792) (lf 11074117765) (lf 11074117765)) (node (lf 15704998062) (lf 140749300564016) (lf 15704998062) (lf 15704998062)) (lf 1117015867253129368) (lf 3162371)) (node (node (lf 97316510998665) (lf 12013928496) (lf 97316510998665) (lf 97316510998665)) (lf 1564857) (lf 15369789603) (lf 3350935)) (node (node (lf 981886983952629915) (lf 639588118269378572) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953575611) (lf 9372022478413690945710) (lf 3539315)) (node (node (lf 123705863905425) (lf 792718202181648410) (lf 123705863905425) (lf 123705863905425)) (lf 128657491869900) (lf 8255266875) (lf 8264852999531353325596))) (node (node (node (lf 9740061028098481635332) (lf 1062947927477813256) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12819243183) (lf 15838576720) (lf 12819243183) (lf 12819243183)) (lf 8389402653) (lf 3211535)) (node (node (lf 5704491027) (lf 122057803939920) (lf 5704491027) (lf 5704491027)) (lf 8120639541) (lf 13208400242012121219110) (lf 3178833)) (node (node (lf 10805813389) (lf 8707655913298387664908) (lf 10805813389) (lf 10805813389)) (lf 11806492703664705503264) (lf 2056437) (lf 123154966773771)) (node (node (lf 29140078370853) (lf 90170691190816) (lf 29140078370853) (lf 29140078370853)) (lf 14966972559) (lf 17249050875) (lf 8264898036627138740254)))) (node (node (node (node (lf 548869) (lf 1117024660258488360) (lf 548869) (lf 548869)) (node (lf 15503532199) (lf 792723699068698660) (lf 15503532199) (lf 15503532199)) (lf 2007253) (lf 9445881518900173848766)) (node (node (lf 9887652997285959254020) (lf 84670381867034) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1369129474381430828) (lf 8265145767599913156766) (lf 3178785)) (node (node (lf 14429708439) (lf 76974940848136) (lf 14429708439) (lf 14429708439)) (lf 1414197357163462682) (lf 1925347) (lf 3318163)) (node (node (lf 122608365609119) (lf 720654011073822734) (lf 122608365609119) (lf 122608365609119)) (lf 116561924391044) (lf 16712114357) (lf 92368640770088))) (node (node (node (lf 1335443) (lf 1080969475765305396) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 96762392526896) (lf 101716705222821) (lf 101716705222821)) (lf 14430052505) (lf 141304358969569)) (node (node (lf 783713206245908614) (lf 16577200160) (lf 783713206245908614) (lf 783713206245908614)) (lf 1466531) (lf 17248821471) (lf 3309873)) (node (node (lf 12416393353) (lf 74772159971336) (lf 12416393353) (lf 12416393353)) (lf 105565599989916) (lf 61030076833839) (lf 3195245)) (node (node (lf 53330676293657) (lf 1152999578523009038) (lf 53330676293657) (lf 53330676293657)) (lf 876623) (lf 13872528070710259515448) (lf 131956831551590))) (node (node (node (lf 1006706695) (lf 1135043461646352504) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416805) (lf 130849266335814) (lf 59926672416805) (lf 59926672416805)) (lf 745555) (lf 3178761)) (node (node (lf 792713258540826760) (lf 7986610246) (lf 792713258540826760) (lf 792713258540826760)) (lf 1564851) (lf 59930162520101) (lf 3547567)) (node (node (lf 2214830107) (lf 84671790792716) (lf 2214830107) (lf 2214830107)) (lf 12819325103) (lf 141303419347121) (lf 3424633)) (node (node (lf 8265006124671624773784) (lf 1071941381092065306) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1695823) (lf 16980598971) (lf 1080959578549895196))) (node (node (node (lf 9740205152083657170948) (lf 792710508217499660) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 105015240155279) (lf 1153051255569743952) (lf 105015240155279) (lf 105015240155279)) (lf 1567320846086340636) (lf 3178773)) (node (node (lf 5704491013) (lf 974928) (lf 5704491013) (lf 5704491013)) (lf 8120639529) (lf 135255434215590) (lf 3293521)) (node (node (lf 34636831121435) (lf 1062926485121712140) (lf 34636831121435) (lf 34636831121435)) (lf 141300197744801) (lf 2056439) (lf 131951596429336)) (node (node (lf 88255274414894044227608580) (lf 96767761055776) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1513262256791076936) (lf 17249050861) (lf 1135039058096914462)))) (node (node (node (node (lf 548871) (lf 9372062974519473537064) (lf 548871) (lf 548871)) (node (lf 8486285992611741450374) (lf 999889283538534436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12618104422856248672278) (lf 70927023841377)) (node (node (lf 112160656195725) (lf 84670381948954) (lf 112160656195725) (lf 112160656195725)) (lf 132503030849705) (lf 9371950412022486253726) (lf 3326241)) (node (node (lf 1677910025) (lf 693629114774667272) (lf 1677910025) (lf 1677910025)) (lf 2056379) (lf 1639378441399517284) (lf 3514795)) (node (node (lf 122608365592719) (lf 792711604440793102) (lf 122608365592719) (lf 122608365592719)) (lf 56630687899719) (lf 16443547861) (lf 123154966773804))) (node (node (node (lf 73733) (lf 1080981571198697536) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 1071953475719970864) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15101239449) (lf 141303956250849)) (node (node (lf 927837191354310790) (lf 98417297113124) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363716797751741530148) (lf 140752589668512) (lf 3359031)) (node (node (lf 85232590831888008332066826) (lf 9127460872) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 138551351476380) (lf 132507192058031) (lf 3342701)) (node (node (lf 10625756967207516209176) (lf 140747018862606) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 876635) (lf 141303956283577) (lf 6198817661073102192664))) (node (node (node (lf 4764852231) (lf 806234502379896840) (lf 4764852231) (lf 4764852231)) (node (lf 26941189316623) (lf 15838576710) (lf 26941189316623) (lf 26941189316623)) (lf 14967070931) (lf 3326217)) (node (node (lf 1204243) (lf 974918) (lf 1204243) (lf 1204243)) (lf 1564823) (lf 15906676963) (lf 3375433)) (node (node (lf 237595) (lf 6493992581253686394892) (lf 237595) (lf 237595)) (lf 17114325167) (lf 140753663541424) (lf 3416479)) (node (node (lf 1335331) (lf 1062934181703188506) (lf 1335331) (lf 1335331)) (lf 5436465167) (lf 16846250171) (lf 1080973872201269276))) (node (node (node (lf 7379382255801213173892) (lf 9395658764) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819226767) (lf 140752387571806) (lf 12819226767) (lf 12819226767)) (lf 69825364451359) (lf 3326229)) (node (node (lf 10182981059645553131524) (lf 135805658841168) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 12416622761) (lf 7315742819) (lf 3408215)) (node (node (lf 52229017165839) (lf 1062926485121794060) (lf 52229017165839) (lf 52229017165839)) (lf 17248559281) (lf 2056403) (lf 131954280783936)) (node (node (lf 810740302977712260) (lf 1062937480237989920) (lf 810740302977712260) (lf 810740302977712260)) (lf 184724396580936) (lf 70927023726687) (lf 1080962877890134056)))) (node (node (node (node (lf 548883) (lf 131954280759340) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 999889283538616356) (lf 31339370061861) (lf 31339370061861)) (lf 14967038103) (lf 70927023611969)) (node (node (lf 9961593097067773902854) (lf 1112485875721568288) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 1080969475564880016) (lf 6510338081) (lf 3227941)) (node (node (lf 31338296188937) (lf 720650712538939400) (lf 31338296188937) (lf 31338296188937)) (lf 12953542813) (lf 1639378441399468076) (lf 3408231)) (node (node (lf 8191210140627843072142) (lf 999877188910628878) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 98531217821735768159698950) (lf 1040503) (lf 139647641436204))) (node (node (node (lf 303109) (lf 1117024661869101120) (lf 303109) (lf 303109)) (node (lf 828759099802173576) (lf 1071953475720052784) (lf 828759099802173576) (lf 828759099802173576)) (lf 15101141145) (lf 9482770506747171569856)) (node (node (lf 88520417992841) (lf 11006828580) (lf 88520417992841) (lf 88520417992841)) (lf 516153) (lf 7181492323) (lf 3522871)) (node (node (lf 120409073885339) (lf 129751499767816) (lf 120409073885339) (lf 120409073885339)) (lf 4228341791) (lf 9372026984762366017710) (lf 3482023)) (node (node (lf 88521223381137) (lf 738675005982015514) (lf 88521223381137) (lf 88521223381137)) (lf 1925325) (lf 8389615723) (lf 9150341748868272947224))) (node (node (node (lf 10134610055) (lf 9127223304) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585039) (lf 14898937936) (lf 61027123585039) (lf 61027123585039)) (lf 16846119067) (lf 3260685)) (node (node (lf 14161240211) (lf 130853897093190) (lf 14161240211) (lf 14161240211)) (lf 2023575) (lf 16443547813) (lf 3195211)) (node (node (lf 2214830093) (lf 792710504929165324) (lf 2214830093) (lf 2214830093)) (lf 70922862534705) (lf 1007667) (lf 3506559)) (node (node (lf 1368227) (lf 130852219371546) (lf 1368227) (lf 1368227)) (lf 7449862223) (lf 8389615725) (lf 1117024659453181980))) (node (node (node (lf 7379454317793767399556) (lf 806234502782550030) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 131404458745999) (lf 140202833862875) (lf 3195163)) (node (node (lf 5838725143) (lf 15839158380) (lf 5838725143) (lf 5838725143)) (lf 12953526425) (lf 13355992209000642732130) (lf 3178845)) (node (node (lf 86441664369572614550798358) (lf 9445732841830971326476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 141300197630113) (lf 9224480056518695862450) (lf 85771571003420)) (node (node (lf 1026919682362613892) (lf 1062937480238071840) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14698586323) (lf 141304358985951) (lf 1080973873006575656))))) (node (node (node (node (node (lf 90117) (lf 9298167911833444024360) (lf 90117) (lf 90117)) (node (lf 11342766243) (lf 129753110380576) (lf 11342766243) (lf 11342766243)) (lf 696403) (lf 9445881521099734106334)) (node (node (lf 1206980094170578948) (lf 16577052686) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 35737416622121) (lf 140202699579551) (lf 3408159)) (node (node (lf 10671546515) (lf 6493884492663606050824) (lf 10671546515) (lf 10671546515)) (lf 9150449853405299277976) (lf 16040943843) (lf 3342685)) (node (node (lf 122606352326807) (lf 693632413309550606) (lf 122606352326807) (lf 122606352326807)) (lf 15369674953) (lf 7852564565) (lf 1026906486611935260))) (node (node (node (lf 1335429) (lf 138554572242988) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 129753378816036) (lf 97318121824421) (lf 97318121824421)) (lf 14430150809) (lf 14167680482238421270592)) (node (node (lf 96217938927759) (lf 10737836064) (lf 96217938927759) (lf 96217938927759)) (lf 417811) (lf 8657838113) (lf 3440943)) (node (node (lf 101715631349897) (lf 792708306576998408) (lf 101715631349897) (lf 101715631349897)) (lf 12953493661) (lf 1135037413930598604) (lf 3441003)) (node (node (lf 53328528793625) (lf 9530114062) (lf 53328528793625) (lf 53328528793625)) (lf 1646729) (lf 2023655) (lf 1035951069262037088))) (node (node (node (lf 1155205) (lf 1117024664016584800) (lf 1155205) (lf 1155205)) (node (lf 15704998050) (lf 122052099571782) (lf 15704998050) (lf 15704998050)) (lf 1117015867118911640) (lf 3195139)) (node (node (lf 97317584773261) (lf 16577331248) (lf 97317584773261) (lf 97317584773261)) (lf 1515687) (lf 15504007331) (lf 3375425)) (node (node (lf 981886983818403986) (lf 78074720927756) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953575599) (lf 141303419363565) (lf 3252619)) (node (node (lf 123708011454609) (lf 96767358402586) (lf 123708011454609) (lf 123708011454609)) (lf 1941709) (lf 17114833147) (lf 7084306414808068325404))) (node (node (node (lf 9740205143286557491204) (lf 1071955126732570632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879702671) (lf 15972810832) (lf 11879702671) (lf 11879702671)) (lf 1567320846489043028) (lf 3244303)) (node (node (lf 3557007385) (lf 135804584968272) (lf 3557007385) (lf 3557007385)) (lf 4362543145) (lf 13208400238163494748198) (lf 3211601)) (node (node (lf 87971467575436) (lf 76971183226892) (lf 87971467575436) (lf 87971467575436)) (lf 11806492703664302850080) (lf 2007267) (lf 123154966773827)) (node (node (lf 55528357437477) (lf 792721500045443104) (lf 55528357437477) (lf 55528357437477)) (lf 16040714383) (lf 16980599021) (lf 1080956280149180446)))) (node (node (node (node (lf 90119) (lf 1135039058768003112) (lf 90119) (lf 90119)) (node (lf 15503515811) (lf 792723699739787300) (lf 15503515811) (lf 15503515811)) (lf 1761367) (lf 9408965512754617893054)) (node (node (lf 85771571798148) (lf 135800021368858) (lf 85771571798148) (lf 85771571798148)) (lf 1369129474381430824) (lf 9371954918371161194654) (lf 3211553)) (node (node (lf 14429642887) (lf 639585918575034376) (lf 14429642887) (lf 14429642887)) (lf 1564859) (lf 2056427) (lf 3342687)) (node (node (lf 122606218076303) (lf 87970459942926) (lf 122606218076303) (lf 122606218076303)) (lf 125358017413252) (lf 16980549861) (lf 1008898685172187176))) (node (node (node (lf 89070240841860) (lf 1080987068354265146) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318121808009) (lf 999895880608301104) (lf 97318121808009) (lf 97318121808009)) (lf 16711868569) (lf 141304358904033)) (node (node (lf 927828394321764486) (lf 1062947929088426016) (lf 927828394321764486) (lf 927828394321764486)) (lf 1466515) (lf 15101321377) (lf 3326257)) (node (node (lf 828750302635278472) (lf 9127378952) (lf 828750302635278472) (lf 828750302635278472)) (lf 138551351525556) (lf 13503584176538450182222) (lf 3244397)) (node (node (lf 10625612834976808796184) (lf 122055320911886) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 647179) (lf 1693419988264583224) (lf 138554572406908))) (node (node (node (lf 4764803079) (lf 1144050660901109880) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416781) (lf 140746078945350) (lf 59926672416781) (lf 59926672416781)) (lf 1007707) (lf 3211529)) (node (node (lf 792721505079378060) (lf 16576544838) (lf 792721505079378060) (lf 792721505079378060)) (lf 1466535) (lf 64328745918501) (lf 3162439)) (node (node (lf 18143888236557) (lf 720652910891106316) (lf 18143888236557) (lf 18143888236557)) (lf 12819325087) (lf 140753663541484) (lf 3449251)) (node (node (lf 8265006124671624773776) (lf 1153006175592693786) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5436465223) (lf 17114816747) (lf 1080969474154692636))) (node (node (node (lf 92918464454789) (lf 135799081844748) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403519221903) (lf 1153052355081388112) (lf 131403519221903) (lf 131403519221903)) (lf 1567320846488993820) (lf 3195157)) (node (node (lf 5704687645) (lf 2023504) (lf 5704687645) (lf 5704687645)) (lf 8120639513) (lf 135255904018598) (lf 3342673)) (node (node (lf 52229017165851) (lf 1071933684510670860) (lf 52229017165851) (lf 52229017165851)) (lf 12953526433) (lf 2023651) (lf 711654507528044572)) (node (node (lf 125905424130211) (lf 8707655924293503942688) (lf 125905424130211) (lf 125905424130211)) (lf 1513262256791076936) (lf 16980549869) (lf 1008898681950535720)))) (node (node (node (node (lf 155659) (lf 9372080988917983051816) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 11006427172) (lf 1384489) (lf 1384489)) (lf 12618104419007622332438) (lf 70927023841345)) (node (node (lf 112160656171140) (lf 135800021450778) (lf 112160656171140) (lf 112160656171140)) (lf 132503030849681) (lf 1843297) (lf 3391779)) (node (node (lf 18143619768329) (lf 8191047997842755108872) (lf 18143619768329) (lf 18143619768329)) (lf 16845856923) (lf 1639370194860933164) (lf 3375461)) (node (node (lf 8191075032088930599054) (lf 792711605111881742) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 56629748359175) (lf 16443547829) (lf 16107307052))) (node (node (node (lf 2483101701) (lf 1080987068756918336) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173604) (lf 999895880608383024) (lf 828759099802173604) (lf 828759099802173604)) (lf 16711852233) (lf 141303956250817)) (node (node (lf 79724190736521) (lf 98417297195044) (lf 79724190736521) (lf 79724190736521)) (lf 12416622757) (lf 1859683) (lf 3424567)) (node (node (lf 85232590957989897477251082) (lf 1062924286098538504) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 4362592303) (lf 140203907735727) (lf 3162479)) (node (node (lf 88521357631633) (lf 720660607472500762) (lf 88521357631633) (lf 88521357631633)) (lf 12175328519692063621130) (lf 17249018041) (lf 1080950782188306456))) (node (node (node (lf 9597689991) (lf 98415418064904) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 15972810822) (lf 34637904994319) (lf 34637904994319)) (lf 16846151899) (lf 3178765)) (node (node (lf 221203) (lf 2023494) (lf 221203) (lf 221203)) (lf 2023615) (lf 15369789605) (lf 3424585)) (node (node (lf 1946378253) (lf 738667309400621068) (lf 1946378253) (lf 1946378253)) (lf 17114325151) (lf 140753663525040) (lf 3359103)) (node (node (lf 10699552943005363372067) (lf 1071941381092147226) (lf 10699552943005363372067) (lf 10699552943005363372067)) (lf 6375989319) (lf 16846119099) (lf 1080981568782778396))) (node (node (node (lf 7379454313395251101828) (lf 12013633548) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040583343) (lf 130857722298476) (lf 16040583343) (lf 16040583343)) (lf 69825364418591) (lf 3424537)) (node (node (lf 10182981059645553180676) (lf 140749501890640) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 12416622745) (lf 8255283307) (lf 3424599)) (node (node (lf 17044242358287) (lf 1071933684510752780) (lf 17044242358287) (lf 17044242358287)) (lf 17248559265) (lf 2056371) (lf 702645114417414168)) (node (node (lf 1026919682362613922) (lf 1071944679626948640) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5839167571) (lf 69826438225983) (lf 1080966176425066536)))) (node (node (node (node (lf 548899) (lf 131954817695788) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 11006509092) (lf 26940786647049) (lf 26940786647049)) (lf 1108007568553951382) (lf 70926889590881)) (node (node (lf 9961593105863866925062) (lf 87965628260384) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1080969475564830864) (lf 53332689952801) (lf 3309861)) (node (node (lf 10330428900450345598984) (lf 87970057289736) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16980123835) (lf 9298240007368016167116) (lf 3424615)) (node (node (lf 8191210140077751713934) (lf 9530032142) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1646665) (lf 974951) (lf 954873081829687368))) (node (node (node (lf 9463472261) (lf 1135039060378615872) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802157192) (lf 122057602613296) (lf 828759099802157192) (lf 828759099802157192)) (lf 1008923978503880856) (lf 9482770506746634698944)) (node (node (lf 97316511015049) (lf 16577232932) (lf 97316511015049) (lf 97316511015049)) (lf 466967) (lf 6913024035) (lf 3227961)) (node (node (lf 102815008776339) (lf 130851011411976) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 8855513644349823500462) (lf 3359091)) (node (node (lf 106113677893777) (lf 738675006653104154) (lf 106113677893777) (lf 106113677893777)) (lf 1794255) (lf 8389615675) (lf 131951596240920))) (node (node (node (lf 11208351879) (lf 12013600776) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 1062971565098647632) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1126021967331868826) (lf 3293453)) (node (node (lf 945853788618670227) (lf 130849870561350) (lf 945853788618670227) (lf 945853788618670227)) (lf 9076653869361316282518) (lf 1099008066820260004) (lf 3260747)) (node (node (lf 237581) (lf 792710505600253964) (lf 237581) (lf 237581)) (lf 70922862469153) (lf 811091) (lf 3539327)) (node (node (lf 1859747) (lf 140747824168986) (lf 1859747) (lf 1859747)) (lf 6375989263) (lf 8658067565) (lf 1135039057962696732))) (node (node (node (lf 106507) (lf 806241099852414990) (lf 106507) (lf 106507)) (lf 8781505959783715618958) (lf 123710025195679) (lf 3244315)) (node (node (lf 10268893331) (lf 16577822828) (lf 10268893331) (lf 10268893331)) (lf 16711688377) (lf 16040960235) (lf 3195229)) (node (node (lf 86441664369572614550765582) (lf 129751768203276) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 9445602264933327044768) (lf 8121131109) (lf 810733704497758236)) (node (node (lf 1368103) (lf 1071944679627030560) (lf 1368103) (lf 1368103)) (lf 14295916691) (lf 141304358887647) (lf 1080981569588084776))))) (node (node (node (node (node (lf 155653) (lf 9371954888128416448552) (lf 155653) (lf 155653)) (node (lf 11745435815) (lf 130852622024736) (lf 11745435815) (lf 11745435815)) (lf 958549) (lf 9445881521099734106302)) (node (node (lf 1206988890263601156) (lf 84667093377050) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 35737416605737) (lf 140202699514015) (lf 3440927)) (node (node (lf 14429642899) (lf 630578719320277000) (lf 14429642899) (lf 14429642899)) (lf 1531963) (lf 16846282987) (lf 3162463)) (node (node (lf 105014166282383) (lf 84671925010446) (lf 105014166282383) (lf 105014166282383)) (lf 15369674957) (lf 16980582645) (lf 131951865495580))) (node (node (node (lf 1204359) (lf 1135043453861691436) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 130852890460196) (lf 92919941079177) (lf 92919941079177)) (lf 16711950551) (lf 141304359002353)) (node (node (lf 113810124972175) (lf 12013797408) (lf 113810124972175) (lf 113810124972175)) (lf 1482931) (lf 70925010214945) (lf 3178801)) (node (node (lf 10805780617) (lf 8191147077034557440008) (lf 10805780617) (lf 10805780617)) (lf 16980123805) (lf 1135039063399366860) (lf 3539307)) (node (node (lf 53330676293663) (lf 1062927584633421838) (lf 53330676293663) (lf 53330676293663)) (lf 647235) (lf 2023639) (lf 131956428898400))) (node (node (node (lf 1351813) (lf 1135039062526099552) (lf 1351813) (lf 1351813)) (node (lf 128655344124066) (lf 655430) (lf 128655344124066) (lf 128655344124066)) (lf 1794139) (lf 3227907)) (node (node (lf 97317584773257) (lf 5369282611) (lf 97317584773257) (lf 97317584773257)) (lf 1515671) (lf 1053968771944571042) (lf 3408193)) (node (node (lf 981886983952621714) (lf 693631313126834188) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953575583) (lf 132507192107185) (lf 3375481)) (node (node (lf 7084274890716363292816) (lf 84667764621338) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1679501) (lf 16980599019) (lf 1080956280014962716))) (node (node (node (lf 9740205152082650513412) (lf 806234502648332300) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040468655) (lf 17180917840) (lf 16040468655) (lf 16040468655)) (lf 1567305452923551772) (lf 3260687)) (node (node (lf 5704491033) (lf 655411) (lf 5704491033) (lf 5704491033)) (lf 4362543129) (lf 135255904018658) (lf 3244369)) (node (node (lf 1302559) (lf 999876089399001100) (lf 1302559) (lf 1302559)) (lf 12953575585) (lf 2007251) (lf 16107307019)) (node (node (lf 88255274414894044227608610) (lf 792721500716531744) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 130856783569038) (lf 141304224719085) (lf 9150341752166807830558)))) (node (node (node (node (lf 155655) (lf 1144046258022760488) (lf 155655) (lf 155655)) (node (lf 15503581351) (lf 96768029491236) (lf 15503581351) (lf 15503581351)) (lf 52232641470535) (lf 2105473)) (node (node (lf 918820095555379332) (lf 84667764465690) (lf 918820095555379332) (lf 918820095555379332)) (lf 1369129474381414440) (lf 9371954918371161129118) (lf 3244321)) (node (node (lf 7895918115861830975622) (lf 78074452492296) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845889723) (lf 1941613) (lf 3375457)) (node (node (lf 122608365592731) (lf 738668408912248846) (lf 122608365592731) (lf 122608365592731)) (lf 125358554284164) (lf 16980549845) (lf 131952670801960))) (node (node (node (lf 1089541) (lf 1080973874617188416) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 11811733552) (lf 101716168319113) (lf 101716168319113)) (lf 15101239497) (lf 141304224751857)) (node (node (lf 927837190414786694) (lf 792723697793630244) (lf 927837190414786694) (lf 927837190414786694)) (lf 1482805) (lf 141302345490593) (lf 3375413)) (node (node (lf 1269787) (lf 1071931485487415304) (lf 1269787) (lf 1269787)) (lf 138551351525532) (lf 13503516619794991923246) (lf 3260781)) (node (node (lf 10625756950164884652056) (lf 129751902421006) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 745539) (lf 1693423836756623416) (lf 139654084034686))) (node (node (node (lf 1543626759) (lf 1144052859924365436) (lf 1543626759) (lf 1543626759)) (node (lf 59926403915789) (lf 14898937926) (lf 59926403915789) (lf 59926403915789)) (lf 745499) (lf 3227913)) (node (node (lf 792721505079378056) (lf 573491) (lf 792721505079378056) (lf 792721505079378056)) (lf 1466519) (lf 1603345246266892386) (lf 3211591)) (node (node (lf 2214830107) (lf 720652911562194956) (lf 2214830107) (lf 2214830107)) (lf 17114325179) (lf 1153054011731837104) (lf 3187075)) (node (node (lf 8265006124671624741008) (lf 999883785980477466) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 6376005711) (lf 17114816731) (lf 7822320292945868685340))) (node (node (node (lf 110512261177481) (lf 98415686582284) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745419407) (lf 129757271130206) (lf 11745419407) (lf 11745419407)) (lf 1826911) (lf 3227925)) (node (node (lf 10182836931263069306884) (lf 135805524607056) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 94300641436780481642561560) (lf 1925227) (lf 3342675)) (node (node (lf 18144022421519) (lf 999876089399083020) (lf 18144022421519) (lf 18144022421519)) (lf 17248559289) (lf 2023635) (lf 131952669949963)) (node (node (lf 125906229469349) (lf 87966299504672) (lf 125906229469349) (lf 125906229469349)) (lf 184723389923400) (lf 1153060609606975724) (lf 131952669982760)))) (node (node (node (node (lf 286731) (lf 1008901980485435436) (lf 286731) (lf 286731)) (node (lf 22542605918217) (lf 1062939679261245476) (lf 22542605918217) (lf 22542605918217)) (lf 14967038163) (lf 70927023808609)) (node (node (lf 1171471) (lf 12013748250) (lf 1171471) (lf 1171471)) (lf 864788446912512144) (lf 6510338129) (lf 3457315)) (node (node (lf 2214797321) (lf 84671522357256) (lf 2214797321) (lf 2214797321)) (lf 12819325083) (lf 1639378441399517228) (lf 3391845)) (node (node (lf 8191210140627843104918) (lf 96766553096206) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 98530627489893313900199942) (lf 16443416757) (lf 136349106503724))) (node (node (node (lf 106501) (lf 1080989267780206656) (lf 106501) (lf 106501)) (node (lf 792726454291169416) (lf 11811815472) (lf 792726454291169416) (lf 792726454291169416)) (lf 16711852185) (lf 9482770506747171700960)) (node (node (lf 88520417992845) (lf 11006271524) (lf 88520417992845) (lf 88520417992845)) (lf 16443154597) (lf 6913040483) (lf 3473719)) (node (node (lf 85232590957988797898440714) (lf 1071931485487497224) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4362592287) (lf 140203773452463) (lf 3285391)) (node (node (lf 106113677910161) (lf 87971265249306) (lf 106113677910161) (lf 106113677910161)) (lf 1695949) (lf 1153058410315284664) (lf 8264898033328603856920))) (node (node (node (lf 10134560903) (lf 74772159815688) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 17180917830) (lf 61026184060943) (lf 61026184060943)) (lf 14967070875) (lf 3195149)) (node (node (lf 10403111059) (lf 129754385449030) (lf 10403111059) (lf 10403111059)) (lf 1368215) (lf 16443613413) (lf 3457353)) (node (node (lf 2214830093) (lf 738667310071709708) (lf 2214830093) (lf 2214830093)) (lf 1581121) (lf 1007733) (lf 3383707)) (node (node (lf 1351843) (lf 1153006175592775706) (lf 1351843) (lf 1351843)) (lf 7449731143) (lf 9372081034554964132026) (lf 1080987066340999196))) (node (node (node (lf 7379454317793297612932) (lf 9396215820) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040452239) (lf 140753327095916) (lf 16040452239) (lf 16040452239)) (lf 105784551419033653416149022) (lf 3473689)) (node (node (lf 2080579607) (lf 140754065293392) (lf 2080579607) (lf 2080579607)) (lf 16711622837) (lf 7449960547) (lf 3490135)) (node (node (lf 52228882915343) (lf 1152998479011381260) (lf 52228882915343) (lf 52228882915343)) (lf 106115288670369) (lf 1859795) (lf 711654512695427100)) (node (node (lf 1026913085091496068) (lf 999887084515360800) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 102157552558725185994768402) (lf 115457138711704186634747966) (lf 8265006128515753967656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131956428505132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1062939679261327396) (lf 31338833158153) (lf 31338833158153)) (lf 15101255893) (lf 70926889590849)) (node (node (lf 9961593105864873598986) (lf 135800424022048) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 434227) (lf 70925010329633) (lf 3326245)) (node (node (lf 88520954929289) (lf 6493992579054663139336) (lf 88520954929289) (lf 88520954929289)) (lf 12550840477) (lf 1135039063399416036) (lf 3457383)) (node (node (lf 1318945) (lf 1062927584633339918) (lf 1318945) (lf 1318945)) (lf 44535120453641) (lf 974935) (lf 1008916277358231624))) (node (node (node (lf 11074084997) (lf 1144046259633373248) (lf 11074084997) (lf 11074084997)) (node (lf 12483674274) (lf 129754184122416) (lf 12483674274) (lf 12483674274)) (lf 1117015867253227672) (lf 9482770504547611443392)) (node (node (lf 97317584773263) (lf 98418102501424) (lf 97317584773263) (lf 97317584773263)) (lf 93696104730989123072213014) (lf 15504023779) (lf 3440955)) (node (node (lf 837756402579759250) (lf 140746616209416) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228243487) (lf 9372026984762365821102) (lf 3391859)) (node (node (lf 123705863938193) (lf 90170288537626) (lf 123705863938193) (lf 123705863938193)) (lf 1925327) (lf 8523833435) (lf 1080969473886257176))) (node (node (node (lf 747680011046158471) (lf 9127780360) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 11142328850567594819598) (lf 1071978764487606352) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8389402715) (lf 3326221)) (node (node (lf 1946361875) (lf 135805658841158) (lf 1946361875) (lf 1946361875)) (lf 4362543157) (lf 1892455) (lf 3293515)) (node (node (lf 10805813403) (lf 8191147079233580695564) (lf 10805813403) (lf 10805813403)) (lf 11806492703664705568816) (lf 111830139851395718072385586) (lf 3309953)) (node (node (lf 1351717) (lf 738678304516898848) (lf 1351717) (lf 1351717)) (lf 7449731087) (lf 8389566573) (lf 1144046257217454108))) (node (node (node (lf 122891) (lf 98415820718094) (lf 122891) (lf 122891)) (lf 1450033) (lf 140202833862863) (lf 3277083)) (node (node (lf 10671562903) (lf 15973376110) (lf 10671562903) (lf 10671562903)) (lf 12416524441) (lf 15906726115) (lf 3244381)) (node (node (lf 88521357615247) (lf 130851279847436) (lf 88521357615247) (lf 88521357615247)) (lf 581699) (lf 8121131061) (lf 864776900026302492)) (node (node (lf 3154452519) (lf 1153009474127659040) (lf 3154452519) (lf 3154452519)) (lf 14430134419) (lf 141304358887615) (lf 8486511172588747358248))))) (node (node (node (node (node (lf 286725) (lf 1080990365681238056) (lf 286725) (lf 286725)) (node (lf 11342766215) (lf 140748226822176) (lf 11342766215) (lf 11342766215)) (lf 1745107) (lf 9445881521099733975230)) (node (node (lf 1206988891270258698) (lf 98416626024474) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1369121227842879528) (lf 9371954918371161194702) (lf 3490079)) (node (node (lf 10671546503) (lf 630578719991365640) (lf 10671546503) (lf 10671546503)) (lf 1414197357364863026) (lf 1958123) (lf 3211615)) (node (node (lf 122606352326799) (lf 720654010402734094) (lf 122606352326799) (lf 122606352326799)) (lf 125358554317000) (lf 16712114405) (lf 1116978479159509020))) (node (node (node (lf 1335431) (lf 8265006131814288850990) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 140748495257636) (lf 97318121824393) (lf 97318121824393)) (lf 16711868617) (lf 141304358969585)) (node (node (lf 113811198713999) (lf 10738393120) (lf 113811198713999) (lf 113811198713999)) (lf 1532083) (lf 12987084341976450596896) (lf 3211569)) (node (node (lf 12416458905) (lf 96766150443016) (lf 12416458905) (lf 12416458905)) (lf 16980025501) (lf 1957999) (lf 3178861)) (node (node (lf 35736342732825) (lf 1071934784022380558) (lf 35736342732825) (lf 35736342732825)) (lf 745551) (lf 1693423836756623476) (lf 1144037460319125600))) (node (node (node (lf 1105927) (lf 1144046261780856928) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 129749620490310) (lf 26941055082509) (lf 26941055082509)) (lf 778331) (lf 3383707)) (node (node (lf 720655664502898824) (lf 12013142086) (lf 720655664502898824) (lf 720655664502898824)) (lf 2023609) (lf 1876069) (lf 3440961)) (node (node (lf 1286173) (lf 693631313797922828) (lf 1286173) (lf 1286173)) (lf 17114341567) (lf 141303419363505) (lf 3408249)) (node (node (lf 8264866511433774596240) (lf 10335338522) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15906480269) (lf 16980599003) (lf 131951864676380))) (node (node (node (lf 9740205152083657170950) (lf 792710503654096908) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 97318524477583) (lf 1071986461069115472) (lf 97318524477583) (lf 97318524477583)) (lf 1567320846489042972) (lf 3326223)) (node (node (lf 5704687641) (lf 1466448) (lf 5704687641) (lf 5704687641)) (lf 3825541145) (lf 1108016365720846502) (lf 3260753)) (node (node (lf 18144022454287) (lf 9395814412) (lf 18144022454287) (lf 18144022454287)) (lf 106115691323553) (lf 2007219) (lf 16107307075)) (node (node (lf 88255274378863047984037892) (lf 8191147090228696973344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 53331750412361) (lf 17249050869) (lf 131951998894110)))) (node (node (node (node (lf 286727) (lf 9298275998224501112872) (lf 286727) (lf 286727)) (node (lf 15503515783) (lf 90165322760228) (lf 15503515783) (lf 15503515783)) (lf 52232641372183) (lf 70927023841401)) (node (node (lf 112159850864772) (lf 98416626106394) (lf 112159850864772) (lf 112159850864772)) (lf 97318524493969) (lf 9371954918370892693662) (lf 3277089)) (node (node (lf 1253401) (lf 693629114103578632) (lf 1253401) (lf 1253401)) (lf 1532059) (lf 68726792478765) (lf 3440993)) (node (node (lf 122606218043535) (lf 90169483231246) (lf 122606218043535) (lf 122606218043535)) (lf 125358554316932) (lf 16980549813) (lf 105562780467244))) (node (node (node (lf 872488965) (lf 1080980471687053376) (lf 872488965) (lf 872488965)) (node (lf 101716705222793) (lf 1062946276331012144) (lf 101716705222793) (lf 101716705222793)) (lf 16711950549) (lf 141304224751809)) (node (node (lf 927837191354318991) (lf 792723702357032996) (lf 927837191354318991) (lf 927837191354318991)) (lf 64325255864357) (lf 17248821409) (lf 3391797)) (node (node (lf 32437673631771) (lf 999873890375827464) (lf 32437673631771) (lf 32437673631771)) (lf 138550948823196) (lf 13503584176538449985582) (lf 3309933)) (node (node (lf 10625756967207516225564) (lf 130851414065166) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 876611) (lf 17249018101) (lf 1144052853481914492))) (node (node (node (lf 2617368583) (lf 806221308240166920) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1071978764487606342) (lf 1433647) (lf 1433647)) (lf 6376087579) (lf 3260681)) (node (node (lf 792721505079361672) (lf 1466438) (lf 792721505079361672) (lf 792721505079361672)) (lf 1564839) (lf 1603345245797105700) (lf 3227975)) (node (node (lf 1946378253) (lf 87970325725196) (lf 1946378253) (lf 1946378253)) (lf 12819226783) (lf 132507124990128) (lf 3219847)) (node (node (lf 8265006124671490523280) (lf 10335420442) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7449747535) (lf 17114816699) (lf 8265042150715703230492))) (node (node (node (lf 6198790635083801870468) (lf 135799081926668) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 130856782774366) (lf 16040452263) (lf 16040452263)) (lf 69825498701855) (lf 3277077)) (node (node (lf 10182981046451145162756) (lf 130853897093200) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 12953526453) (lf 7449976939) (lf 3359063)) (node (node (lf 34636831121423) (lf 9395896332) (lf 34636831121423) (lf 34636831121423)) (lf 12953460897) (lf 2056419) (lf 105557613084716)) (node (node (lf 125905424130181) (lf 10737991712) (lf 125905424130181) (lf 125905424130181)) (lf 184724396580942) (lf 2089087) (lf 8264925063722461151272)))) (node (node (node (node (lf 286739) (lf 1008911876090232876) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 1071946878650204196) (lf 26940786663433) (lf 26940786663433)) (lf 14430134423) (lf 70927023808577)) (node (node (lf 9961448981879698046982) (lf 16577151002) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1080961229026295952) (lf 8657838175) (lf 3195173)) (node (node (lf 3825410057) (lf 6493974564656153624584) (lf 3825410057) (lf 3825410057)) (lf 16845856923) (lf 13429788191944845590572) (lf 3359079)) (node (node (lf 8191210140627843104910) (lf 78070694854670) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 98531217785703672605851654) (lf 991351) (lf 138548129792044))) (node (node (node (lf 2483134469) (lf 1080990367291850816) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1062946276331094064) (lf 828755251310133384) (lf 828755251310133384)) (lf 16711950537) (lf 9482770506747171700928)) (node (node (lf 97316511015053) (lf 12013830180) (lf 97316511015053) (lf 97316511015053)) (lf 1098979476296319140) (lf 7181475939) (lf 3506487)) (node (node (lf 102815008792731) (lf 122054918258696) (lf 102815008792731) (lf 102815008792731)) (lf 8523358271) (lf 9372026984762366017742) (lf 3309935)) (node (node (lf 123705863954577) (lf 6493992588950267789338) (lf 123705863954577) (lf 123705863954577)) (lf 1794253) (lf 8523849851) (lf 1080956279746527256))) (node (node (node (lf 11208302727) (lf 74774777298952) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1071986461069115462) (lf 61026049777679) (lf 61026049777679)) (lf 14698569883) (lf 3244301)) (node (node (lf 14161207443) (lf 130849266253875) (lf 14161207443) (lf 14161207443)) (lf 2023591) (lf 15906676901) (lf 3162443)) (node (node (lf 270365) (lf 90169349013516) (lf 270365) (lf 270365)) (lf 70922862583841) (lf 1007699) (lf 3441023)) (node (node (lf 15235063971) (lf 122056126218266) (lf 15235063971) (lf 15235063971)) (lf 5302181903) (lf 2072701) (lf 1080990364875931676))) (node (node (node (lf 7379454317793767399558) (lf 16577036300) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384938639) (lf 140753461313646) (lf 131403384938639) (lf 131403384938639)) (lf 105785658228184424664121374) (lf 3162395)) (node (node (lf 5838675991) (lf 16577708126) (lf 5838675991) (lf 5838675991)) (lf 12953526441) (lf 8255299691) (lf 3539287)) (node (node (lf 52228882882575) (lf 122055186694156) (lf 52228882882575) (lf 52228882882575)) (lf 141300197695649) (lf 1859763) (lf 756690508969213980)) (node (node (lf 1026919682161262724) (lf 10738073632) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14430150867) (lf 115457138711704186634616894) (lf 1080969474959999016)))) (node (node (node (node (lf 1106053) (lf 131956696973356) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 1071946878650286116) (lf 31339370061833) (lf 31339370061833)) (lf 14430150857) (lf 70926889394241)) (node (node (lf 81605370723245044522893318) (lf 98417028759584) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 483379) (lf 8657838161) (lf 3375401)) (node (node (lf 10805780631) (lf 738665111048454152) (lf 10805780631) (lf 10805780631)) (lf 16980074677) (lf 1080994218402152652) (lf 3506535)) (node (node (lf 18144022470681) (lf 1071934784022298638) (lf 18144022470681) (lf 18144022470681)) (lf 180324806475784) (lf 2040055) (lf 131954818285640))) (node (node (node (lf 1122437) (lf 1080980472223924296) (lf 1122437) (lf 1122437)) (node (lf 15704899746) (lf 130853695766576) (lf 15704899746) (lf 15704899746)) (lf 1117010369560772760) (lf 9482761497348356702400)) (node (node (lf 88520417976457) (lf 135801497845808) (lf 88520417976457) (lf 88520417976457)) (lf 1515699) (lf 15772459235) (lf 3522875)) (node (node (lf 981871590655615122) (lf 639588117598289932) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341855) (lf 9372026984762097385646) (lf 3473779)) (node (node (lf 123708011454621) (lf 792718201510559770) (lf 123708011454621) (lf 123708011454621)) (lf 1925339) (lf 8523833403) (lf 1135039057694261272))) (node (node (node (lf 1122313) (lf 16577003528) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1153043558988234832) (lf 11879702695) (lf 11879702695)) (lf 8389402709) (lf 3162383)) (node (node (lf 5704458259) (lf 140754065293382) (lf 5704458259) (lf 5704458259)) (lf 3825639449) (lf 61029808136231) (lf 3342667)) (node (node (lf 10537361549) (lf 96766418878476) (lf 10537361549) (lf 10537361549)) (lf 11806492703664705568800) (lf 2023669) (lf 85771571191836)) (node (node (lf 29139809902627) (lf 738678305187987488) (lf 29139809902627) (lf 29139809902627)) (lf 16040845519) (lf 141304224768237) (lf 7084306415907579953182))) (node (node (node (lf 221195) (lf 98415820800014) (lf 221195) (lf 221195)) (lf 26941189365801) (lf 140202833862815) (lf 3326235)) (node (node (lf 10268893319) (lf 16577839214) (lf 10268893319) (lf 10268893319)) (lf 16711622825) (lf 16846266603) (lf 3277149)) (node (node (lf 122606352326811) (lf 140746884644876) (lf 122606352326811) (lf 122606352326811)) (lf 680003) (lf 8389566565) (lf 954848892573876252)) (node (node (lf 6912548903) (lf 122056528871456) (lf 6912548903) (lf 6912548903)) (lf 981902380739747986) (lf 141304358756543) (lf 1080987067146305576))))))
set_option maxRecDepth 524288 in
private def p22866 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f454641c780fa192c33080630132043c0b281c696cb01545b24b5f80f62d7a5b2c05705b52d8e277852e951b06e403182e715191a8e263851884b70af4359874b0d46096a5b0c40116c12d7e0178b5e8ca31b043284b5f96be01e25b0c40b021e10ea5afc6e30caa020a03cc39d07d901de03b801f00f12d762838265047d07e602581b883e707e401181f284ef016c13b80ac87f30fe422d4b2d965a0f4c1ea8a5c8d730af436486b88cf31d3c33c4b238a122c8a566c2db00b609b405846fb88ce06c456686fa96b7192c32ac74f0ca9204e022838a901f009405545cd8b9a181a401c80f100618544094b5984e20b6a5abc5fd04f214f25aac27503dd2d4e251846696a309d4283823e8cef19dc077874d0cd12d3e2858578969b04940e64b4b83aa090a38dc74b0e352d2628382408d571b043554b4787ee15e239ec73d0ab92d1601381f4966309d42838b308d0f1c443434b43967a15e25a0c4650e532c14371466b8e521d3c37140698e9e19aa033c0690002019a59fc6590d1e06c2369c74b0da519b63a1866c8de71d2c3794b3d8a120f0259dc50b0a1215e259cc6770e9a1a2259bc02704792cd602980b30159252e13a89e28d2317ec4a545058d821a42281c5050a0615e2599c18716252cc6122802701612cbe01f83a307152cb65958a4907b2290a595c3cf079a293a594c4530a0a0f02593c30504852c9622a81409647076c1224b13895a2c4a590c5fb0a792c7e0208092963b075411e4adf892e119a1d5c3ab074e2b7a58dc02102852c560208b0d83aa07c2583c45502891976360865c8e6b009c056468f8e6a1a3a582c74f0df5278e283853c9367007c05549878a0e0f024a5c4a9091924b602980ce91b709d446cc507156d235e02980b3015520fe02980b901551f3601786ec8f37141c122472f805e0212376c3a916111a0e2d285a1092112ce2d285a1090d0fd60c8835101610f9e05e83a584d602b2088c1110796127c52a41b9805e0192088c3c3160e0f141e583cd07ce0f3c1e883ab07520e9c1d28493076e0ed42508111127e252c58a896a822304440ad8035010504460ad86570e8619b4329874d0cee197436086ed0cb61c24397849307720edc1da879b11ae27cc52b899f11ba236446d8373030e123424485f9081610544c385150a26175c22f85d90bba131c4d980bd017224b401787cd0372108c20481c90af2057425989c901a604c41fa813501de157419c81110e7a05ec3a886828f9b109c2a7863e837320fc3e686270372110a4d9c3b50156073400f842908460e324c3c24b049a28c450b8263156d1e6e24983b7076a17ec246879b133a061c4f8479b876a0edc24985fb091a0ee43cd824b049a261c0c389e3160a27724c3c991161a26323cdc3b7076a124c2fd8487091a194c3a686770cb61c2439783c50a2a144c2eb845f098e26cc4c383730c7218ec21384210a8e1e6c57680c8936705940c3818b15be26ca58cc14b15f2034c56e467d8e6a19f258bc5470a792c560c38b138bf61232588c03f00e917862f085e70af12c3e0ea81f4961b099455b4b0b84962c265808084960f0f2c1e68a4c960b09ac55b437795e61c021b4c36906ee0b6a581c2ab055200aa580ca7d0a2914ce31f85330c712bfe13a80ac95fb16cc21e46a98e121aa209fc17d027d2bee1e3809295f301ec01a815501052bde0c0818505b52bd625083f095e71c243974af1878a024a247c0450719122e24783bb09152bbe1de83bf09112b1e2d0834d158d181e2d0860695db00fc1d1838c8dbf1b7c1d94aeb810a2ba61f58ae78cba1b04375464d8e861932572c74f0e511d4e3aa87528b6b167c17f85b495c7113c0ba813095c30b441bd4adf81a604c256ec13115b72a043294ad98d9e1d0c3314ad7841213a256ac59f0b692b4e092807095a304940e44acf868a0dea357c59705c21aba564c3510a752a3611082bd151a1a7a3a4c5a10b86180a3a3c5a315910ba63a5874883c30ba42cb829d0afa0784357c5ab0562065e35787468327064c1688196959b1d3c3454ac39586046a339c74b0ce51c7639c871c9597167c2c38ac9058616d239dc59f0b120bd42da46478c8e1cec2ae4ac9897a13a2357c7510d5d2b1e2e786068d63191c35882bc8e2f1d5438b4ac5841a14c42754ac38ce61d2c3634ac18b260ada55fc12500e92af615385a10b9e15e215bc2a5056d16ee2dd83068ddf1d543774abb8b86181255cc501156f075411f466f8e6a19ba55ac56f09b52ace15e8a8d0d85139e2d1820b0986139a544c3b301122a2436b4ab190722124309884a955f010c0464aad878e2aae020808e94f3010c53c4aa980860f14047423b841213aa11ac235058608ea553c037048e0214552c2870caa1d3c3534aa384ca14ea550c467153f196437fc7350dfd2a7627d83c09537076c2bc469b8e121a6a54cc25515252a5e22a83c094f700dc53d808580f6021254ac04b00c92a4e03e809a9523098c0564a8f85fa08ca378c55d0de21d4439e46cb8e9a1b2a356c2bd0d5a2a363aa86b0951704540d64a898e9a194a543c05101352a16329865f8e9a197a541c11d05b52a063a6867694ff19e43a7866094fb1cbc384865a94f7079c32b86998e861a62183c29f060d0fce1f9841083df0f8c05841eb83d607bc0154a79878a0e2a2d3c5970b4d) (ReplayFast.packedGroup 6 0x26246bc8d7069e2cd262bc25501392ace01d8c4295330f7454c47a38bb6128c23545a985c216a23d0c0d318590d362e7834d0c091e763ce87a107221e8a1aecab306b931562858bbc983f05c424c8c1e88af116422b8c528ce319c436f4c5389a213542bc4c519772306c627c6670e05313628583c0875701241d54c4b80620124606864b0c9219e432f83aa9893059c5894c47878a2c7a622c043078a310e060808e98830184156821303e12a460298a90986f00fc1e18b71071213445f78c37177930fe094812105b530f632a8af8971b1134616849915022e3261dc3d90d652d661368b589873063c0c882da977312645dc4c3788b20f0261ac2830fd52a4605d8a909867192c32a8b2a9863195c5954c2f8d7e1572616c16b089e04c20efc1df0c812f560aa8bd5181930ae02c805b05b530a65fb83c08def1ae437b841107e611242324c27889a059c0988c25967206b2611cb7716e130862268167175604c260fcc1b035a1a3c3324c1b87b6306a1d5c1670756026260ec0d301dd306e0b88098983310541ff4c1780a20f5c0b3814b182b02645428082982713bc2894c1189f62a5a607c04900c5303608a80629817141c54b4c09847e090c102834904f52bc60218af0811b00ec05f808c980f0f1c58f4c05848e0212601c1db098930060ba873897ff097c11f4bfd87b605d404e4bfb830e0f8441f4bf98172014c57fc3e315fd0f9e1f183e697ef13fc5fac4fd0af12fce069814f0b392fc632e86de97df13fc27e8bbc97db09d41224beb87860f025f4c7470a752f9e22c831702852f96109806490270f0c4094bd187b62f425f1c02903e9204e26b881297a7091c10d8bd303f12ed632f8bb5150d2b661cb8ad9150d2f863978b5b03712f7e280823e97bb05f40584bdb848e1cba5ecc4570af12f5e13a8ab897ab2d6c0414bd396b61cba5e8c17501312f3e1e3803b017e023a28dc5d70a352f3602284d7071d2f2e1cd838a979302b40d980b08c170d342e7860a8e3b0ed41de851e8d2b1c7434a4bc78156016416d4bc589f6151428f4bc383b6090a5c4c3dd17112f0633e83b2977f0f842464bbd880e10242bc4bbb889a04d25dcc44708c92a0e0918a82976f19740414bb5849e2ae254dc13908ae116454d82428eb30f0c26a85230b1a0e3a343c6870eb217d25d9c6cb0c91121e2fd84869763034c0a88130975f0b6c083c103020e00aa5d6c65f01312eae33e866501312ea60698130974f176c28c4ba583a21e6a54bc3df152d2e8e1278a9297430e245cfc59109b52e761d18388813f29fc04f4b9b898e10041c74b99877e1c525cbc5db0a292c9e069844d00fa19ec1278a930cc219e400e8b5703a22c9a33dc23f0482074418286450cf604d25cacb4b156e093c1828a9314fe04d25c9c1cd021e03ba5c8c12500ed2e3e25781ca971b1be42324b8b81862aa2557c3c5155d2e260248a98838b03141bc81c4970f0de406281cc970b12ac2444b838a82122c26e8b8188160c225bfc44d02651d6e35f875a96fb056c0434b7b8762119a5bcc023047d2dde26984d90af12dd622a8714802f005c0f34b738bf618ea08ec11d0e992d7e540844d16be04c25b3ca81089a04d45afc0190d652d5e2268b4d81a604d2599c0c516992cc635f8306965b0d9c5b34b2b805e020a58cc44f0e712c4e024809895c7092c3974add80922a4a546c3bd047d252e04280011525074e0e986948ebb0954543475582ea16743a8c00d01311d3e27782550a5d1d36113822f05b51d2e02486530cbe2a4a3a1c3050e830f8c598473f805e2a3239ec07f16311ce601a8adc8e670f2c5af4725879601e2357c57d0d5d1c8e1f18b568e2b0f7c58945f787c62cca2cec07f15c5138e2cd84e289c3166c27044118b3a10421f9c59d07e516b62cb85ac8b53165c2d445ab8b2e16aa209c59d082517d62cc85f6873316642fa430986fa0e6214fc29f061104d603f8134826701fc099439786fa0e5a098c07f0261027603e809c85630a74158409780fa025a04fc07d013d026603e8098872b0df41ca408380f6020a043c07b010d022603d80888e231b0459646c987c6252a360c3cb16551afe36486be8d271d2c349469d8d821a7233fc6c10cfd19c636086708ccf1b0433346b78e9e1ada00ec74f00391a5e3a786968deb1c4437a41d38e72074a36ac7390da91c263a8873c8c871d4432147058ea21c52350c7550d411a063aa86808dbb1c243ae42ed8e860bb2322c7430c891b3e3a186ce8d671d3435946418e9a190236dc74d0e651b663a687048abb1d042ae46d78e7e157227cc72509f11aee39184f887671b6c1d946b78db20eca35ac6dd07651ace36b83b285db1aec17642bd8d6e0af234ac6b505791a4e35982bc83a71a540e946438d26074a00ec64300391916322801c8c83190400e4a8787ae01f45434b71807e0e2a56bc5a315ad2aee2d08aba958b168c562423b8b4608ea301c5a10c05182e2d0860a8c0b168430246098b42182206dc2ab01b513a62d184e889cb168c27244eb8b4613aa20dc5a5083509de1f1827696df02f4131817d015e0ef455b4add80f6053c0698add01112db6260802a8e6f1c2439b4b6b8be214ba0efc1df01d92da61f1826b0a750e961f183a496cf0dd45b2409b80a201f41be864b0cc21b3403180650132026c1ca80f7067a)) (q (ReplayFast.packedGroup 6 0x91c0444307867616fc183875b073114e629f83bd0a71065e2be81970b5132a613288d8958704240cd458181ea0b945618ca885631604158457d8afa0ac26c6c3510c1117d62db85f4975b2eb45954d4b889a352c56d80869b1730f43714c338b7e17d22c9c02f009230cc03242f18a8a32920f6c2f10b2607b415b4c318c8a30c26c4c04d009e1a4a6c3c5490bd214826c2c64d00c1360e106827a9b0317fc0c4848c9aff161c2da4d639ac611d26bec2fd05b535ee58284669af30564043452584ea14926bbc03d056608b40f8408b807602fc04542e3850e0b8c1444c05806e30126bac2db16b20c2c11e4d738436091c1464d71849e23626b7cb8904aa31ba689c3db1a2531be63782869adb12841f74a8b82ae2a2a6adc04b073a356c3924d6b8a0e15026b4c0c517211ca639484669907320c1f44d67809a05b404c4b45803e2d126b2c4bd09c9358e38586670131358601481429abf05940878493039935761e8804907da356e32880649ab30e74392865103f1355e2268167026535560a280290479354e029822f044e354657b80a89a9f2a940434d4d889a1ce2659ccb30cc1022e0b0808a8d230f7c3484d4b82a604c26a4c5011a6d351e1f080aa9a8b32ec6584d43816206dc0564d41892a34fe1e683ee99330edc64c4d3d807e0e3269dc1ff09c712d42714d39879e0fba630c30f04811d5e3ab85f4951b02dc1318c61011e007c0118a8d0159318613183b507722de46304cc7878e02425cec44d029a04c259ac03b078a2e7246bcb3511ae331a69bc1d5061e090a1cbc04b072d34d612580849a67092c3764d318156073402c805b06d134be0ac8bb788ce2edc3814d2d821e073a54fca9f011114762f4851c9a572a7c0434d29878a0e22693c03501062b9c67c4d258eaa194a691c18b02893486087843c9a3f010c1c74c8f991e018a1cac3d5072934760ea81f69a371b9c1f54ae995d2020a68cc65100cd345e1e783ec9a2b00fc1c74cc387ae330a689c175162534461a986089a072ddc022838e991701246458064826b034c01a8d030269343e4cd8175138d072e1b981ca81f703ec015487987a22a4a428c87900922142686c26f04e60b6a3aaca810cbe0f6c3aa4d0b87da19f43734d098caa1b8c1f64d078a863292682c1050055340e33e8659011134062ca82b6812f012404b4cff8ea61c3267ec3d1013933ee1e883ec8b5315f42d44cf987960fb267bc3d1132133d61df83bb19e7168c2d0853699e300cc677c04900c933ae1df83b70126008c1214bfd8cbe2a1a2cecbfd14fe1672672cb6500e9334e010801f0219044650d811113c2128467286e319a517de2008ce68223286c6758495144204441e289571962195437183ed0bee263c5fd8ce3924233761ce8a128bef0f144ab8cb10caa1b8c50d8ceb02220fb42fb8a25092a288424f8a270cb61cdc3298ce30786288c1db83b519ba12342f7874f142628341ce8921024a2e1a2fbca1b19d61254510849f144e04441e289571962194c1db87150bee33744c74ceb878a255c65886550dc6196437f8ceb0786288c50d83b719de119c2ed8a2707de0f441e683cf131e28842fb8a2499df0f144ab8cb10caa1b8c50d83a707dd33b627783cf0d6533ae1e28ce982b6255a5d6c049175a194a673c3f10a260e6c263838c962f17ec58b4ce5878a32cc4ab4ce3878a255c65a84931436334e66983ee99c3057465c4cdf8496145266eca810cbe05940bf8099137a003466dc153089a04c266cc15b19622a7e54f846499af119437f8cd58dce0fba669c3cb1425334622383cd0d6d333e0288a12999b0f445894ccb80a20e5a664c1b90e5d312e0a48c4a951f01c40398205151d331e0388073040a30fa621c03b188533162f8847696032c040444cc380a20e525d8c44d176133062808242997f0f8c41f4cbd895e0dcc0e74cbb95ce0fba0dcc02f00922b7404c81b900c60cf407a827f03fa1cfa65cc3b9076e0c3c0a18cb78052090a65ac6e319671954658c035195f056c0414cad80960e521d5c1150292034c07786690cbe2a041d54cab80e201cc07e874c98870f1c621452587c62cd228ec51d077214922e3c0f50346046a2e2c5c50b8e0f02654c33506bd329e1e883ed190a2a4a652c4fb0a41170e2e1860695bf111c56f4ca3806e09340424ca1892a0fa2367c6cf0e49327e27685d70a41327622e85109367023c1f0818713651bce38b84e08ab71c6c37984e10ab6104264dc0bd030e073264cc3bf0a3d325e1278a86981b00c46064c9599262b9c63e4c93805e32460ac8082991f19441f54c8d824e047c16d448787be121a645cbad0c9132260a9844d08c92fd6292851f0b8a2fd2643c3e1030e02aa642c6670dd5320e35986e099031b8432f8b1298ff059c04c4c7d89420faa34ec69d0e61194632886ea98f717ec24543ff87fe314a63cc04b17ab00bc5ea46cf8d9e1b925f4c4fb0a8a09ac1f1827717d2147a63bcae7010531d6394846a94fb00bc2898a7d010931ce573808498e3113435b4bbf830e2efa637c65f0d4931b6354828c98d70f6c0b8809c98d3197c62c4c6788aa0662632c4fb0a792fb62838bec98c70f1c0474c61816e31820c7c18f01553186131808f015a0ee462fc027047d317625e8578989b114c6264c5b88a6114462946b595e61ad262cc05107ae) (q (ReplayFast.packedGroup 6 0x144a037c06f0176014c01f82630276076c1d18184950700fc58144e58622314a0c2ca91076a098c1c5838919562e7a0c0c03f07460472037c0bb007e014c0c283a504c602a46a5818102fa01bc54181d90056084406d857509c91c2e33f870a894b12941f74e99807e0e8c61f80709d2f19ac609418f87c2063a74ac3e115213a4e1318bde9d2300f473c47078cf21c1c23b4b87824a12bc5c34e8f82c61de2746cac1065539be2a48e6e9957014c05d80a91b9a2f7c1a5802319553a2e65d808496f314045bc4e89809230323a8c1670ea22e72743c1d10c813a161878328957b2af429c4e83861e0512740c16b130539fe0b38b9c9cfb09846d14cc587ba113c0ba8cc49cf705c462c4e79854a0aa40f84e7787c2062c0554aa38a0e2a8a6b0c30f18c208f41df8d609ceb09943cd4d8b9b160fb2739c5fb13c709944f14e71829e2caa737c3710531360615382a90489326e05e8d8104d212ac0c38e13190e016c1f08c8d052e0dd464d4e6d86de0a52735c0bd04c63602734c0bd1cd10f9e1f3802716b939a61b782630529399e1ed86b29ccb176c28a4e63804e008c0384e618dfe11a272fc07b089e2f045f94e5d8b1617b272dc31f0485396642f885b05b5395e3e5861d0fb1088e111825f0529395627785109ca7168429c4bf1889a2fc2675cceb1a2d1eae2ed87aa9ca30ec42314e4f87362e46062822b172139362cf85a10c79392e2778a7c964b05fc0ae830f1649392604286551c8f1b8c67d4e4588ba34e2721cbd9028939060bf8e189c7f05945c34b5382b2166224ec14b02d612722ccc5db16a514ae2cc859b0a552d3e1228b23169d38f60a780829c770f3c6ee4d978932365a156c2ad03e538e6257863a9c6f0dcc0ae81c89c6b056c2ed8b009c67296458c89ce9c6329144fb8c791261040e08182449c5f0c3c3cd4e2d86b606c2715c1d7005538a62548c7a9c4f08342754cd38832334a712c6550dc634fa711c2b306052a965528d349c2f0f3c70b4c7398e633e250ac24714293886285823e9c3f05f470c4e1d807a2b4a70dc3e1030e02c270ccd37061e05741df81409c2f13bc2964e159a2e37ec3704e138b4a16842454e11816a09d46c04e0f991a0da40e44e0d8b3e1102705c4ef07aa1aca704c4ef07aa1ada37ac6f508211d0e0b287429c0f0d1c30441978436065a702c1d70989380e20a84869bf701fc6fd413382ca04ca28ac4ef0a2938060ea82b303ed37fe1f185a10b4635ae13a8d6a9bfb17bc2a04dfb889a33b26fcc0d5005537de0298b549beb08b411282da87e71bd41f947ef850a0a043f7413b815a0ef41f0802b048a02a4081c103027537ce3538948901f0f840c5880f02892ea60a48ba89be311346f8428d86b60a345d34ba5860a2e926f8c14d08c912761ad849d035d1a9e0ea86a69bdf01fc2268d6d19d733b437046a7861e08f233bc1150f42052406986768d3301fc2278bc10f41005634c801503cd0a36353828c96370c3c0af8cb919d62c6c04946a795ca1a9a6f6c5f1107937ae187832c9bd302cc01d808e9bcf0c3c0ca413b869604ec0ca48d780a602cc01d88d69bcb014c01e8b0297c700845f14de3854a0aa40fb4be5808e2f945a2418f80b2063a6f0c44d02a6119a6efc17d0281061605e8269030a02a26eecc7307d9376e280851e9bb30f3c1e589f2887b11fc241843c9403125424f8a009baf05645dc4dbb876a36ea6eac3d51959374e48887a1125d374622684471399373e227816b0265373628082630481372e280826318c1050e15582a70285372627686b297b311645ec4dc783ee0c7c2914d3f893634fa6e2c6551b8136d62808db49b8700a409e4dc18dc635026dfccbb010536061f08187015d355e1f080b0978f0ed41de8522852f2bdc5e341098b4a042416d4237852e0a6417b823696d70f645b54d539ac61b8208ec0c50239352e05c8d52984305346104a9b877e2a6a613c14d184d2d9e03f8b6696bf01fc5af494b87a2252a2c0c1a10b0130060a98d4a971b113c6004135829e04d2170c14d1719065e1708196999705346ab45ab895a36022bdc57b0b550eae01883aa8c870a8432146af853a1aba619c3d719950cee19d8c329833114460c4b7582fe2dd25abc15116ad0fd61f083f49b7b14045a54d29808634a268fc3c51a3d300e2848c029a030bcc6804dbb877a148215ac579056a07da14dc0c506de0a6a6dcc34304f536de280852088eb111c23a4db5861e32dc09e4db38caa1b8c6b64db184ca3182564cac90a6d36be151829d006a056c0784dad849e31826d5c49f07dd2aae1e28aaa9b5304540764da787960e741cb411d9b4e01c408e80729b4f015c02a8a830e9a01da6d2c30b04c208f26d1c501061609026d0c4991b3f111c66c4d9d8cba32c25c0c4dd170212226cdc24b15cf35b45738d7895a7014c05c8ad28e7f0c1c23b41c78092071a0fec33d03fa03d439f4ca1879a32822dfc3cd0b7d36660248c1a9b2f111c23347a182921e826cac115183b052460e4d938066364610d8d5a9b1f2c1457284650762144a6b8cd71150d31561e08b3d18a9358e1be844707a61aca68dc44708d1320623283cd0dfe346a5e6c3c3179930ee1e88c8118f91d6e156814701d916fe24d83ea8b5305c41ed8499088e358a2bec3d118f914fe2238c3a874b014c05d83a48733) (ReplayFast.packedGroup 6 0x111454d89e104fa149c01a8b570e72034c0b285530c1a12b42fd83070f4e1ebc22f837317252dce2568b728bcb051c04386550dc61792683c8bb116e316a62ece110a8631722f2cedb1c22044445d88b70bca31765138dab143517962288453077e0f7c2fd85431a0e147c29b85e518b93b6e1ef8111130d2a6e54d8edb14353b8660589bc9db70e6c7088c7d0dca19341d18a131db6248254dca1b1c222aa44ab8a9b1b36288a54dcaa912ae286c1ef8e11022222ec45b84fb1536248476c8b709dbf17a46834b53849635e432d865915e61bfc5cb83b116a5384650983cb143526ce50d86551ce2255c509839d079626cc5128e1113c23b7663e839d0dca193476dc04b181926ce50d8ed50dc21b9432689b29db3316c5f549b39426012c1ce89b31daf30344f049b3879e0e743658cad08160f8432a8111030e12ac2448455137a39c44ab80b513653b563928a129aaf057c58f44c380a6355a105c20b098613a25bdc16718b118ce043865b0cb22bcc37f8b7b0a2d03fe3198ad481fb03f407f80aa9da713f42624ba38cbe2e8a768c4ef049638d2766c0ad069e02aa765c1571c5b056c4a7447d88fa11e41e04cfb894638b206dc3fd020a036a367c6cf1b4d2cae428888119f60f4416582c9057e0b3472c80491656194c32f8ecd15252cae0a18b2b028e23e267dc39b1722050a428c8811d960aa41538cfb10a2329c767c24f047921460238a8310a133ee67d8ecd849e3a5615482a7047933ee0228cfb0dc2197c1e882a905563a545494ecb806e21841268e4911013b2633c81309d8f0f8c1e04ec587a22b7246ac455054e0aac46a4ec387be2c82760c24f1c35331e0b08cc69d63086c55348f9854e0a9447c4cf988022cd247cc36f065123560bf814491570a9c155817d02ba04f2430ccc111f1213e24a8d9e8287330442781431d3621844558eb10ad62352427c84f1d62092c67c86e31d7f19545be4cf9919e33e40a14eb19d6221ca75ec2a9054e2fb24a5c6e30dc2195432f894a9d7709f475a492d87c607bc49680ae99f333e475cc2cb05920afc16688cf073a3a6c72c4eb780a238ea047c08f07722d2a758c84f04fa3ac25eac39d17a93ac67558eb100a63ad616582c905520a9c11e82430a0e09ea759c39d18193ac675582a9054e2aa411e80a101993abe26d8a789d5b033455448a5876211a2427c84f0287050c4524eab80862c0a0a1c14311013a9e0008ea69d53305c753c0051841050e0a1889587a231e20a1c873173a3a9c0a188949d4f057c44a4b9d82ce0f440698b9d0cfa1b9c6b64ea38132197c37083d11ad93a761e8816716263a4632f86e11ad939d63708d389c4b0aa41538e7498cf00fc1c4414385920b3415382ab027a319c0a14c6998d2194a660c2a9054e3302431c24f0f35214e1158e90909f22944608ea3109e3a747128862909f233c5ea806f109e214c0aa83cb09422ba2751ca8d1181389615482a71d45052e0a58e251655218e037886301a2214a752c26b07c613ec2a2853a9d4709ac3cd4ea19d3a3a7e16582c9057e0b3472c4e9d873a233a574c03515d1203e22a880e9d37014c5414b0782ca2c1a74ac047005538ee0698c208017002c0088cec94bf10041c6490581a201bc52f83cf1c7631e44824e3b81a2297c4b383cf153736cc6494a5f81a22912377c49914bd1046377841089cf00bc71d41f58476359427381f487ff135454d831707fd38c65828c30995733443718ca097ab012c6a587248a3b100469443a58b360e5a068ca8d0a3a25bc28e80d107490ab6246841d092104ee33c8b5681e7062c05840d1805e012c03d851d01a20df465584ef13ee04540ac8bd515f20e6c47588e70cb6194c32b8af31c1614fc326866d088a113452c8061139e084c0c580f307c2131c09d8a650952122424684150bf22dda079c48f08020ab40794cab8a3a03440378a6110260e6c718451d80de14746558e95121132ae4a7851d87aa147463cc4a11a8930c62eb846a8a3b01bc48d814f82b61cca068c0d1143601bc4908957073a31e44f040d18a3a034474a8cab129e00cc025837d00f609345018e931b9607444da814f01a630c2655ce95129e0e740198caa9d2b0e740258d171a971b943268c0c99570f546ee40d193ee03444b74a9187c2062c54847078d32251a0efc16b0f42113c38340d18a3a056403d803300960df408a80d11926194c32b864d0cda01840ef80d31b96273a068ccab022a056403d803300960df404486530cae1934336806103be03440698a61139e13bc705853f088a29640c58e8299570934530451d874a1474037891a978314045f5451d978201bc48483d500de01ec01b81590106194c32a86e3094a31f41e1837d0736216c42f893d0a9217a428e852109aa13b45f78bf70a7e0e2449b802118312f065e08caa8e6b0c3c630823d077a1cd2655c06f12112f060378939049a246c1ea8ae69523098c1878b37016115ae1ce8c78874b01bc498413b8bb6395205dcbc1176101be037822b1cd201bc01e80530176098c0ea813a80df01bc2b583a511fd15ae2b5869d807e0e8c569456b951a01bc43b856b00de3a5447b456b80de22ec23680bb00a601bc16982d904c602a40ca8a91076a1a740378dcb006e15ac2af84db11f62dc4126839b1c751a76475806f80a62a0c03741858d3a)))) (q (q (ReplayFast.packedGroup 6 0x2b62612c7a10936052408a8c24991f0df47054c8782a60f740b38b5f0ca63a9c6484b1787be2c5a637cd2b0cb619542008af30dc6339a633c2750316130a62ec3791c71315e1d18812987b02cc55445198dc614643704bbb8066086c0324b938d0a05e25c4c21b19e12ba61f68651181d2abe3718e4495430f2c1ce8c8e8d6b13bc35a8c12953715d426d48a589de337a28bcb71007e131c1c4851708022292513c4d3177928962038388944710041c34a21849a13bc71a4a1b860a36f250ac3dd18ad284e01f83a300e128361258a1493c3056c5508b7c936700dc042498f86a218124abcd0f149924861a4824291731e9c55848b5956222d43d3c6170f4d22d6307883a8f4f1874426477f98de2a4a3a8c157183d1c4e0ba8bb114fe3162016c02d14351b9e61e86608223375c0ac8c510e060004048c65d1921023624a8447022100b60168a21092a111c04889210e26255c67c808d0223119437f86e71a810236088814702ae02344f04713805a288424a8e110222213c0ad8ae908020e6c633459381a60b820fec161155d024604886e30caa1dfc04886e3160a00b45108447092a07f42008465028e2bc20fec0910dca1934694839b1426012c57881611dad02460168d41144100b67088a1b005a1954371871307d900b60488a0d005a07f44c780bd13c201bc49080b71926255a0feca1b0e260244506802d1c221d44490804903fa030c4f08d4b18f907f649080490122384445a88b912ae00bc0ad80830b26194c32b865f0c9a2b7404c81fd181d1d463898091141a00b470880c5018227846c589568e270244506802d1c22286c389895714260e7449080c518f22782389ca1b0122283401680c119c5160e01f8b710712164438940918b0600b43d389570122278450d8e11017e248405a898f009209f43a88b89152628941278507117613743678a1291770f7c2a0853b0bf6154a3a8c02d0f4e255c04889e1143602fc490865f0dc23b52048ca1b0f4e255c0168e111ada1b8c37086790cbe22ec059898f0ea2024245dc7a712ae024413e819d005a03344908e111ada26cc37147a7805a38443d38921143622ec4c780b913c236cc2c18a23137b092c5be48bb8b06288c1258b7d1176194c32f8a87142522ee3d389210b06288c1258a1b007e384408888bb116e093c12a8a2507be141c6268b7d0caa1b8c1f783ed093e0e6c5138b71071217ec5de84bd0a811e9e2c18a2304961cbc32a86e31daa286a2c1c5010b051d7e05e80d08b07286c50987a7137a1d7c32c86ff0ca62a0408888bb116e160c1cd839d124200fc5b8838918b613542688401080e15e40a88b57089a11a423283050bae127c2ea85f9144d160e2c1875e8f4f286c54d87a7131d2a6e2808a130ebe194c3d7c65f1b5a2a1a3d3c7af0f4e27823d7c75f0caa1b8c5fd8ed512411e9e3af86550dc638446b6475f8ebe1dfe65889568ebf1dfc016875f13c202fc3d3475f8efe0014000802d1c221d7c4de8c21131e02cc3d3475f8efe00c450d875f12411e9e01889208eff1dfc65789568eff1dfc4f0878382c22bc23bfc02d1c222bc40af89bd01a61dfc49080b3131e333c610477f95e2057c4de80d3143612847088115184e263c4d986e319ba0faa3afc02d01822834059898f1c22044445d88b71426014459a8bef152e28947488a988a3319e432f8750843f197c54c402d9552255c65886550dc600b450d8e1107d900b610f8aa912ae32c4329865f005a289408888bb116e0e6c1c4838b0b221ce43af8c5b09a20f041f0898f1436284c3ae8a87141a093c28c8241177a0c5c4de475f898e2aa44ab8cb10caa1b8c32d8af30ca601ec0168a25144613bc50d8a131a720df464e8e0a8e731404389c50909b5087e55489571962194c540865f1c22007c011821f131e00fc4908add049e08f41828b57061e26f210fcaa912ae32c43298a811cee351c4de816501a6336a048cb1b137900b60168ce9028e0444048402d805a2aa44ab402d9436284c10f89bd005a283470885190b06020c002826516920c146858bba8b073844684451982220e6c1ce892100de00fc4c7838908021134658803519b2194c60b8493093e197c4f08a2718b2049471f44b78316123221acbc5060f13ec1ef8ed8839f0f7c739402d87be22ec45b873912ae056c016821f137a11340e784fb17d6316c65884fb0222196432a86ff0dc611a462e851a839f087c4de844d060e2a6c4f0873912ae056c016877f1446092c0438d2b0cb2124c37f84690bae176c51385fb06e6073c21a8638843f0444605402d8e72255c0ad81111dc2100439c895707be044410f8653010e38f4125802d14460e3c27d8d0717d5087e22683070ebe1ce44ab807b153627841ef8e11022222ec45b8a810d6613b41e0821f098e316c511824b010e196c5798ba7144e12b43c0845f0a31087e200827d022222d445c8783071e34542c184b7003e248411a84cf190e1ddc5ab8bb10e26263c10f8217067205cc3584739860e2aba2f2c30516ad0c1e1838957153605844f043079db60efc08888bb116e0c1c1258a23196219543718c5d18b6147a183cedb088a051c70880870cb6196432a8af30dfe1b8c2f28a23060e175c23485190e720fb450d4739898e1004088839b070d0c1e3c985e5028e021c32b866d0ca62a0476d8455137a) (q (ReplayFast.packedGroup 6 0x18dc217863a9a0b0f0c1c44cdf841600aa640c5db093e320219dc33b0e19331e2d28e0c993f127c7398ba68393061c0e44c8387a23a2a640cd33184d187642188450c3a20ca625ccbb1809309e65d8d3498370dcc5b94c178cbe13bc35980111531003e123800e97a707641368bde975f02d46634b4187960e7463e46b18d621d142d64b2b960a1adc64f84668563111c1584b21892a111c6414b078746089e255822695b712542238c809507092c60987270e62197c32e8a99000234d2513c477049e17bc29e49b3873a2f4a47ccd5f03c9238628083c707810ad60228b770569235e22985f915621232463cec90cc122f618b8b4a916f0df40288b26916308fc12081db06222ef243dc24b10f6280a43fc50b06222d2a43dc247005a35244da8dbd060a2d5c56d8cde90cb29e45138d2890c714041e18dbd03aa135c0228dc690a70b0413d485187460f8446b479396820fa236dc45d11491aae1e38de884b70954393873115e6027436d86ab0dd21d3c14486191a7108566ae8ca707da2ba410a821d0dc2197c04c833d01ea096a3abc3710c6d1d2e126872e8d5b178c2bc433587be150c59042b180fa399a14ec29d066a1ab415846df85f62b522c4c34f175d0bd62c482f5056d042e0858d048a5731d43a4852089cf0f3c6d5447581a6309a1d5c4ef07ba1b7a152c8c1011e0a92155c40115d9023e047806f05560e8c0478b9110c222dc12680c500ba1e4a155c2a70556050c44f887f006a3244329865f075623844638c1718b22c1c44743ab8cbe218c60d42a59182030c15242cd854e0aac22a8d22854b239c460808f1d422142047c2a5011e21b2154cc4b0a3a0eaa152c52b0285030e1318e9480bb330402e8e970a9d017602e808f91ce23e40a1405d811e00b402e8861049a21ca047c2a9054e030a02ec2a500ba2a34037808f05960b2415f82cd11ce3ae472c84e710e5030e02280c2847b1d2c39740c39cf20a4411e405d91ce1d5c23a808f10c20a9442980c300ba131c6d9405d80ba21940228de280bb0b2c166805d1d55030e430850d028615dc2b3839b10e6030c5558eae90a72cac016475788ea023c1e782cb05920afc15482cd054e1d5c4d986530cbe220472c8ecf15b91d5e0a182a50a572e2c4394475811e0a9423a852b10e621441cd8881006e00fc43082a9054e021432d865315e6197c60984c716e20ee4581804710f2093c12245bd88ba323a295c8610a5601ec5958b7d0cb6194c32a8af30dc6145469c845d191e22c2295c85310c911d6152885310c214342bb856709b63a42047c08f11f911c624c8474866f09541ee877e813b0f3c27787270db614ac39886ab0cbe09543a78a99013a0a241718337001611c46c485bd0ead218e0238a828b6f0f3c277852b0cbe09543a78a99013a0a2417185b7066e002c2388d890ead133e25a87190e0a133a10fc051043d1b1638486c505710a9604788610a1a153a047ce2510c63a8c16582bf05520a9c11c88c110b6239c0a1808f016a220402483d1054a3a1c73b42a5854a2c52047c2a7011e216c743802d0066356c46748639d4e3a8c6608e9b119e218c712887a90c70a9c15483d710c615dc2b38a870cbe1b8445e83ed0736230453c885309b522f671288bc9d4f3a9c04a8eba9d4f3af44404ea39d7a220443982a9054e1e6c12788cf150e3afc3304e979d7a3ad2748c3a314f13a1e6718e9e9cef218c3bf4e7582a211a2739c66b07dd397e19e80f50d6130a626a8c289c8b211430788469207056c481480580ae01ca3ecc7d5100a1f62095c05f025511fe23f84b09c7f09340164ae987a22ba22fac5f5129205644da4e3987b6397a3a9c03d168a01ca2fac14d02a6253a237c46f067e17d219dc7530675023e020808e99a70ed41db848c900b186c3ed46358b3e168431a42678c1e2012054c05b04ce02a2103c20719a514761cd851c9c4304941d18076812302443814e1182ae3142705c5db15bd36ce74b8d169b632a1460d4b3f9926056459f4dad80462d726bec3d102ce3a8a13bc3e300a609dc03880731d9a03f46be4d8b841608fa6c2ce870489352e1328b4899a7080c0154c758b96180a54ec20504f5142602281d5156e38841dc850916ee340c2bc859503ed1d361f18a9c845f128463a8c7c844f04946b4822f044e334c0c48183021238343a64cd39ad204940628e13039a2cb41b3807119a61d320f4c501048107960198060800f07a400381e4956b158455a4d4782e2059c4eb4c2998b630a264ccc5b193115f61e885190af934960c181891be9344e6768e749a172fcc53f8d12802f005c0774d079d2e34e2550c04b154133c624c8cd899d300a40a2427984f207ba642c16517610d8e71e81531a490d8619c85ba85730d8c15c8360969f0c5c5a74ab187760ef42ea48b58c2e20223d3c8b515621e9c41e45bf8b7e321460d4ce79836321469f4a958066086c54a4ce3843600b2612c16b184922d62f788b499bf00d471e4677806219da500c4a114011d3e1ee874e81ff0bec07f48f982c223e266ec5071b61227e0a1889e964f0544593409b87ae026a33dc07f0cf52e0e1ef8b8299b7172c1e04ccf8caa301253dc1150ea1167606981510b39003e10d802f180a29ec32b800f1b0932be1e58e910eb9327622a818b0d212b6602885fb07be14f429b824f09ba) (ReplayFast.packedGroup 6 0x10044278c30922f17ec5c148a78eb2170244cc9e9113a236c0dc83af113a226448d83a300a600fc28683cb005a00dc6028c271902194c2498495150227fc5038ebf0bf632742458cd301b62dc45b68ba0913322741d781b90286229c48b889913d600fc1d18dc71a0a279c200884e914f06e448d8a03074622741d783c310262dc40a1802d180a19543718d41186122764f488a713d20ebc44e81b9140a246c1d1898b14061d74409866113e3333c016489d913a27a24eec4ef00f600dc1268ca31612194c32a8aaf191d227644e88a7875e21ec50280350b7b13bc03d83cb184e34d458485bd0ca522761d781b9123622741d18813140522764f4803f02860e8c0168c050caa1b8c50188a91a820f0c68289ff16e2101c1f08c2891370c2c13882408cd7399433584e68d6f093c45845c19dbe13ec1f1874d04ea368c5a48bdf0622076c10585790a8211442e644f98cbe325a1d7c185129d0ce62a38aa2830b06145544327841615020e7c547039d06160c280c10429096e12a8ca683cf2ed4370418593d20c9c066825b16fe0ce44f7401b80360ebc0c281e6867301441be83d10a0e2c6c57889b5028e11346b8850700a20f440698b9484b70ce46ec8b7f00fa17044f989f104b613e460b425b913a226c0a186e107da0e6c53c8d29098e101c12d824913ba21fc5bb45c19d222dfc03e844d114e281227cc44d1d210ce601d832715f6057c4da8e5313de149c286814313161c4c19c839b186229e219cc3cb07da0df4226807f0dc61b8433c86b70d962d5c5d88c330672170425c8b3109f13a961d18dc69ca700ec57d815f13de0c9c6ec89b506fa1404431898b00a235c60168039164d2f963708bab8cbe35c25bfc32713152b6627d854315b12cae5958660914f1d743308e091405228e5d58b7e864f0c9c5544529888e125423343278166085648d81b993de0f2c1ce81b9006614a410a894f049a377210ac9ef0372394c45188a7064e09f41ce8be5042a262a729c9ef0372228c4538327073a034468b8257131538ae019804b06fa1b841508d918dc21a4c365859b1b4d168e2d18e528a53280c0dc832713de14a427d85451b22262c29383cb073a229c451869307d6328424f89ff15b2281a6c8c529064e356e7528b9384162d72294c1b913de0e745c98528986322a418389fe8a53262c50288a711460b9e12b8d1684b314046c3425780fa00cc1e5839d06fa1b8c370865f0d962a1c62c8da7195a356c12b852904b203e410e86b70a7e0b9a5c9c3270d9f3ae4502469380fa00cc02583cb073a0df437186e10dca197c365864d150e31646d38cad00ca080419e80f9043a1a4c35c86850e42138425c86b719a211340bc42e78d2611345c941b9805a0c9c65482e7064e27bc39286e50c9a1b8432f86cf0b360f2c1ce894f114628140178c7301a206e44c542e793de0c9c546827d0d9e166c1734b1d860a2c72173c7250dc2197c451898b150e0b9c62c4be5951a0c9a173c03104431b3c100839d1ab62ba417382208b2b0efc348432793de0c9c2ca89e914061c94371865515c6253a2cac9ef17ca27bc193859500be00b45fac8db1d5916561be87250dc2280c5028dfb1d210c9e4f489ef064e1654017894e8b2b0f2c1ce8ebb129d0c9e4f78be50b2a27bc1ce805f028622a40168aad180e2f34066814708020c9c56d89fe8b2b27bc2ca8be5806636444f44be39a3e10041e38af10a46051c6184595806227bc0a188a9005a135c5e68bef1172101c02183c7073a1c946ad86e5042619345f28be303e638ac2ca8bbd17ea177c2a847cd8bb6127c3e683ee842b01241e8803304293afe0b2818b176226d275dc87b1bb90c9e6038bcd09ae0f1402284fb165222e45de832703ae07da75cc0d113dd3abe0ae830f1bbd0a8e280824485430a8415186409d5708243a34ba197422dc2754c17507b6054c60a4b478b222d1a753c44d0e793a8e1cd8d2883fb02d40fe4ea19a8a0e9c66c4d3d880234f263bc05107ae3aa2252cc77094917362e68cdb0c0d2a561ce8a9499db161c2048d3c8db701ec36d8cec9d2f056c484421180ae08426e1c30f02ba370c1224e9589021732289cce31475096e277825b0a253a4658d89b49cbf056472f4e8b8bbe1482743c391072616a273cc15f15f50d2e1a582449cef117435b4349869236f245cc3c70a4518be1aa88b888df184423745858b0a18ba712ce251d2d0ffe15383fe813700bc04d4ad987ae2b6271ac0351c6930de1d18c369b5300c46d444a5879e1292482c19d120938261be8e089ce705d44da4e6783860dea056c0ad036a02c22b3c2bf0ace2b5272fc171182939662268c8e9ca30c841214e0d81a60f5c0288c208d3f14646b642219cbe1a7c1104b2987c22ca2614c3c318512b861628ae09bf305444a345838772160a674c501061e33a41214df59bea33926e3c30707860e2a107c20f09d12a961f1827518550cde125833704aa00045524db3874600fc68283c3186e10242038b710776314c18b8ce9169d36c66d88af8972f2b94582849f0bb639445cb409d813a14526c4c1d51aed357e02a8df8896f11541f084b686870d141a180ae8c5f18bc36f40ff8b0e03fa6aec3a31621342668480868af70bac2bd4c2b985602c2699c0290f35083629b820d0a79348e1e184d70a3d2d0e6268b428c6f))) (q (ReplayFast.packedGroup 6 0x12ce0ea8d890afa1a9a1abc113067212cc0c6c3cb06fa0614250818d078a2a345ea84f709de37bc69c86e30ca2334428684c306ad19461e28d571bd2244a27bc18517aa0f146f4893a898702cc1f9c54f0ec906360c283cb02860f141f9818d1bd224e219cc11307960df40c28143067213dc43b897d1bde2524022818b17aa242426181d51b1215f61368d5f1ae91576187880e89ef044c19c84b387e625ec62b890886730f1419c43f397aa061219cc339030a2f546f4835787960df449d8def1aae245219cc3cb030a050c5ea818d11f6214449c418d955a301c4098bcd09ae02cc0a3839b0802101c204885f045e2fdc0c641a796821b943268eb2831b175c45c416f87c6261a0b6cd9312bd044e0c2818d02de044c0b684a100a20f2c19c83ef19ce1b840d38976867306146be8948857b12a452041a7861e197c22a81a683c7176c0f18e5482db044c0c280511afa12840c6816f005a05b44a4897d121234e41d186e10b061eba155c4c705550a7e1878d54834f31645438165049e067e699814482332d24121827304de12ca089c18d02de0f2c0c2819f094200b44a181131212014c1f786e30dc21b6408c83e30a0e09d45aa8165034e319c18789770f36111c1058dfd08ed069e33c8bb11291046625083cb00de257c1f786e315ca09241be897d0a9e37bc3358d070a2a25fc26384c9099617644a4830f09420fbc3718b0510e221d457684011d962ee466b8977089212a42ae882b0d7e0a7a089c94310e221d425083cb073a012c5a084f700661b8c37486e10dca257c5508b050dba1b2c32680d10232044c6d38cad00ca25f426e81ff07c609ac28383390a8225fc2f785db0c460d5c0d382bd1c160fcc3d1419f831a25ec0b7c16f0afa2c6c0c2819f078a194435bcab31385194602884a1079609f465783ef13b2339c370850713ae197c543824f0b7f362c45d457d830a05bc58d83c509420f2c1f786e3160a37a44c2851d99f237c2259cc3f1cc508760ab8bb8833f12842be851d16f6313c6f8416f830a00b40b7805102da35f458d891482df0614250802d07960df40b78939121a0fbc37186e1163619e448a8dfb089a2d5c5d48743127505be42c818482db2d04370865f150e1b2c6d382010b360e741e58cad0dca19343718b05187605b40b780510b7e01f4250837d006633bc60782a1043a067c37b43ff87be33d4259422180a2345c3708ca70cbe088462c418d830a06341ff803f00de310c4a181430746341443b8bef079635b4370865f0d6e2a1a1ffc185094206341ff802d0ca224221ffc3c7030a12841e5837d02860ffc2a280b7178a2f5442f890d15e20c1c03e8147126e111c5958e7a87ff0f1c0c284a10796050c0168a8d10b224ec42f890d15522bc4028814707fe0e6c53c8d2909a210045f78bbd1c76245418b8241049e0a4c54385211c6219821ffc05115e2217c25083cb18fa15f437186e1122a2c1432f86cb150e0e54127840b0f3a2f7c0f484d100520c5c5de83fe90b3128432840b7878e02dc5f4479d8a022f8a2c9c3c71bb506361e581850286063427d802d0b26257c27b83c3121200fc1d18d051d9610043ce894300a238ec0468949152e25da3cec87707460f0c5b884d50b81164e1e5818502860f1c3ce803b15f637a40a3815f07462cd4200885910ba2ee437c85930cbe39ea2c9c593130921764d58eb713ad21666e38c1111063adc44b479d805a06140a1804315f6057c2508859094213ec1e584f710be24546b686e3160a19e45f187a1060e24da27ac275047d06361e58185028613d40c6897d12be21dc65784a1007e0e8c4a18d6d1a0a3b2c3718401160a37c45dc894912ee0f8461b418d805a0f2c1be818502860f1c250885d11860e8c59a8b71080210242038bef09a23594629815700721e744ca805118a228ec59389c3062e07a4121802903b2390c0c6827a8f3b2cd41d180b300a6284c21884230f392176250885d195e34e43718b05166a10046f886ab1636261242ec02d07960df40a188ff166a2fbc01c86ab135e01445938b1b13b113d601684f5121213dc4af44f5805a128427a8859924e19460198115154113d6250802d07960df402184f71276216442e8d390dc62c1433c8afb028e2c6c48a844d09ea2ec227bcb410ca22a5227ac6ad1be205a45ab846709ea13dc2018405185e16ea13bc03b016609da454c0cd18c51ab603f8c708b2b0e8c2fd869119a6114c2288c2284bf0f7c6264185830a27ba108c545123506e61898ab0830b06e40c28ca9042108562ca8b16842308540c283a3115206e4115803f028607546c48da503ea339461f825f042106160dc821500de06144a789e713160e8c2c186ad079600b450180371946194c32a865f0dc62a1c1278ecb113235045038b1713fd279e10a83a3030a06e4356803f078615146828b710b22101c268826517be07a41058abc9237178c65246ad929e00b43568a0513ba280a356c3a3129e00fc1e18d0516e2164420384d10a02246c290814311521ab248dc549196a0f2c1f7849f140d227618882429133127c6df43af862209020dcc9e9075e226444e81b91236279c01a850713e52abe01b802c93e70f2c6138d351902124c24a8653140e27fc32f86cb131617ec62c8051150e27ae0b2824f1705279e1d1803f0286280c1e18d0516e2) (q (ReplayFast.packedGroup 6 0xf2c016803703a60e6c28682530b0600fc6138493180a1954371865b0d52091c092869d198e22046a08c81135626c42fd85bf04e6093c143828904260d5403a8ce5004e16cc1818e5b0c71094e01683cb180a195437189b3121a35046b6893701d206120e5c01d0f5e044c4a1802d12be071e34e8d93121103a60c3850716aa009c27a40dd824a38da00ec0dd003a03a40168177147600fc46188c10746071c6e38a3c838f0e8c02883cb0a1a328c2c186530caa197c36586e315263164127816511761374184840b1c5236ac5204177892a0f2c6a240e981ba007407483cb005a30143298173048e071c430803f0cbe31640b280511526093c016803700fa0df41d18177039608644808dc6843313ec19a41cb874629d42c184a9039505de53688f709f636cc0bb41c7879600b4602865302e6091c01b8c2703a6124c1cd81c6839717ec08b41c78a1a160c1e58ae7030a197c62c80511526093c03e837d0b7e29c4092850d0b0600b401b80f902ef03ac4eb4173848e00dc0b6c49f190504b65cc8ec281f3059471b40eb889a04d406983051b0903a606e8495005a00dc1238c8281c30c140e882a281bb1ebc4af801d0f5e0374430897b01c225dc01f88771d4903863d7803f12f60f0c2938447092a03841cd838908021c4c4a48d410dc61b84582865f08ca31640a381651b69038624a844700a201f41e5837d07d613dc37186e90dc21b9458286970dba197c3658a9318b230cc661825104a605dc35b859b097211cc2aa85590b72138423184670e321c8438b87050d721d1426680e901ca03ac07086410c86086400382810c46169c17640dd8226007402887af0796143406e839b005a21dc4398583049200fc09280df12fe12bc07c897716ea17ec4a4844d022e1a9437c85bf049e09cc3bf828904260d5467285b3088618e420085d71ce9045e028865f0d962a4c4f58c5881f31ebc1e580df12fe01446a086e10cbe31645e881651c6e252206fc49f07de1b8c64f8b97098e34f206ec50d00a201f429387af07960fb465386e30dc2093c12882530d2e197c3658c591866330c26e859b01f200b44388507117625dc27b840d09e213cc27087190e42092438486b9055e132c10c8006803b0374493801d01ba037c08b8051079635041f7849f005a24f449b8939180a150c2fd83df0ca62e8c632411793e21b8a06fc09b01bb037406f81470e65037e06e87af012a0324293802f073a01441e5856b030a037c08b8ca107d6124c24f81c71482195471e855b0c92018c1b98d2c822f15ac017839d00a201f41e5837d0dc61b843728e2b0caa197c150864d115e332206fc02f073a0f2c6ac87251bba1b8413f8bfc81bb0e7400e85270f5e0f2c089819d01ba25844a8886710d21a4c1f58ca1093e19444ae40dd803a044c0ce8527005a0e74028807d07960df45c48033043638ac32586491916328432f86cb0ab62a4c1cb8cad02e61ab412884b90d6e13842ab86f50e3d007600e80dd124e007406e809b028e01441e5824b010e194c32a865f0d961b8c5498c5907de093c0b284930796350424f893d126e141c48b40dd828e1ccc06e401d8f5e0254064801d01be03040c287af012a032402883cb02b2366c48e84a1006e36c43c08899057a249206fc7af012a032402883cb0136037c48e8903006e305444c8165148212bc0e540df8f5e0254064824b02b61de204dc7af121100761e5839d1dba0e741e58185003a037401781d301be0e7445788ad136e026c73840dd8f5e1a144af401d825a06141ce83cb006200740e980dd01bf093408b8ca281bb22bc4568cb10137195404d401d8a4e1ebc0b68031073a1ebc4a88725003a2ba437080df01ba156a0e9c24b1bb9045e575865507e1024e6d68092803b0f2c02883ed0dc2197c04c86cb198603e461986e50c9a1b8c653825104a60df46c9859b00fa00c460782a1003a045c25d81d2904f03640a24729888e12543948d40901f2b4c4c247af81021e0c06040dd81ba2b6a2adc65f0d96156a3cec5230bd215423a1c3051a951c6e5438a7f16ad1bde0b08c468a3b2c1428e46bf8942061235dc16115f51ade32f86cb150e30cc12884b909c21c6c35d46859b2600b22adcc59150e30cc661833d040203e40bc855b0d09194656c8a408afb38ac65044f79aa63282259cae5174e2e6c5cb43f388a60f021f8c493038d03ce1f080f286af0e6c1f841e784fe209a060c113030a03040f384a107960fbc37186790a0e2d2c69b88db060a25246658942845f093c49641e7830a08bc0f34339878a302a117c4a107962f941f741e7830a0f2c1e284a103ce19f466a41e791b6141c5a58b1f060a057c0d3cb57130906362838d368183044c0c2818d0182069c4a1807d00a212846be897d1a721b8c3708e090cbe11145438c59049e059414f8948834f06141e281a700a235f40f38caf045e355c35b422f878a355c5ea891483cf0f146ab89d8834f0f141e5837d135e37bc6ab89848183063408983cb030a03044bd894310260e6c0f38c7c818306141178a73135a01446578a3d155603040d38938845f0f2c60384d710262f340a3839b080208bc2eb85011171063608983cb06fa06140a18339031a0d5c02283f312fa37bc43b8909096625221f9c50d07960df402f839d12fa034427780cf12ee0fcc59044c3807a) (ReplayFast.packedGroup 6 0x87c0d344618136056c693809a881b031473643f3881a0fcc21ac15b01350fce1f9809b003a00d40418bab0ca50fce1f9840d818229ca1f9c0c1003a236c4d640c198ae007204dc09b033a0302117c165045e0a221f8c813085a2f32110c3a31721026e110809b0a0e00743d78b4b1a6e2adc1828949049e1c6a1bac1650b290a061408622862712ac3008bbe84431ebc4a1809b11b6007204dc7af013625f20a0c15d0626050204dc375030a00743d783f104fa0fcc4a1897b0442026c727801d0f5e0df40288ca71c2a093c6f942218f5e21c443a801d03ba0e74018822087e71ebc00e837d00de25ec484839d1c2a2dbc4a443f18f5e00741e5837d07e601f402883f1153225ec33084ef0d5a33444a48e4112ed0fce1f987af12850fce3d7801d06fa1a7404d839d12f6385470f894886eb00743d788770a1a21841e1804509ae2f340fa837517de2ef429185c91b790fc63d7895e87db13fc1f9437589fa38121b3c50118c10c261e184fb114d0b9e1e18b2e85432bb46018bbc84f305f465f41e3818a15141328b5d1a960a64105836706f22a8c29c83df0b9e181a089c35304f101e60928a12803b007403c8113054200b40f187af10e20e7413e82a5033a0f2c64d894305ce36441f642e78f5e09f41528c9b128621c443a839d033a0b9a12bc8c718b1078e03c87af12ee21c443a802d05420e74089819d03c6328412b830883c70a84016803300f21ebc025839d022600744a18ca1092a111c37186e50c9a01940f183e712f9078e1098ae5017a1ebc43b827d054a0df413181e312f63a4c5e98295004e0dd46a841e399d6078c3b084af12fd0fae13185010cf50c2603e839d0af9078e0f18e64854301e43d782a107462422150c01d00f2044c3d78877121206040628125061101e603c802c838f194c6bc4079806e01e41e5827e80f3061401b801d0f5e0f2c0e3824d07e20fac206807901063a5c1ce82a107d901e600e83cb0ca6195432f86e3150e093c03c827d054a217c49c8937078614044588bdf03d200a401183111832314c1c7440d806e1ebc6e280831d2e0e741508ca087d7061412683f104fa0a941f5814f07490fc613e82a50746089c1f588f7066a29b21f5cdc519610cd673e8180838f00740c2827d054a00dc04286550dc60cd40e383eb10be350449b83f112720f0c12c893d09ce10d449d43f1806e0214329865f18b20594543824f13ba05b449d821512790fae01b808504fa0a941d180c5024a089c7318dc511ee36940c04335806e021432a86e3003a061413e82a507960cd46e28079074b243464d8936866b09f4152806f007e0e8c062812511060474184ce631b490bb62008d04830309f41528180857b05940ad8c14855f11346e480ea85472e0429d42a1873a014401b807b07960df43708e2b0d960a841d28256838f0e7401b8c72803b1ebc0e3801d12bd074e6688dc0803b071c00e8a3f038e0a8c0168037007e071c46083a303a6061446189dd192205642508a3d0cb212941e18d050dfe29045b88401080e2ee46f8846b18a628ec4e185d70bf206e461441d3874600dc01f81c711820f2c34e88c3132a27740288177147a28ec1e18d0509562dc4203815b1962314c60a86530caa059432f8a810dc62a1c273824f148236cc2ef88d70bca270a08fc127023e2b320e3c1c7005a00740e98247079600dc6ee839b180a194c32f875d0caa1b8c4d982af13ba2b9c0c281a790c200fc32a86e30ca62a0456989ad11060f0c2808d0509ce35045b88407136226ac6298c5b0bbe17e42ea8305062e069a157c3cb121a216c42f89dd15ce350449c8185126e0f0c28083e117d6313462d838b070e007c0118bbd1c36389c76941d3838e00b400e89b31276301432a86e30ca62a041e58dab14ee074c53983c3007e23f447f83a31a0a2dc42008bef080e314c42785df14de316c2fc85d5060a2d5c18b89d883a70f2c60286550dc636ac53b89b3127600fc329865f048e00dc1be850d03a6309c573839b092606142c18ad3024a26bc0288a9318b2093c0b2803700f603ac71b89d884ff128412dc1591b7d094e12583cb0eba0954330894b0caa2b941f7808708c214520e3c02d02261ebc0e3802d003a1ebc1e5837d128625f443b887300fa01443ae86610cbe096c33c86e107360e742738d391a8224244bf8977007e094c4bd83c30a0234145b8840718b6314c2ef85f90baa0c1418b8b571291094e572824909de39dc28a41cb9766375200ec1cb003a094c46088c3132a0f8c13f8a3d054600fc1d1869d186e371c0c289c3147605ac75342a3829e249a13fc02d006e0f2c651824d0ca6195436586e304fe249c34e8ae7030909fe1e5839d009632543e68be115d632b465081851482144c249840b030e31ea129c02d079630143298a8104a609fc1518185005a091c57342a3874600fc430869d135a220c1e18d0516e21004203884f18a626ac30083df0956304462d8985190a123213fc25310c200b460286590dfe26cc3d783cb121a217c49c83e309f60f0c5f58445055e0e6c1518e97030a09fc250893708ca0c1c51142af805a091c01b8ddc854713ec1f18beb088a0f0c4d9885f180a196437f87af1d2e09fc49b83071b8e2ca41c3801f00462ef42008e1b098a11a4298851a84ff37146024253805a00dc1e58c270d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x12b431e40b7908e210c30b8832800f001c08c403b865e0cb41778ac0800f001c01d80b70086030205bc0070a1a218405b83c709f60f7c1e084510a8a2f146798c2881c304540248750816f001c01d80e1008602dc060c0c104f108465268c25138d02de02186bb030a2bc40a3850d10c20f1c05b8211178a0bc426885d7052e0e6c69488d317790a5e2528c7d0dc62c142948a4c84330d4c2e14007800e04620b9cb5b0111001e003802c81cf008c1c4400782e612e46ad80e1000e039c24f82750431039e1f1850d10c2038427d88d3145a29341e18beb180a0c1c22286550dc633642008357070d001e25c803b02e6356c14b80e1092a0f3401b8a2d0786086c60282470cb62bac34d839b109e10041c384c7001e039c003429781c224aa0b9c03b01c20a5c13e80c912ce038401d892b0612266c60286530cbe0f440b98add049e0866526821914a90c264cd8c050caa1b8c24a83cd1b56086c329865f04fa36640c2823514aa12bc3c54297807603844b3829706c628b4070892b138e29344cd8e710ca6197c1e88add049e13ec2a2830886c7038401b8363138e39c40a986530eaa266a1b1c90f06c6242a14bc0e119ba28b201dc119005a00ec35584b901c200ec27b849d09ba301432c868f00de06140ac827501c224b410c8165052e295224ec4f7030a12e427a84e501c2149c0ac84a1180a196434786530db22a0452689c7079a113c0b58dcf093a1cfa272c4e5007513de5fc803a89eb00ec27d827518c1139607084dd80de28b20f1c00d182900ee01d811981c2291201dc11903c60614070803a823313740f180e10196266c0168a2d0a1a21841e18edf023221ac0b988de823311cc1d182e709f6139408c44e1973a222a26ec50d10c215141328d4b0b462f7c1058aa30a721c742e7847318a513361e8869f137d00ee01d88d30a1a21841d18b351b8e100452681570119078e5e781e288ef268c231ca59139e05d471941e381c2291407081e312ce00b4070899b145a0f440b98c0514aa194c2a184af024a1b6423183730bd2293431d8495088e17bc23b81651c6e343a25dc84f145512e60708966894b0f341e8899888e700fc1d184071a0911ae0928cbc88c7150c2f48c1a886b11340a98a9e881b055c48c425387ae014412943f3807639e21d2c1711ce50a5e1ad84a3035d05de24b8974829f38f464889b481c305dc028807d003a0df41d2814f006a32c432986570cbe2a04543824f01c2273a0a7c14f074a0a5c1e1801d1822056c65886590dfe296427d8d8705e229942eb8ade81c3034c5ab80e10c890e960a782a5078605dc028801d146a23ac4b78c43171624c45e289f7022a0c1c3a88a5886130f7c5c9853a852f007451a425382ce228a0bbc14f003a28d46ad89a2829f053c02883d7003a05dc021825282ef053c028807d012a09f40bb8863005a091c60286530cbe2a1c62c8165049e00b401b801d11ce23ac27d837d01d6273c6d980c9046a088c3c442798d7622a2129c6bb1cf227dc71d89ce845f0d6c2518832829f00744d183e3029e13ec13a853b041613d20a7c54300ba14340a7827d003a23ac4d18a65052e00b41238c050cb61964354868f045e09e41118253154d09e61f18279107e273c0b28d4c852f00745eb89a284a7093c5bc8308845f020413e89f702b2128c1ad822f035d053e0a78253003a2982111c2231261094e06081768453009409e422399c628d20bbc01d12dd053e00e89a281830f1c3a684fb07c609d47128dff09ea17046308027041615942b0845b16aa12042a0409b859e1d1c564401d8136053c0bb829700a2088c060809b003a1ebc1e5837d12763a5c01a8cb1182a194c63c81651bf608a40c24177803a32a40bb421582ca093c10a417782ee0a5c11180c1013624ec129892686eb21fc5de4177852e088c060809b0796249c01a81771962092c0b68c27126e194c63c893d09260dd40c242af9c022d6455b429781820a5c111809b0f5e0f2c1be885b12763a5c01a8177196236fc32d865318f22bcc0c286db074a249a14bc01d0182236c48642299c322452111c0c1003a218c49c421f86de07541318da51cd2088c11f8229077a0a5a0d3c22b081903060d3801d044203020d3c1a70309030621a821f034e061415783cb0136014401a8c1502ca020c32988c31182030400e837d02ee226451d8a410956165451f8dfb1c32270a157c1a7030a087c34e8994843f026c060824b010e087c1e586550dc60fbc15786be86eb2dd41ba42af81820f2c04d824b010e195437183ef092600d4329865f150e093c129805100f600741be81771b561a9c1ba82af13b10dd632f8c5902ca2a1c127805101360f2c1be83f306ea1c542fd8461877e045a1bac03500f60dd44eb43f3806a01ec4ed83758a0e03aa10fc0c10796026c12580870caa1b8c3298a81043e0e6c00e803d07e61184407809b006a03041e583ef0926092c00e81251c3a331c44081770b7a36ac5d889ab135e0dd44d8446181821a7404d803504960f2c0bb85bd1b5626ac4d78b7513610fce12580870caa1b8c35f83ee843f092c68441a781360f2c63c40c1834e01bc00e80c1007a026c0ad88610136007447d89ad006a020c32986550cbe391c543839b049e2adc28483b91449069e06083f301360f2c230839b147a31e465881850ca6) (q (ReplayFast.packedGroup 6 0x2bc40a38bb88207004c02a801d020624ac0c28b1b0331000e001800903a5066600e821082ef29e468f840107361e4a046c4010119040e3c1805481db09246b740558a5a004c02a8073803a259a02ac3cd092a00d46134017846a1e32009ca6100aa004c37b852d002e0154498896f148a2b8c3298447049601ec6478d6314c613b469b88db08ed01560098783002e004c296823504461db40ce8a6511ce23ac498802d148a25bc1b98ae300961fdc3298657154e14e43268333012a0794172835f0d8e1b0c17486a10b5a20242238d630b66323c2768a6304ba1c8c0fd8af70755008668f801b8aca2a6a00bc01301160e8c00981250a5a1a7400d84010042331c01f801700e62dc41dc80ed0496378c26e897503aa0b741218c0900aa0dcc0fb84c50a6a0c7c31b40ed874601cc5b883b9002e004c092852d0d3a006c2008021198e101c204803f1bc6137440f821301da075c702830d03ea12e42db81f281db206c02f80ed104225bc52289a3074212d41c983d3066e1dfc12886f30da103b61078ad7162101ce0098125002e134c1d1852d0d3a006c2008021198e3ad41ba4021892612bc6cf897480372bb426383a3007e0e241dc83b500261a7400b84d309b2049453288eb095e10ec221802114ca239c4b789a30b66092c0ea8a8308c60c340158a6302ee2d9200bc013024a1a742e0852d002b29944b78477148a268c2578e37006a0f4c02882bc802727dc039801b0a5a005400b839b0932111c0ee88e9126229140258c0d00620f4c08a815717ea192c324864f14c62c1403486cb0d1e323c1ca8d97072e2a2c0d88013081e137c14e80ec802f088c11a801709321ffa00bc4390f6e04543f68249123d0056039801b008614b453c8d29080e00545fa8401098e08d4111840d173e1fe426084bd061a201c3fd8391141e092400b40159a52101c00a8d29080229e42c888e711d624c45bb8677139e2cec45e40159a52100453c84c7081a005453140738a5a006c55480b300e612ec4c487131d2101ce0598b350802291403989a2803714b400d896f049629140cc837d020506664fb8931134636645428d788207092c0678a650b9201ec53189f709de14fc0e3407380a2384200dc01b0a5a1004039896e8137111c0ac84991a5501ce2238cf113ed0156125886f06e9006e1d1803f0a5a2bb41c483b5076e0ee408180cb0036026c679821d0a7601545818073151e089474c40558196009402a81991d060aca10ec7471d5620120afc0511b61006e26383a31aca1c443cf87670eca1ea400d85c1088e1ad44fd8a491d0e269a081c3a3007e0e24576852d0206236c00dc4c70e220ee4178801b12e627ec12581590f8d006e277801b049625344b18cb906fa1c1a00dc21d0035040e02983a3007e0e241dc83b502be09d4496853b0416040c66f415f95da131c531815f043b056c4b7415f8b82006e60987310cba021c4b740178066055c08a8bb90e021bf434d866d002d00561ec84ef002a09245788a0f13be057c1be86991375005622383d918261cb437f8015043a277a00ac21b0066006c00a440d923210345dc86f915022c6c6e945df849e05946e1401598261ad400a872a8bab00bc69745cf86061e922e4c50715fe09d4391802700b224b46f3879a8b87045400742b38566058c2fa8774804300a401045c18492092c4aa45b783aa017c6bb837311b21eec40c826f0b1216043f3452d94b20074526409d8dd21b8404e86a90e6e16da171c5f71a5507fe12584ef04aa0f74541833715321d3c3ae8a1505c614b40ff8d3b009a0cfc34a45178cb6196457986ff0a2d16fe333819a8b7b141c5a545b98cea1b541d045a78c2a1fdc2c288088b47001c1238863143d166e431802c8afb285c4b58c4b1461156e2398c5305cd14f630685690ab617bc29e83568ae310bc21b8d288ad318342b4455b8c1a156c14b456b87ba3122209c6f108251396721802909c915a64238e070e92156e27b861c8ab30e9c5db4557803a28222aac00714c515163058d8d03d1150e3fb88b5101914f627d86de8a73032411a82230f1902de05b85390c4218644254539816e20f430a883886130c244b645298bd6135c0f9451b803a295228acab906930d2454e44f78c12180c160856115a90cbe197881287fb12a4701410d882a0ff206bc0d7191a0432129c14d04a513962b884f687fb0f84272402180420ff2189c4530625144e2d28b4687573af41d544a587961292284c50b113913ee1d18cec85bb3604458429d85ba0a7227bc569169d13d600388ba875737fc552419b80fa0eaa0bbc0d902ed041e083819a83cf1fbc0f387f4893b056c24e44e5830e2e1226ec03d0ea62d1455f80ca897706144f64417892a2932086c417021912e60928440893b05444a24483945212ec4ac43fd87fa0c32003c863000d0d8e24f8a44865f10cc5e6430d8216106a181c32f1402125c25189f485670e947408988845b178c186832a824708b4159836b02460c0a1abce4510850a16419881d050a1ffa18dc31b1b790d4e40186110c362042197ca010dde27f2184c9470b3a25020f9c73b0b6a07ca183c49512f10bc669b8162852f211c422861310650a0e3e587c505061f22133c80304ce20020bbc17719e60c54721410982122b0c241820c82ef0d4c1a7853c823305dc4b640c18bf6) (ReplayFast.packedGroup 6 0x15408d80dd007a28ca06fc055023603e400a80df134600d40288ea9056a274a06fc055023603e401ec055023605741b980150a9e17a46f5401597f2015408d805d002a00f40c680df095a00fc09283a3198e16540c48d250245037e0038a5b139a092c6e8813501130c142de403d94b2001c04080df13462dd4003808902120a7200ac05502360dcc00a818d095e0204003803d0496046201ec46d1ba20f4c03d837d007a260c09a8b7d060a194c35984ed169500f62368507007a2adc27c86a4824733942d98122802b001c04080df08da1834092801485bf0f2c67b41d7996e2f9a083c49f060d021612581070109058600e899a80ef03c44e3405780e201dc02b82328237154c0038550820f196c0eb865281bf17041238a1c807b00f40ea85071a6e23645a5824f04e60a1c083821315a20c74586405580aa07cc51a80558d3a037c431811b01be0b7c0038055003a2f3c0b0431f803a3a844b5411b81be015416f8bcf003a046c4b342df85be1a744d142df81be2f3c16f896e861b178c29042df8aaa0ad45224161927e26344cf849f02c10ad6659875c81bf022c02a82b501be1a7400e89690236267215ac0df14c104664b8869d134a32c4329865f150e1d7412788d914cd037e045805502321a7406f801d12b2264408dc49f07a2351208cca3501bf01542ed81190d3a037c02a860d056a0074411824b12cd046602a80df0c1a1a7415a81190f56015208cc69d00aa037c306811b02320ad643f82b50abe17b215ac1d51d6a21fc2f685650ac60ad208dc5db00a9046602a83a3108204943df819d00be046442281b703861fa441d80f506b216e408d411987461a7402a80df007e1834411824b1b123ad408c82df09f62b5216fc1250926331c091844110921064310883b06ca37d206fc08b01bd07d601b824d19461bb465d40df85be037c2ab82df01be07d434e805505be037c1268037003a05b44c842df946a037e16f830d01be00744a940df8492015418683a30d3a0b7c00e80df07a224fa186c3a30d3a0b7c02a824b061a00744c683d101bd0c3601b8c8085bf17041d1881b00aa170402f896f11ca23a41d080c11c6a1b54202840309e213cc36b421d9a1a23620b0c3cf189503060ad85db16fa38d432c83b11cc102fe3ed81bd1089015605f851b00a902fe06080bf02c105fe00e8a528183015428d821d02fe03020ffc255180a2a9c32982130cbe01d40238a9881830c3402a810300aa01cc02a821d003a2fec02f812503fe21f44d08cb10182194c06e8373133e2a044c08dfb17621da42c0877083ff092c00e805f07a207fc01a815b1962351432d86530cae19645928af3150219b437f89cb041a03c20ffc3d10496007402f803502b632c46a2865b0ca6195c32c8af30d521cdc540866d0dfe08346d780f103fe2dd444380c083ff197c00e80dd111207fc4e440f1889a034c5d88b5708d203bc078836105be1af433985c6841b100422f86a315d90306658815b095604941d18cc704962fec1ef85fb16ea0dcc5b985d70bce145c0c183b719a608342d580c1090d0c360f9805486130dac1b282da83c7054c600800503c50ace00e89c680ab022c02a429d82a2274202aca6500aa08740bfc4ad0bd20dcc31a863b0bf233042ad40dd895a05fc06e41098496056c044c5fb095a0f5c0fd808702ca194c230871480ab042410e8bfb011229045348a6b149626a41be8055089a2c944ea4089821208745fd8089146e256c51c8a2913260df459289c1089a36740cd40898566051c084821d09562fec5928373011225c44a0896312e60c244a34089811232c4329865f053a196c39b8af30ca601ec45285d70c7617bc3a789971cb2260a044c03500f6299c52489a713a6092c044837d07ae11340758dc90ca50c2622682bd86fa0152159c109043a12ac5fd8b2506e62b440b282b3146e28e45148993138213bc1be83d5057a3162159c21d09560dcc5688165164a04245fd82b312e225044b18973128e0f5c50a837d09de0af6356866085670874255837315a205945928bfb1962194c32f8a811762274c50a8982853b26943ae8a4681d72df4329865f006a01ec52489a713a60df402880ea822f0f5c08b4183877e0ff42814109843a0f7c5fd8507164a0a745208a69149625d44d489d504960df403d803516fa0144329865f01d7325c07540c1830612ac1ff83df02120da42d980c0853b17ec1b9829d0a6e2dcc1058e50853b141c25583ff07be17ec76183730a6e083456880c109d2060c2d985771a19097608b8652843b004c5e7821c84a300dc1cc421d80260874112c51b14c9087601f83a31a0a100434e8125000e14342578cc707ca08741128861003a30dc241893f12ca25ac4a282550b390896003894110da256c4b98255186e0c2210ec03f07463414200821d003a213c526421d91ce0f0c17384d509a211cc2bc8bf71d15083e28a8b0e83f731a404341f796722a2a0eec1f3146905860b0846a8007056424d83cd15ce36fc394850f0005004e0ee801303e507d600e895881f30f4c25781250d3a264c028815b0e2600d460a80f9138107ce00e8a2c83bb004c51a41d78d521cdc32f81fe838f110c22083f70619066624a8d4480ab16fc3ae401380aa004c081c01d14a101560818055002614b459a84010116061469f86e3160a))) (q (ReplayFast.packedGroup 6 0x52c6718287049e150470d801f008e016c0328747179505de00180dd04fa033c35f81630f010236001801d002e03744b38ae30caa1b8c6a08a4d07c200bc6408a550952196c57988cf11a609f4286854f14a602344528d39049e175c35f83730c76061c31f85ff0b6630aa06ec0dd0f06007425d8e9d1636271a076c50704ea13d41058b5081bb037400e899b11b6000c00e801704fa08d467181fd005a12ec35f824901da131c1468a5516361fac254821081db29e41cd81151a322bd206ec17701da05fc37b80dc81db000c00e801702fe338c01680ed133505de0bf817703fa037600e84bb079e0f1400b88d1119a1afc6b686eb188e355c2828147138e2a2c03f80dc82ef000c671827d046a005c286854f005a09243f6413b83ea2052046ceb1011900f610d8d7306aa00f2046c24b1c962b8c32d8af3114a15fc39b86a9003a385c1438217099e138a01ec03307a2012458988f91905005e00e892b020600740038a5310c6005c01e80030276338c021801d18c62bec05a8147030a05dc1cd8d29011a29320bbc3cf1ada1b94326811500cd00f600b8861007a04ee021800304fa09e201ec3e100860f3c00e8c6315f6238405a8147088a114435f817711a630a200bc863002e00744b380070e2200f200bc007003a294c001801d002e09540eb8966802f00744cd800304fa08d4671800703fe033c35f801702761e2a0ffc3e1000e2184001827d030e12ac709812c83eb30d440b41f395521e0c066401784fa338c00b41d79d6200b20e7c24f1a9d066632a8ae280af352402b41898a9e004a0c1cb1f0eb62c520b6c0bd043d04c6069817502621c2c66241238bd2048a0b4c4011799052e0228d0316ee107c1c54003800607ca09dc4a90aa104b61e185011782326462d879c8007000c08541238a923172085c01d1255041e0ae836f061e0344194858f0bda142c0eb409982ce3a9a001c0990005022e2e8808a81bb05a406e40f98a02011426b8ab91a460a4458740df8092253c53d897681a305746f5409981322a3404c82a501a224140c284ef01be03e405e8c9b021625dc1ce837d195601fc4a440f9854a03e404c40d1951a048c06f897b01a2326c1ce875f079e098c6e58dcd1cde0c1408383e90dc604ec4a44123951a03e64b380df810224140c280bd003a00bc1e78c9b04c61cd424e84171b7d026606f83cf005e09fc04c801d1336061400e84ef079e03e40168049005e056c6588c150ca6059432f8e1915ba271c1278b1d16cd03e60c2801d005e01ec27783cf049a1d2c46688d10cd6320c53e8b090ca60dbc22e857f09921764359837f0d8a1dba04cc0df02060f0c65a801d09ce096452a400382fe02640018a8d00e5000e04c8123030a03ac00181850d7e00bc0ac80f9003a04b464986590dfe09ac1528a5511a6271c5268547162e17ec6f081830bae16bc3ab412d94aa3274526412387ce05fa08cc0bd0217098c39a410982ba2e3a04cc16102fe0264075c01d0211026665480df01d6007402483d1023200b465186530cbe2b7404c824f02ca042c66e895682330074017802d14aa09340b640df81be01ca085c547025903e624f85db0ab22262075c0df021603ac07c8119112a00744b5411989420f4408c802f04b50466003897a821705fc06f810b00920f4408c802f024632a40a5802d140e328c1268cdd0ca626d432f8ea903c62b7410a89fe8297127c2ed81f50059048e01783d104fd04664a78e9d19ba2522085c9af01be04644a18ca91c7e262c73886550dc61f340a5810a823326bc66e898481bf2e2c06f81611d3a0612085c9ab039e26c207cc0f9140904260038a5081f3001c50140eb935e001c4d640df96360aca049cd4b012604e44c340dd89de11341e78d391a261b8c370838106fe2c145b384670b7617742ec8c2e81af0a7c1df8dc28117174c1e040778a4617a408d4057998214041b3830f048600a40ec81db04f636e416982c1069e33a472183b70bd63a342914055823612c42e7401580aa0054045807280ab015403b854f0236015c06b805500ee153c00a808b007e0e8c6828401003a120a06bc05500ee153c08d80d700af218c25685e906e600fc02e81250746331c2ad8d050bf218e42d9842105ea015c24581b30661035e00a805500ee153c38888630d3a007401f81250746351424a8a4f142207fc4cc407780aa046c03b8125074612bc663803f00ba141c55b8d8910fe0754298826f04e608745b282a10b12035c5bb407797f2015408d800700ee005402f82df01ba28bc5048037049a328c0ad8d450cb6194c32b8659092a2bcc540866d0dfe28ac1068b7501e226fa06ec01d002901de5fc80550236005406e8b75003a022c24e8015003a001c5288015003a001c50680870caa1b8c32d8af3007e01dc1f783a707520b8a03bc015003a001c50680870cb21bfc32b866d0ca62a0432d8af300aa046c5ba805f041a01dc4dc803501e101de00e803700ed0376252803d803a06645264015948a0054045896e802b1a7402a811b01be00544c98a33007a153c2f483c3117e015402e85010a46316c1e0855b062217e4558403d895a17ec45f803f00aa017401e8a0b0a0e2adc6c481d504de162410e810b091500f60038a3707ae09345be850704b900564d18055002a153c01e82b50b461404075403d81be) (q (ReplayFast.packedGroup 6 0x4d45d28640833f0c3c0cf43d3995205da1e8c66d18390aa613f82a904590dde1bb87a282f332a40bc43cf8e7a0e9c60a43cd9242360a0a6c14d02b20cda107c04509ae083a11ec25510f608f214fc24f02ca0a7a1e5c01b071d0f26356866118fd05d60e28b1b08ea089a04fc1751c722fcc008809e81e30544078414b8b4a052a1d5c037144105b66f284c28187030c0b643a983b22ffa086c45102190e962e285ec828311640a0429f98c20efc14f40858372069c1c2808505e90e861d2828a84470aa413540018002088a1cfc0011ba10e760008df8873300046e94397800222421c9c00111190e16000885487030004533437f8002298a1bac00111cd0dce000889286cf00044764365800225ca1b1c00112e10d8600088c886bf00044fd4359800223ca1a7c00111dd0d2e00088c486930004483433f8002253219bc001128d0cd600089748667000447a4329800223c218fc00111c50c4e00088a08617000425343078002298217ac00112650b8e0008a1c85bf000452342b98002296a15ac00113f10ace0008a36853b00041d0429b800228e2148c001117d0a36000896c851700044fa427f800224ba13dc00114b909e6000893484e70004535426f80022792135c001139d098e00089fc84bb00044e8425b8002274a12cc00113750926000888e845b00044e6422b80022752113c0011221087e00089c4843b00044e04217800224c210ac00113ed084600088e4841b000447541ff800229220fec001148507d6000892883e3000450741e7800229120f1c00112c5075e0008a2883a7000446541c5800224620dcc0011245069e0008856830b000450c417f8002282a0bcc001123d05de00089de82c300044aa41438002287a09dc0011165040e000896e81d7000443740738002268a01ec1e7027500766de8ab903aa0c741a481f08007059c60a40018002001c00e8a51000601cc0818015007a0612039c003000201cc292801d1336050c0758000828705840a1803d807a05e200bccd3002d050e0b0801d07a2000c0818015028601cc25083ef0dc60e8c59a8a790802131c58d817f09c205da0bfc161173a128400e810316362bc40fe81471b1d05e600e8103145905860018103002a0612081c001000e040c001806f02c2000466e8ca902f20f4400e817f030a00b44e3824d02ce078a0bfc179003a00040bf8ca90006023c01f88d3005a047401b824d073639220d0ce6316b905fe1858d4a82f3000c622807282d313ec2da4001803a000c0bf80010d56000c0bf8179000223741e18e9b02d20f2436083ed0ab505a6001817f000201bc0bc80150d7e05a20bfc01d02f2000c000806f002a06145188a57007a30f44b5403d849600f20bcc01d079e000c000806f002a1afc6a28003000230f44b3417790fe2192000c00102fd05a618f81690af903460ae8e84813b0dbc1d182e70ab635a404e818080030074000409d83da08b2000c003013a0054000850d10c20f0c01f80d11962195437184e71a2e0e6c2808e7d1b0e237c08e40d1800600545c5886b0669027600086bf030a0f3c04e801d18f2000c49f8d3907e61b8c28e8980813b06141e7817700060fcc0c2801d173a271a03cc55b186e178c0dc400b890a33a2004c0c5007e04941d18079198e398c2c1811d165a09841a58b32800305fc0818001030a000c00a80c5155200740018001030a00540478009127e002c24a8b071331002e1e78d44801300040c28003002a0314004800b04563882005c1850006005424a808f003a031413e836f0016345c1cd809d01a209341138a1081a3089c4b2409d893e0074001805f0f1e0ae436386d3073d002e001801509de0f3c00e80c50dc61b84572865f013a03446fd849d0ece2d7c2a58165170d00260008185000600540628d390dc61ba437087370cbe002404e80030456197c03e84ef079e069c14d824f0a962d8c43c8cfd0c1a0044026800b067e074c0bc844b0d0d0276572865509de0074068809c801334e4370865f0dc6195400e844d1bf6002c00487670ec62f4471e854b095a2592068c003002a0dbc068810702ba0c3c67085d71ac20ca4288824f098e33f468a81651a020712068c36f01a102764a28ca3137100060fa801d000228c44cf8a5707a22e744e48b1b1b3625aa000c01d03ea1284001809d145e267469c82550dc61ba4370865500d21aa432f8a151532011c000800d192225a40ab83a3166a1004077810f03422c44109828a813b00740fa81d713360f1404e8d57094234e41e78519056502761e28b1b094234e41e785190dc60074001803f099a22140fe84b3013907f62668249137107d60bf81d7188a000a0ebc3cf02ef12846a280728217142418882dd03b236e4195403d9af2195437184a107de0e9c1d4803c81bb0e142c88b42811b1834009403d800600fc6bc815918dd000e001810a802f1234245845103ad000e001801702ee2b8c329865f011a00744cd8ccd02ca3b1412a8a53049600bc6418493119e234c32a86e30cae193432d86a901ba09f406483631a821afc52a8a4d007a38a42fd8715005a105466981d788a6052a0bbc0dd00e5023600b800301ba00744b38ae30caa1b8c32b864d0cb61aa4017824b119e234c6408d4114aa293425483e1011a32742fd89c702a605dc1898187177e38a466983bf08a2) (ReplayFast.packedGroup 6 0x2401a8049013e03140638155022a03440a1829b043605ca068c09f03ba002404f80c7022a031402480351532198c3268ce300c1031e026835f04de0f7411e40c5813e01f4026820e813f002410a86e7009a0dfc1ee8add1626093c0b2827d054a0024040809500be031c03e804d006a056c65886530cae1964540864d0d1e03e42808bdf03d20ea4014802303b60c1411b875916ae152404f831301a226d204fcbdf03b6008c13e82a50092045474480610736084c682829506aa06c424984a30606384c115809f177901f6183804d06fe002410a84ef15f2321c329865f04d6079c543829f18b10026026837f07ba002465886530cbe2c4c0b280c5049e035c06f83071962194c03e826b1cb2079a06fc0c504aa083415283dd049e01340048049006a01f404a850103d22f7c65883050052074401181db0ca61d6432f8a8116260594068815b04d6034c5a683ad0c81034604f8bd9177a15e45e08c1907c9031600480f107ba32cc56e409f8ac215bc18b84e4813b33042808407010a02745de8c531806076c1e6409d8a0210242f185090216076442982b6810b14041e18bdf05ba039a004c2170012001c00a827d054a0214194809c810b002400a836f024a09f415280c5011e0b9c1d1809d1c421684663831f03da048c0ad8493088e0ccc09880d106e5002601a80f10a4e021408b8217011e14b427783dd024a03141d18e6301be160c01f827d054a002425781071b4a08fc08e824f013e0dca08bc03501e2149c04282f506ce031409280df07460604731858304c208fa078c04d06fd021600a808504f1032619f890506c9025e17182df0436012c0f2409382da058c2a787c6811303c46f8404d800e0c1c044804d02be023c04b8093155e0324125824d022e05fc12c81f10a0e0994024815b01a611341be867a8193057c02680970112023c049826b089a020404a81350192000411a8788826b04d46a54089812e02241258ca903b902260448148826b0c1409a408f802a023c583415f8292057c04b804d0a5a342c08b8b8c82bf01340928015018a0e8c0d04149812609aa08bc24b02f20fa2044c09716fa194c540808916ad037e1108014812f040c3c1804c8127013404b84ab07be11545ba809319ba32c4329811b0a0e0a8c0f340978126013404b82570a0e32c4329865f15ba177c5894097809a337400a821681272c6c081404d842a001c08b82df022e057c06f8149009a024c1258b531af2194c32f8a81044a141c2fd83df03ea087c0b38ccb012e0c1412783270f35024e08b809303ad045e08b815f842a001c183815f009a115406f809302920f7c0ee8b53049635e4329865f044a17ec348816503ea025c12785070a82082c717415f842a001c183814902b2013422a819f029205641eb804d08aa037c04981b91926064c5d640df8292037c0c6815f0975063606f81490126001c03e837d00a2063415a826f136a092c0a9844d010e194c32f8a87049e0f620c6c0df022f024c0a48007009a31dc12e821d16a6092c1158d79095217ec08b40df83ce085402883d70292013422a800702b2063406f81fb05c600dc1288193182907ee0a4815901be013422a819f849635e40fd81938ca6059432f8a87049e067a06fc18d0292056402883d7009a11540498007056605fc01b8ca3049a305432c81650dfe1a4406f8a40829308540498149020605c604a81f28293079c0a483a302e201441eb81fd032638ec12441fd9c760dca0c9cd290812101c02683c504be29e45de85030982090c182825304d505c602883d7029238ec19b414982060ce40264093842a024c66e814902bf026410f41498126337463b826a81bf128c2ed87a3055618ca049c04d01be0cfc25d837d07ae014404989b5188a07140188507164d037e66e80df188a088c1138e0d03e9037e66e81e3066e1d0c1294093878a0f7c04940cb822a0d6c59f404d842a037c065804d0742052413f822d006a055402483ce82930f6c0aa8af9175a194c54083988197037c00380cb05160ad40a483a1136a2c64125824d07a609ba0a4c0cb01be0e8c65886530976197c62c8a8702ca093c01f8007033e063418783b716462e82065c3a3007e037c02683a101963a9c11640cb810202540c9816302aa0e843ba80cb0ed6126408887c1080212c41c48547076a0fbc3298cb0809b037c0aa852d000e01340af82de809b05240888499088e05c41ed8361069600d46588db1080a100c5db8653002201342ec86d9056211c4278841282930f6c0288e5f031a2aba06fc14901be085402f8b1b01c20aa20a4c149069209fc0fa8b1b0e26089a0a4c3f3166a100458d814909760a2c38989b482930e7c0a48e11001a0144170821e829307f40a4822c87e70e8c00381e300a20ffc19f8157051a38442d483f30ea2100420584b1021e183421f863100250ffe0f18051051a0cfc1d1803f0b5238443a8840b0802043c1c4843b087e0ed425886310c52278a1fec77b0d5e1e1a1f7c6d90cbe0ac427683ee86770cec185425787b614b20a4c0d30292059c12b43f38b52307c5b08c5087df0f6c0b88499088e289c63542a380a20f5c32f86cb18b22a1c0b2824f054502ee03e844d02ce02ea1d0cd47074105ce123817303c9083e04a820e87d300540dc4179849a05e208bc507022e194a1ecc03501a6)))) (q (q (ReplayFast.packedGroup 6 0x23433b852c811f0834629408d87c20fb2044c351015d01f640688090c1e202a03bc0770a3d00ae037804c803716341d240098bb6128c11787d5064a2112002c217009a30f4047821700120014015804d07c211540c5868300a603cc166801b061e33a4138826d028a30fc1fd8d5d01ba0ab411d82a10bf2040c183837f005a0eac112402b8206085c004801b08022abc04e8c90800b040c0a68009042e006c200802b073e001403e8464800b067437c870315021974002407d893214b2015c217009a0f84015807b029a0024047801b033a3a6c1d1840702c62abc041865b0ca6195c32c8af30cda1bfc03e839306e6087c12d839704b2091c04a825d191e304c4528449089611741d584c90996191c11586d109520a743e7407d842e006c2008098805700ac10b40578122375a004c09b00ae085c004801b080201f412e80351962194c32b8659150219b437f808880fb085c026806f0136023c00d8057080201f414d825b049600d46588ea7011a10d203ec217009a01bc04d805700361004277809303ae08741be83d5089a3a9c01a807d03463362049c217009a01bc04780570012067404d809f02ae092c049409f80f60ca41b3829103a60dcc27789bd06fa0f545f8409b842e0134004808f0036055c02b840100de02ec19483670522092c04f809b06660c7c254818b1c2502ee10b816d0099015e10b8057009a03ac0b6409f86ee399202bc33700fe085c02680eb011e0d946f2801b0812101c62b8363089a13bc0f1837d07aa0ecc33e8b57060a015a047c217009a023c74d8103074637fc13b408f842e006c65886570cda196437f808f006a10041358099983a32240d18ea6811f026410b801b0802023a04ec6590dfe375c2964099842e319c026409598520b9a047cda10a59023632b81a307a101f603f844d0ce2307203cc4990f4205ac0fb4073895e05f42838b550e823b1c02c805b062a04e47074003800605ea02bcb3b169500de12782868057013403781dc8037013401588db003500ae01f83a307120ee4576801b179a013461e8037007e0e8c69b804d00de00540ad805303aa00ac2a782f101b61f443e98d650fae0e440f34037809a014c01f81d5005601bc1d18c3d0a9e005419f815705e21f4469b80db0fa6078c6b283910fad006e59a8057007e006c57683a3071234141da83b7156a040c0398037005901ce026806f0a9e00540c4860d060612c472e853c806f013474d805300de00dc0c580f30d06093c5ac81291aba084c038caa703b900de135804d00de005401b814f0ca601ec226804f860e079c647837e8037040c1d1804d00de005410a802d006e001c01f838d003601346fb816500a6141c13a83e302b2324432c868f009e11b424c81ad021e35740388eab0a81013e0268df702ca3a9c0274071807e0e8c682805700e2106c21d4071809a01bc00a84b10c56023202bc05705aa0b14026806f00a604841198d5c80af013474d805300de2f34028854f074604846ae8057087610fc0b4860d0952004a02bc101020a0b6416882c5007e0e340f58ce480a3236c026404f8a5a062c135404d800601ca002c14f000a00dc12c8c2d030901260258bbb0c9619545ed8102808324141bf40398516241413d4019804e2fb2005c45319b5000e001800b020500362778b6a801700e45c58215003203c401d800d0015006658d83a101e20f7400c89b5176219f4332804116260712020cc450071006658d83a1007203c400c822d176219f4332856b188a09fa00cc039188a038424c8b1b02ae0e841cf803904fa03c41ee8399044e069c1c2867d150204c40ef86650d1217cc63f8d67035e05d402782e506b900462008ea300c50036006801107ba0064006c44d09de0f741e4819b001a19fc73f4039807203c40ee825500822c6c3c189b5001616741454041963600e4005819d01e207741d08a150cc219e401c800b033a0e841cf804d012a2ea412e822d06e603841cc8c570746027459a403983ba010401c803a8083025400a81f28073113407882bd0071006600c8c20807303c427783dd13de02ec0088e3a803b00c408a8c411b51002e18380f1003a002c1ee85011636010401c804900a2087c2268167175219f43328a1503ae310c0fa404987ba38ec01dcb1b04d500e601d8177136a00e445b84ba8083002c1ee803b00be0124020817700662aa401d800b163626d40698151089a0c4c2808cc1078e013404a80cd1cfa361c038824f0526015c54985931b6e0c342498661157619e45d8816518a6105424540718a0219ec1be84ba80af2c6c4da8151089a0f1c1278293152636dc33085d71af501060058b1b00920f7471d826a803b002c0268095155a301c0208501156e36f400e831d051e2c5201dc00302062e2c04781708017040c001c09f00fa000c004cc57042d000e004800300a212ec0018035013e002c1d1807d007e3414200850102aa0034023804d0012020404a8c910132195c336803b01de318402b810f16220a3c038400b80a207d2001c009042a01f400583dd0006027c004808100f200ea001c155006a000a03cc07d0a02002c1ee8c61049e32cc549403b9982058c113837305ce156c2f183110075002e04f807d009a00241af834f065209e417383a3007e341420080990222096c13d8c3708ae002c03c409f809a) (q (ReplayFast.packedGroup 6 0xd0c026411b8056154208cc02b09e903f607e804c822f22ac0264111809a00ac496410f97ba0132086c18f0099042e61c804c8213387c026410795fe0132082cddf009904061fa804c81f335d402640f59a860132079cbc9009903c6364804c81df1d0402640cf8056033a075c1ef009902c6058804c81430284026405b80b6013202cc059009903a61f1804c81cf00ac08d40e18056153a06fc27500990376015837a81b700ac0ee40d784e20132068c02b04710336015823080a7014c02640c9805608d205cc0b9009902d605a804c815f02bc02640ab81560132061c18b009902ce0be804c8147028c02640a5814a0132054c0b30099029e053804c80df00ac2a640499ad60132020cb59009900e601582c3059e0dea016cb51009900ae026804107ce00ac026806f042e079c1be804b009a00b401c826b00820004296844f00de085c024802f01a60faa016c03904d6054c024402b809a00b402080010e220124040803900de085c1bf830704d614b40f3824d089e054c015402d805a0134020820d0185010610a80a90081027e3c0809f0ee502a602680a90a8e001c024803900de085c183826b042a089422685db09461752063cdff009902a62838b5d009a082c5b440498092040a01cccdd0092013405480c919ba00e2054c119009900e60268a91009a04640268081015201bc10b84b1060603342a580c7007215a422385f106be0e042ed85d4819b372c02640c7809a02a4131890504e5031630e80c50c3e186c41c40c5907618844244057805e015a01cc039009902a606280a919ba031a05ec1f903cd02a6026827d054a02f40be8379095e02a472681cd191a09a414c40c7842a0106024804100990316026854700920dc406280bd02fa0422062c04d06fe241436740bb9a3e10cc53c409f83521df204ec55d0099026e0b7804c813317343d340958316209a03dc5e106422f0a038c58b071d0126546804c802f09d457f850718bd000e22283bf047e09040138305026602c2000c04d01d239ac5fd8217002e000c1f080490002114c2e58beb020600bc0ee830706fe3b44112400f89de2c2a000c0e9002e0124735810d09562fec10b8003069a1684007818707c218141fa8351003e009c00082448067027c1c7400187722bbc0a5800100660e2c20f838e8067102c1dc84bf0a2630a401983888093000c07483e1016a0f14005807a802f000c735811b1cd62fec0248001002d01262558bbf08a6061c245810d19a6003c0a54017830e12ac24584b7002e01241678071084610a4694808880e3051c0c384ab09161064709800f06120722024c0170092061c255848b0832384c007809a8093051c255812706d6072200bc187095639ac5fd819d08da08d43f187ff0f8a203400b880b00920cec19087f28093186419287f6802f18442378cff0615003e00180e917f6061c15382bf05920b2c2b9805d054a2354302827d04923a7c1ac84ab177e0efc04c82310276086c3f187ff0fe6203409786190c221f143fb83251015000e1ba8095001e108420c84231cd6005c0c384ad1c2618340748bfb033a11b400082350092093c70d805b09d60da4001830b0fc220043fe87b5067a165c175820101ea084435840038e1e1c34174868100e2000c15d80f50b5a1ee2038c7b10fbe1f9417285ac80070cf4001404997f6003c04a8187095a108c00b8e6b0002384c1f08d31016a01c2007c09d1cd6025400b8187095a384c0748bfb07c2000400783b707860f142d582170092047c2214049881600ce1cd803303cd003e00b8e6b17f6000404e8095021a102c0c384ad1c2603a41f0800f00ee30a410b83870736012405d810280930a6c0a1804903fd02ee0f381cb03f1003e000840b001e0e6c2148d31016a079c10b8033809600b4019810300ca192c32486550d96328c1ca8380801f110c6948387021e131c10b8103005a003c0ee409d9cd6025420c8017030e12b47098bfb07c2109c2d9842b000234c405a809b0b560edc1c4801f1d8201c204dc3e11599025604a8187095a122c2ff83e10912114c0748aef1c26027470d8c2b004e016c04d85b3088213ac1c1809f898a2ef204ec24f030e12b470983e1012a34c405a8bfb1cd6005c0008071805a01c40814095830e12b424585ff07c2384c08f4017813a0254074840907ee061c2568e1307c20dd400b85f90bfe052c5bb85790772381471384eb058630aa04ec0950816061c2568e1301d22fec1f08bcd021a39ac10b8375002e17e46818b77078a123c1cd830703ce0dfc6ea86cd020606640ee4095830e12b470983e115de12241db845308a2025404c8d028137323457e4099854e2d2a04ac09501320114581409981d2061c25680951c360f84244845108a62bbc7098b77177a389c7024095895a061c1f0848908a2114c5778e1300b2009c00f8243054e2ddc15740938236395c3ed408982b60e7203dc60503220222015c37d006613bc081807b151100560158014812301dc081408f87c2013203bc04d078e2a340218baf0d56318c73c808f1a3e01dc27f84fd041a33045de408f842e085426b800104d6330404883bd07c2029c1d7808f080e0252048c4d70002024c047808d0122100404ac11507120e6c033864b0cf21e842964093800e15b42038389022a0e6c033864b0cf21e84096852c8123) (ReplayFast.packedGroup 6 0x32c4127865b0d520a2201ec00f007a02a406180a6807b18340738009007a01d403e860d02660bbc034800e80eb183423f403d8c1a04cc177800f007a01a606d805f162a338a01ec60d068a00240418e9502660be400780a5023e05cc0c0803d1636065421e83c518a900f602f800e8013003c3068069001206d40a14009801e01a405180db0c1a002405a81b3016602240738282801301d400780690146036c306800909620c0c01e4009801e01a430680090186017c05d8acb010d030e0b280050152053c0498d4d019d002603480c3001101d6034816501b6003c003807700ea025c02f80cf0186001443d8d4d136901d6034800f0c1a00040db8d11022d01a6306806900ea2b1c077860d00ea13dc03440a7812e036c007805f019e03c4125814a812f003c03b805f015501d6007800100ea01dc04ac05f027501d6034808f0b3e183403a80bb078a161c5658087069a03740048095059211540b3408781be141c08c40758002023c2cf800f00be014c01f816902022c0c03a812106020492034c0a70002021c30680ff001201a406f811080d302ec56580488013000406d800f0c1a01bc082800502ae017c034800904b901a61e28068801315c40044069889a001406d81150062034c67d868b0d1a2c14034864d0b32060c04b41058c1a01bc1af82b5136a12ec27785db00fe11340a88c8f0fb61c9c0b18511098e02ea043c001011e036c007807700be033c029800502b621ec0588087049e196c32986a915020a241aa80ff02c626d45ab8305065903fe22a8127084a0562078c00f000a02e47168104814f183405380d581ce03c2053c00f0c1a029c06a80ff037a045e073817c81ff183439d833081ab02ac007860d00be12c403b806f02f902ae0078005002a02a419f809302b60412053c117001e03541dd83bd014e02ac07f81450632090208bc00f0c1a070c25840ff877a05ec07f8bc68157003c30680d7025e02aa06bc0b50259035617d859f001e183406b80ab016a06ec0948089022e0c3c09280d5027904a617d860d0156003c0dd8129028a1404073817b878614820a2c60d00de1f543ed86110fb9035e06b8341166e02c20a1c2fb0265046e0ea80f8820f0374283847c81bb1734005860481570bec06e408386a6099a02ac0fd05fa04aa007c60d001e01540008083020e05ec041800f00aa02ac000860d020e1e640ad87790f2206fc3c7861313c205741cf4107800e046a055c00f00ee001c02a8001051a125c0a6860d01560fc407385688157036c03b800700020a3424b8015029a058410d8007002a000430680e70ad20f0c1f8852b01922032041c055001e01dc0558083020d046e0a28749023636ea041c05502ba003c0038015000218342a2808301ce1eb2041c077000e036c0a68247005e020c3298a81031617c44318142831708b40c28a1b16ad053614685f106c9032e0738dba80ab003c03b80db0c1a032c049835b02ae0154047809d02c61df408e814d05de0bec3bb877b03c21e1a065c00f00ee1834065809d01123a3a065c4b106061e42007caa901b6003c1b1818b0296032c15a418b801e000415c860d002e01bc1c085f10f5a2b1c6c68c750481003e2ed8aa9001e062c0c6818f01260cfc01a815b160213bc00b835e831f176c06d815709462d4c002835b022a1bec226809d066d063606d828d16a60a2a0c5c0db0c1a11b424b844709621e440498157000a0d6c08a86fa801f2aa400085db01b602ac00b801500620034146800f04f50036705800d002902ae0a380ab0111003624b85db01b61c043818af30e6e1b7432e8ae306ca399400685f10501041e3c2860d01cd02ae059830f045202aa065c4a3019502be06f80ae8033006408341058c1a062c002828b019e2df4223865913c21bfc2ed8465029600fc0b482ec8157041405983bb0155062e00a8302825b04b404441898bb60d8a0c3c001076e0ed409680890f96061c06f80f101e62b1c00c418780020f0c00980db077220640978609107a061c12583810be20ae20c3c28d1bda0d920c0c2c705a603720bec17d052e187c30c884c82ff20343ff86190b4d05f614b883d0c2220ea0bdc7990c2a186430887950f1e16143cb4179802a04ea0bac20501a1047608e80dc829b04740a64173857e0b2406e417185ee03420b7c8290d5e20e20b6c20905fe03420b5c05f019f001419f405f80be033a068c05f01a1033602f80cc8193017c064407580ea085a036c06d042d01ae035821682d30e8c10b41218242085a00ac015042d00fe01f8216817302e410b40a98152085a029c053042d0266306809880e738940394167811e2d0a001c3bb0005024e04980da82bf03a429d4159811e1242024c0e90091025622a80948017023c0054141816605020aac0df1691054e0478c4c829f000406189b480eb014c03a414d85ee03720a5c005056905262d88638828b34446c680ae827f085c02981068277001410a409390f60cfa026c24f0161000e001804c805700ac049407380e6013200cc0190099025604a804c811b0234026413580560622099c02b159d03b6026802b01d901560158054802700ac0094131827e0132089c113009902b6056804c825f226c026412d9d5e013200bc017009904a60158e66824f12dc0264125959a0132091cb550099047e0158ae0823b))) (q (ReplayFast.packedGroup 6 0x1ea00ac007000a0674007805f00ee036c07680e109520d540648285011e010c1e2863b0c7e16bc05d85b309b61ce42bb84c1167a08fc24080a1008203ec00a400f803201dc007801f011e006a00fc01900ee040c0038005003e015c296401f800e001408a8c930cae193401780db003210045e683c319c60184033804b07360e1c26385c303e1006600482250012006404780e9026900660048aa9003604d4003819d1552007c0b180af026e006200fc02b003e0092015c157000d00960038005022a1dca00fc007000a036c0ce805501fa1ddc095821b0b660bcc1fe401b8012001c00280db033a0d5408684a9013a02240b1809f0256015417985b30eee1dec0cb8786802b001c0d481a50f65001e10a80070122002400081350206003605a8016800f085400680010a5a002400080070026039c00a86270092082c016401580120d5400080070026039c02e80db002a009465886570c9a00bc25785330c72006c2d085fd003e009c023805900b6323416d81c7073601941098e2319c500960048cb10cb21bfc0ad8001000e004c07385d70c5a189468d84010092002400a8cb10cae19340178001000e004c07384af158a006c00f804700b2016c3a384e9071a15d41cd841b1a42018a00dccb10ca62a0407480eb021e05945d8826a801f0024112400d8012085400a820d000204d4005872f0cb61aa4006839b10c6085400a80db0e5e195c3268ce301790036004813501b6204c67180370109002e06d82470b350026006800b0012183400d858f001d006e005801b008a347200dc00d00160024306858b001f21fc2f6400d8016002418d800b00ee0024306800701ce003400780010e920fc405b400f812a003a006c60d001614a4004400b8016003400d80e90012183401680df004e02c410c80d4801b003c02980a90172029c06181228017003c00580a9017202ac00280cf0626227c1af8177075600f2005c00b00121834012801b01b600ac037800d060612c40538af1064a0a12006c00f016a003413d818505720eac146400d801e02d4306806f01b600cc406821b02c200341714033801e02d40a685f1070200360ad800c8057006c012800b012e036c007860d01ce338c01581c3038206f42a187b70f8a1cec07187f0805705fc004401b8002023c004800f0c1a017c03b83c500860e9400d8070804b1684004860d0e922aec16882c9059e0b04080802701f1002e007807d0426032400780a900490026007860d0012002c17b802b000202e40da81c3037600e401980cd00b6081405880eb0776381c06b8144806718340158001001e02d401c800b0376070c0da80b900120bdc02280d102ea016c16b82cb0406082410380b101d60ed41de8e07028a02240a080d916ee00ca01cc00f001600ac0da80090c1a00e402d8205019602c201cc00f001600ac05c8171001100ae306800b030200e400482f7023e05cc1aa813300d2046c066400b801601dc0048213001e18340738025000202e4064802b0786135c1978bc70131009606d800f014e017c0b5808f00a6001406180b10126056c0e7400b81b60024109800f007e0d6c03680810016029c02f815b0126023c02980c3009a353a005c06b0c1a039c03680810012003c00080b900160094044807480d71834073806d01b600fc1ad8009001e1e9c0be8d7f086e10bc035848f00fb032405c406b8102003c02f82b5012601ac52f80c080db0024007808300da1834073807d019200ac2cf82ff086610dc2b385b502da05d40be85650ac2340c30283b902bd020e004860d00fa35fc53c810280fb1834073803f0012003c31780c5092601f405480c90056014443f860480fb003c306818902d602fc0058088807f1834073803f107620cc2ed80db045e125c15c8001056900fe249803f080210bc20e8431010601f4004883b107220c43de80f70bb60b7c1c888371d5629e441a81890af633643a284470892104201fc07d001e1834694883b0312021c1c68387007e061c02f4087801218346bf81ed0f4e021c1a6832a810f18346bf81ed01b6084c043824f154e05ba043c0e91a52003c043838907723aac0af4087803e00fc07a805e810720b403ec00900fa003c036883b0bb610b421c882f0f7a039408a87cb037a0ad203ec0c5086620ec419845f105d00ae16782c101a1009617f85b501a215841678606801702cc000815d02820092004c60d01ce00ac007800b0172036c05a8001001218340a380890166050401287a70386020c0848ce2804b2b1c3018607027a0094089402b801e002c30680e7001201f40de81c3005501f60058009001e03140dd87d880eb00ac0de80c4806b051c098808880170024007800b0152029c002889f062600d42ed803d829600fc0b48d0507860e2c203808d18a500d600780050152033c658865b0e6e014c053808f018602c41278069006a056c0498313113e209430b8621176e0e9c1d8852f1c6a0d7c0a5803f02d2371a005c009007a183400580e70189002e004803d00ea003c306805f0962023c23c83c50136002c083834d131e2cdc08040758c1a039c3d3403d86aa00f4034860d0012003c06d805f00ee2bc402183c506320c8c58680ef00de01d425883031c0e0d5a03ac0090c1a023c671807d068e0372034c00f00a602a406780db014e001404780930162) (q (ReplayFast.packedGroup 4 0x1134001807f002600140188077002a013c0f386490cd2012c0088d948007001c00480131636055c0058af1078a054c00a808f1c4a037c01681550136031c01381d903b60c6419084510162042c2bc816508f612040d5868b0cf2000c0a4822a802b004c08a80048027002c0008214801f002c000800f0275003604e81630019003e003800900160004040805f011e027404481630efa003c131811d022a0be43b9400f80160004040805f013a058c044800d022a0852006c0070efa002c08680010ee60db4095400b82f2003403b8103000e036c0068cb110c6002c32d8ce318d900360048135002e0054004813500a20024003813501be003400780e90026039c06d80c919c605540168029004e008c07980ad003200d43e14019818e03a41db807301160fe41e5845a802b0024007813500be0f1404d805101d20554578808b02720fe4010845a801f001400780b90429003e004813f0269001e0038005033a003c02f8b1b04d6001c002801500f214b200ac009044a001c002819d001e017c03b80431636055c076820d06ea0c1c1bf826b03ce0054277807f01a611341be804b1c120f540ea83b30c9619bc00e4015800e00542f3808f000a0674007805f078a00641df873918aa347a00cc08f000e00140ce800f00be0f1457883c108a2) (ReplayFast.packedGroup 0 0x9001600040078013000a0054001833502d6055c00640038076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22866 : (runProg 6 (evenMask 217) (s22866,get4 s22866 0) p22866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h52 h56 h74 h85 h86 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s22866 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5400,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z954 27),Z7482,(R u27 Z954 27),(R u27 Z954 27)⟩,Z2117,Z3251⟩,⟨⟨Z247,(R (R Z6154 u52 52) u116 116),Z247,Z247⟩,Z1203,Z2424,Z3460⟩,⟨⟨(R u91 Z548 91),(R (R Z6700 u52 52) u116 116),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1430 91),(R u101 (R u85 Z2736 85) 101),Z3747⟩,⟨⟨Z755,(R Z7059 u99 99),Z755,Z755⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2953 57),(R Z4761 u8 8)⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z5499 u56 56) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1011 u52 52),(R (R Z7557 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u108 Z2252 108),Z3283⟩,⟨⟨Z332,(R Z6320 u104 104),Z332,Z332⟩,(R u57 (R u27 Z1269 27) 57),(R u46 Z2450 46),Z3536⟩,⟨⟨(R u108 Z600 108),(R (R Z6802 u52 52) u116 116),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u94 Z1536 94),(R Z2803 u86 86),Z3792⟩,⟨⟨Z783,(R Z7144 u99 99),Z783,Z783⟩,(R (R (R Z1844 u34 34) u44 44) u52 52),(R u121 (R u91 Z3038 91) 121),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5784 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z7684 u52 52) u116 116),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,(R u108 Z2274 108),Z3317⟩,⟨⟨Z391,(R (R Z6478 u52 52) u116 116),Z391,Z391⟩,(R u91 Z1379 91),(R u121 Z2523 121),Z3613⟩,⟨⟨(R Z668 u69 69),(R Z6893 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1580 91),Z2858,Z3841⟩,⟨⟨Z821,(R Z7335 u104 104),Z821,Z821⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3123 57),Z5066⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6018,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1176 85),(R (R (R Z7812 u52 52) u104 104) u116 116),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u46 Z2345 46),Z3384⟩,⟨⟨(R u10 Z466 10),(R Z6610 u104 104),(R u10 Z466 10),(R u10 Z466 10)⟩,(R u27 Z1398 27),(R Z2616 u52 52),Z3689⟩,⟨⟨(R u94 Z711 94),Z6979,(R u94 Z711 94),(R u94 Z711 94)⟩,(R Z1630 u30 30),(R u121 Z2931 121),(R Z4021 u8 8)⟩,⟨⟨Z894,(R (R Z7407 u52 52) u116 116),Z894,Z894⟩,(R u101 Z1999 101),(R u94 Z3188 94),Z5201⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5412 u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z971 91),(R Z7503 u99 99),(R u91 Z971 91),(R u91 Z971 91)⟩,(R u108 (R u98 Z2157 98) 108),Z3262⟩,⟨⟨(R Z272 u38 38),(R Z6259 u99 99),(R Z272 u38 38),(R Z272 u38 38)⟩,(R (R Z1225 u8 8) u56 56),Z2430,Z3469⟩,⟨⟨(R u91 Z557 91),(R (R Z6727 u52 52) u116 116),(R u91 Z557 91),(R u91 Z557 91)⟩,(R (R Z1472 u21 21) u30 30),(R u101 (R u85 Z2745 85) 101),Z3756⟩,⟨⟨Z760,(R Z7074 u104 104),Z760,Z760⟩,(R u98 (R Z1760 u97 97) 98),(R u121 Z2976 121),(R (R Z4784 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5604 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1026,(R (R Z7652 u99 99) u104 104),Z1026,Z1026⟩,(R u108 Z2258 108),Z3296⟩,⟨⟨(R Z347 u69 69),(R (R Z6336 u52 52) u116 116),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u121 (R u91 Z1295 91) 121),(R u108 Z2467 108),Z3550⟩,⟨⟨(R u108 Z611 108),(R (R Z6848 u99 99) u104 104),(R u108 Z611 108),(R u108 Z611 108)⟩,(R u94 (R Z1547 u86 86) 94),Z2819,Z3811⟩,⟨⟨Z796,(R Z7151 u104 104),Z796,Z796⟩,(R u37 Z1880 37),(R Z3074 u52 52),(R (R Z4894 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5869 u56 56),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z7774 u99 99) u104 104),Z1108,Z1108⟩,(R u46 (R u37 Z2281 37) 46),Z3351⟩,⟨⟨(R Z402 u104 104),(R (R Z6571 u99 99) u104 104),(R Z402 u104 104),(R Z402 u104 104)⟩,(R u91 Z1383 91),Z2548,Z3620⟩,⟨⟨(R u10 Z672 10),(R (R Z6928 u52 52) u116 116),(R u10 Z672 10),(R u10 Z672 10)⟩,(R u91 Z1590 91),Z2900,Z3860⟩,⟨⟨Z826,(R Z7368 u99 99),Z826,Z826⟩,Z1958,(R u121 Z3138 121),(R Z5111 u56 56)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6055,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1182,(R Z7816 u104 104),Z1182,Z1182⟩,(R u46 (R Z2354 u38 38) 46),Z3412⟩,⟨⟨(R u10 Z477 10),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u10 Z477 10),(R u10 Z477 10)⟩,(R u27 Z1403 27),(R (R Z2644 u99 99) u116 116),Z3694⟩,⟨⟨Z727,(R Z7006 u99 99),Z727,Z727⟩,Z1642,(R u121 Z2935 121),(R Z4107 u56 56)⟩,⟨⟨Z909,(R (R Z7430 u52 52) u116 116),Z909,Z909⟩,(R (R Z2032 u38 38) u56 56),(R u94 Z3199 94),(R Z5308 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5416,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z985,(R Z7534 u99 99),Z985,Z985⟩,(R Z2193 u44 44),Z3267⟩,⟨⟨(R (R Z297 u69 69) u86 86),(R Z6263 u104 104),(R (R Z297 u69 69) u86 86),(R (R Z297 u69 69) u86 86)⟩,Z1234,Z2434,Z3475⟩,⟨⟨(R u10 Z567 10),(R Z6771 u104 104),(R u10 Z567 10),(R u10 Z567 10)⟩,(R u94 (R u85 Z1482 85) 94),(R (R Z2774 u38 38) u56 56),Z3763⟩,⟨⟨Z770,(R Z7109 u99 99),Z770,Z770⟩,Z1773,(R u121 Z2980 121),(R (R Z4806 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z5728 u56 56),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1036,(R Z7658 u99 99),Z1036,Z1036⟩,(R u108 Z2262 108),Z3307⟩,⟨⟨(R Z352 u69 69),(R Z6366 u99 99),(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1329 u30 30),(R (R Z2485 u104 104) u110 110),Z3572⟩,⟨⟨Z640,(R (R (R Z6859 u52 52) u104 104) u116 116),Z640,Z640⟩,(R u94 (R Z1552 u86 86) 94),Z2839,Z3817⟩,⟨⟨(R Z803 u8 8),(R (R Z7169 u52 52) u116 116),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1885 37),Z3091,Z4921⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5974,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1154,(R (R (R Z7791 u52 52) u99 99) u116 116),Z1154,Z1154⟩,(R u101 Z2313 101),Z3359⟩,⟨⟨Z406,(R (R (R Z6587 u52 52) u99 99) u116 116),Z406,Z406⟩,(R u91 Z1388 91),(R u98 Z2573 98),Z3652⟩,⟨⟨(R u46 (R u10 Z678 10) 46),Z6947,(R u46 (R u10 Z678 10) 46),(R u46 (R u10 Z678 10) 46)⟩,(R u91 Z1597 91),(R (R Z2910 u104 104) u116 116),Z3875⟩,⟨⟨Z830,(R Z7374 u104 104),Z830,Z830⟩,(R u37 Z1962 37),(R u121 Z3149 121),(R Z5153 u56 56)⟩⟩,⟨⟨⟨Z189,(R (R Z6085 u52 52) u116 116),Z189,Z189⟩,⟨(R u85 Z1188 85),(R (R Z7845 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2398,Z3420⟩,⟨⟨(R u10 Z484 10),(R Z6624 u104 104),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u91 Z1422 91),(R u37 Z2706 37),Z3718⟩,⟨⟨Z733,(R Z7013 u104 104),Z733,Z733⟩,(R u94 Z1647 94),(R u121 Z2940 121),(R Z4539 u56 56)⟩,⟨⟨(R Z930 u86 86),(R Z7458 u99 99),(R Z930 u86 86),(R Z930 u86 86)⟩,(R (R (R Z2037 u8 8) u38 38) u56 56),Z3219,(R Z5348 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5460 u56 56) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,(R Z7541 u104 104),Z1000,Z1000⟩,(R u108 Z2203 108),Z3274⟩,⟨⟨(R Z322 u8 8),Z6304,(R Z322 u8 8),(R Z322 u8 8)⟩,(R Z1251 u86 86),(R u46 Z2439 46),Z3491⟩,⟨⟨Z582,(R Z6785 u104 104),Z582,Z582⟩,(R u94 Z1529 94),(R (R Z2779 u38 38) u56 56),Z3786⟩,⟨⟨Z775,(R Z7140 u99 99),Z775,Z775⟩,Z1791,(R u57 (R u27 Z3012 27) 57),(R (R Z4812 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z5747 u56 56),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1040 u116 116),(R Z7665 u104 104),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u108 Z2267 108),Z3313⟩,⟨⟨Z384,(R (R Z6387 u52 52) u116 116),Z384,Z384⟩,(R u27 Z1363 27),(R u57 Z2499 57),Z3579⟩,⟨⟨Z654,(R (R Z6878 u52 52) u116 116),Z654,Z654⟩,(R u27 Z1565 27),Z2854,Z3830⟩,⟨⟨Z814,(R Z7311 u99 99),Z814,Z814⟩,(R u101 Z1892 101),(R u57 Z3110 57),Z4949⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z6013 u52 52) u116 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1168,(R (R (R Z7808 u52 52) u104 104) u116 116),Z1168,Z1168⟩,(R u101 Z2322 101),Z3376⟩,⟨⟨(R u65 Z450 65),(R Z6594 u99 99),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1392 91),(R u98 Z2587 98),Z3663⟩,⟨⟨(R u46 Z686 46),(R Z6973 u99 99),(R u46 Z686 46),(R u46 Z686 46)⟩,Z1624,(R u57 Z2925 57),Z3885⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7393 u52 52) u116 116),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u37 Z1972 37),(R u46 Z3166 46),(R Z5187 u56 56)⟩⟩,⟨⟨⟨Z193,Z6114,Z193,Z193⟩,Z1194,Z2411,Z3443⟩,⟨⟨(R u27 Z531 27),(R (R Z6690 u52 52) u116 116),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u91 Z1426 91),(R Z2722 u21 21),Z3742⟩,⟨⟨Z747,Z7030,Z747,Z747⟩,Z1652,(R u121 Z2945 121),(R (R Z4753 u8 8) u86 86)⟩,⟨⟨(R Z935 u86 86),(R Z7465 u104 104),(R Z935 u86 86),(R Z935 u86 86)⟩,(R u121 Z2096 121),Z3240,(R Z5378 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5401,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z964 91),(R (R Z7483 u52 52) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u46 (R u10 Z2124 10) 46),Z3258⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z6156 u52 52) u116 116),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1206,Z2427,Z3462⟩,⟨⟨(R u91 Z550 91),Z6719,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1446,(R u101 Z2738 101),Z3749⟩,⟨⟨Z757,(R Z7060 u104 104),Z757,Z757⟩,(R u98 Z1752 98),(R u57 Z2954 57),(R Z4762 u8 8)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z5504 u56 56) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,(R (R Z7561 u52 52) u116 116),Z1016,Z1016⟩,(R u108 Z2253 108),(R Z3288 u56 56)⟩,⟨⟨Z334,(R (R Z6333 u52 52) u116 116),Z334,Z334⟩,(R u57 (R u27 Z1270 27) 57),(R u46 Z2451 46),Z3539⟩,⟨⟨Z608,(R Z6821 u104 104),Z608,Z608⟩,(R u94 Z1538 94),(R Z2804 u86 86),Z3805⟩,⟨⟨Z784,(R (R (R Z7148 u52 52) u104 104) u116 116),Z784,Z784⟩,(R u108 (R u98 Z1859 98) 108),(R u121 (R u91 Z3040 91) 121),(R Z4884 u8 8)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5847 u56 56),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z7771 u99 99) u104 104),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,(R u108 Z2275 108),Z3319⟩,⟨⟨Z393,(R (R Z6480 u52 52) u116 116),Z393,Z393⟩,(R u91 Z1380 91),(R u121 Z2529 121),Z3614⟩,⟨⟨(R Z669 u69 69),(R (R Z6897 u52 52) u116 116),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1584 91),Z2887,Z3854⟩,⟨⟨Z823,(R (R Z7339 u52 52) u116 116),Z823,Z823⟩,(R u101 (R u98 Z1937 98) 101),(R u121 Z3132 121),Z5077⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6022,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1177 85),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u46 (R Z2350 u38 38) 46),Z3385⟩,⟨⟨(R u10 Z471 10),(R Z6612 u104 104),(R u10 Z471 10),(R u10 Z471 10)⟩,(R u27 Z1399 27),(R Z2618 u52 52),Z3690⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z7001 u99 99) u104 104),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,(R Z1632 u30 30),(R u121 Z2932 121),(R Z4023 u8 8)⟩,⟨⟨Z896,(R Z7425 u99 99),Z896,Z896⟩,(R u101 Z2000 101),(R u94 Z3193 94),(R Z5204 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5413 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z977 91),(R Z7504 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2170,Z3263⟩,⟨⟨(R (R Z294 u69 69) u86 86),(R Z6260 u99 99),(R (R Z294 u69 69) u86 86),(R (R Z294 u69 69) u86 86)⟩,(R (R Z1226 u8 8) u56 56),Z2431,Z3470⟩,⟨⟨(R u91 Z558 91),(R Z6739 u99 99),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u94 (R u85 Z1475 85) 94),(R u101 (R u85 Z2746 85) 101),Z3757⟩,⟨⟨Z765,(R (R Z7078 u52 52) u116 116),Z765,Z765⟩,(R u98 (R Z1761 u97 97) 98),(R u121 Z2977 121),(R Z4792 u8 8)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5689 u56 56),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1027,(R Z7655 u99 99),Z1027,Z1027⟩,(R u108 Z2259 108),Z3298⟩,⟨⟨(R Z348 u69 69),Z6338,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u121 (R u91 Z1296 91) 121),(R u108 Z2468 108),Z3551⟩,⟨⟨(R Z612 u74 74),(R (R (R Z6852 u52 52) u99 99) u116 116),(R Z612 u74 74),(R Z612 u74 74)⟩,(R u94 (R Z1548 u86 86) 94),(R Z2827 u56 56),Z3813⟩,⟨⟨(R Z798 u8 8),(R (R Z7163 u52 52) u116 116),(R Z798 u8 8),(R Z798 u8 8)⟩,(R u37 Z1881 37),(R (R Z3076 u44 44) u52 52),(R (R Z4899 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5870 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1111,(R (R Z7775 u99 99) u104 104),Z1111,Z1111⟩,(R u46 (R u37 Z2284 37) 46),Z3352⟩,⟨⟨(R Z403 u104 104),(R (R Z6572 u99 99) u104 104),(R Z403 u104 104),(R Z403 u104 104)⟩,(R u91 Z1384 91),Z2559,Z3642⟩,⟨⟨Z673,(R Z6937 u99 99),Z673,Z673⟩,(R u91 Z1591 91),(R (R Z2906 u104 104) u116 116),Z3861⟩,⟨⟨Z827,(R Z7369 u99 99),Z827,Z827⟩,(R u37 Z1959 37),(R u121 Z3142 121),(R Z5144 u56 56)⟩⟩,⟨⟨⟨Z179,(R Z6068 u99 99),Z179,Z179⟩,⟨Z1184,(R Z7817 u104 104),Z1184,Z1184⟩,(R u46 (R Z2355 u38 38) 46),Z3413⟩,⟨⟨(R u10 Z478 10),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u10 Z478 10),(R u10 Z478 10)⟩,(R u27 Z1404 27),(R (R Z2645 u99 99) u116 116),Z3696⟩,⟨⟨Z728,(R Z7007 u99 99),Z728,Z728⟩,(R u94 Z1644 94),(R u121 Z2936 121),Z4123⟩,⟨⟨Z913,Z7431,Z913,Z913⟩,(R (R Z2033 u8 8) u38 38),(R u94 Z3202 94),(R Z5320 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5417,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R (R (R Z7535 u52 52) u99 99) u116 116),Z989,Z989⟩,(R Z2194 u44 44),Z3268⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R Z6264 u104 104),(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,Z1237,Z2435,Z3479⟩,⟨⟨Z570,Z6774,Z570,Z570⟩,(R u94 Z1483 94),(R (R Z2776 u38 38) u56 56),Z3775⟩,⟨⟨Z772,(R Z7110 u104 104),Z772,Z772⟩,Z1775,(R u121 Z2981 121),(R (R (R Z4809 u8 8) u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5734 u56 56),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u116 116),(R Z7662 u104 104),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u108 Z2263 108),Z3308⟩,⟨⟨Z380,(R Z6370 u104 104),Z380,Z380⟩,(R u94 Z1344 94),Z2488,Z3575⟩,⟨⟨Z642,(R Z6860 u104 104),Z642,Z642⟩,(R u27 Z1558 27),Z2841,Z3818⟩,⟨⟨Z805,(R Z7298 u99 99),Z805,Z805⟩,(R (R u37 Z1888 37) u38 38),(R u108 Z3097 108),(R Z4933 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5994 u99 99),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,(R (R (R Z7792 u52 52) u99 99) u116 116),Z1156,Z1156⟩,(R u101 Z2316 101),Z3372⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R (R Z6588 u52 52) u99 99) u116 116),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1389 91),(R u98 Z2577 98),Z3654⟩,⟨⟨(R u46 Z680 46),(R Z6950 u99 99),(R u46 Z680 46),(R u46 Z680 46)⟩,(R u91 Z1598 91),(R (R Z2911 u104 104) u116 116),Z3880⟩,⟨⟨(R Z852 u21 21),(R Z7375 u104 104),(R Z852 u21 21),(R Z852 u21 21)⟩,(R u37 Z1969 37),(R u121 Z3150 121),(R Z5168 u56 56)⟩⟩,⟨⟨⟨Z190,(R (R Z6086 u52 52) u116 116),Z190,Z190⟩,⟨(R u85 Z1189 85),(R (R Z7849 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2401,Z3434⟩,⟨⟨(R u10 Z485 10),(R Z6626 u104 104),(R u10 Z485 10),(R u10 Z485 10)⟩,(R u91 Z1423 91),(R u37 Z2708 37),Z3719⟩,⟨⟨Z735,(R Z7014 u104 104),Z735,Z735⟩,(R u94 Z1648 94),(R u121 Z2941 121),(R Z4733 u8 8)⟩,⟨⟨(R Z931 u86 86),(R Z7459 u99 99),(R Z931 u86 86),(R Z931 u86 86)⟩,(R u57 Z2067 57),Z3231,(R Z5359 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5469 u56 56) u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1001,(R (R (R Z7542 u52 52) u104 104) u116 116),Z1001,Z1001⟩,(R Z2222 u99 99),Z3276⟩,⟨⟨(R Z323 u8 8),(R Z6313 u99 99),(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1253 u86 86),Z2444,Z3495⟩,⟨⟨(R Z590 u44 44),(R (R Z6789 u52 52) u116 116),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u94 Z1530 94),Z2800,Z3787⟩,⟨⟨Z776,(R (R (R Z7141 u52 52) u99 99) u116 116),Z776,Z776⟩,Z1818,(R u57 (R u27 Z3014 27) 57),(R Z4859 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5748 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u116 116),(R (R Z7678 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u108 Z2271 108),Z3314⟩,⟨⟨Z385,(R (R Z6388 u52 52) u116 116),Z385,Z385⟩,(R u27 Z1365 27),(R u57 Z2503 57),Z3583⟩,⟨⟨Z656,(R (R Z6879 u52 52) u116 116),Z656,Z656⟩,(R u27 Z1566 27),Z2855,Z3833⟩,⟨⟨Z817,(R Z7312 u104 104),Z817,Z817⟩,(R u101 Z1895 101),(R u57 Z3112 57),(R (R Z4962 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6014 u52 52) u116 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),(R Z7809 u104 104),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R Z2325 u110 110),Z3378⟩,⟨⟨(R Z455 u74 74),(R Z6595 u99 99),(R Z455 u74 74),(R Z455 u74 74)⟩,(R u91 Z1393 91),(R Z2589 u116 116),Z3666⟩,⟨⟨(R u46 (R u10 Z689 10) 46),(R Z6974 u104 104),(R u46 (R u10 Z689 10) 46),(R u46 (R u10 Z689 10) 46)⟩,Z1626,(R u57 Z2926 57),Z3886⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z7394 u52 52) u116 116),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u37 Z1973 37),(R u46 Z3172 46),(R Z5188 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6122,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1199,Z2412,Z3445⟩,⟨⟨(R u91 Z541 91),(R (R Z6692 u52 52) u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u91 Z1427 91),(R u101 Z2729 101),Z3743⟩,⟨⟨Z749,(R (R Z7031 u52 52) u116 116),Z749,Z749⟩,Z1657,(R u57 Z2948 57),(R Z4755 u8 8)⟩,⟨⟨Z936,(R Z7466 u104 104),Z936,Z936⟩,(R u121 Z2100 121),Z3245,(R Z5393 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5402,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z967 91),(R (R Z7484 u52 52) u116 116),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u46 (R u10 Z2136 10) 46),Z3259⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z6257 u99 99),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1212,Z2428,Z3463⟩,⟨⟨(R u91 Z554 91),(R Z6722 u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1447,(R u101 Z2740 101),Z3750⟩,⟨⟨Z758,(R (R Z7064 u52 52) u116 116),Z758,Z758⟩,(R u98 Z1755 98),(R u121 Z2973 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5506 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1018,(R (R Z7562 u52 52) u116 116),Z1018,Z1018⟩,(R u108 Z2255 108),Z3292⟩,⟨⟨Z335,(R (R Z6334 u52 52) u116 116),Z335,Z335⟩,(R u121 (R u91 Z1284 91) 121),Z2455,Z3545⟩,⟨⟨(R u108 Z609 108),Z6824,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u94 Z1542 94),(R Z2805 u86 86),Z3809⟩,⟨⟨Z787,(R Z7149 u104 104),Z787,Z787⟩,(R u37 Z1878 37),(R u121 (R u91 Z3041 91) 121),(R (R Z4885 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5848 u56 56),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2276,Z3321⟩,⟨⟨Z396,(R (R Z6569 u99 99) u104 104),Z396,Z396⟩,(R u91 Z1381 91),(R Z2537 u97 97),Z3615⟩,⟨⟨(R Z670 u69 69),(R Z6923 u99 99),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1585 91),Z2889,Z3858⟩,⟨⟨Z824,(R (R Z7362 u99 99) u104 104),Z824,Z824⟩,(R u101 (R u98 Z1938 98) 101),(R u121 Z3136 121),(R Z5084 u56 56)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6046,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1178 85),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u46 (R Z2351 u38 38) 46),Z3386⟩,⟨⟨(R u10 Z472 10),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u10 Z472 10),(R u10 Z472 10)⟩,(R u27 Z1400 27),(R (R Z2641 u99 99) u116 116),Z3691⟩,⟨⟨Z724,(R Z7004 u99 99),Z724,Z724⟩,(R u94 Z1635 94),(R u121 Z2933 121),(R (R Z4033 u8 8) u56 56)⟩,⟨⟨Z905,(R Z7426 u104 104),Z905,Z905⟩,(R (R Z2009 u99 99) u104 104),Z3195,Z5205⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5414 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z980 91),(R (R Z7508 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2181,Z3264⟩,⟨⟨(R Z295 u69 69),(R Z6261 u104 104),(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1227 u8 8) u56 56),Z2432,Z3471⟩,⟨⟨Z560,(R (R Z6744 u52 52) u116 116),Z560,Z560⟩,(R u94 Z1477 94),Z2753,Z3758⟩,⟨⟨Z766,(R Z7086 u99 99),Z766,Z766⟩,(R u98 (R Z1762 u97 97) 98),(R u121 Z2978 121),(R (R Z4795 u8 8) u56 56)⟩⟩,⟨⟨⟨Z35,(R Z5713 u56 56),Z35,Z35⟩,⟨Z1029,(R (R (R Z7656 u52 52) u99 99) u116 116),Z1029,Z1029⟩,(R u108 Z2260 108),Z3301⟩,⟨⟨(R Z349 u69 69),Z6353,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1307,Z2471,Z3563⟩,⟨⟨Z618,(R Z6854 u99 99),Z618,Z618⟩,(R u94 (R Z1550 u86 86) 94),(R Z2829 u56 56),Z3814⟩,⟨⟨(R Z799 u8 8),(R (R Z7167 u52 52) u116 116),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1882 37),(R (R Z3077 u44 44) u52 52),(R (R Z4900 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5871 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1114,(R (R (R Z7787 u52 52) u99 99) u116 116),Z1114,Z1114⟩,(R u46 (R u37 Z2285 37) 46),Z3353⟩,⟨⟨(R Z404 u104 104),(R (R (R Z6585 u52 52) u99 99) u116 116),(R Z404 u104 104),(R Z404 u104 104)⟩,(R u91 Z1385 91),(R (R Z2562 u34 34) u52 52),Z3644⟩,⟨⟨(R u46 Z675 46),(R Z6938 u104 104),(R u46 Z675 46),(R u46 Z675 46)⟩,(R u91 Z1592 91),(R Z2907 u116 116),Z3866⟩,⟨⟨Z828,(R Z7372 u104 104),Z828,Z828⟩,(R u37 Z1960 37),(R u121 Z3143 121),Z5148⟩⟩,⟨⟨⟨Z186,(R Z6070 u104 104),Z186,Z186⟩,⟨(R u85 Z1186 85),(R (R Z7843 u52 52) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2382,Z3415⟩,⟨⟨(R u10 Z480 10),(R Z6620 u104 104),(R u10 Z480 10),(R u10 Z480 10)⟩,Z1420,Z2700,Z3706⟩,⟨⟨Z729,(R Z7011 u104 104),Z729,Z729⟩,(R u94 Z1645 94),(R u121 Z2937 121),(R Z4297 u56 56)⟩,⟨⟨Z924,(R (R Z7453 u99 99) u104 104),Z924,Z924⟩,(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z3205 u110 110),(R (R Z5323 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5424 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z992,(R Z7536 u99 99),Z992,Z992⟩,(R u108 Z2197 108),Z3270⟩,⟨⟨Z300,(R (R Z6278 u52 52) u116 116),Z300,Z300⟩,(R Z1248 u86 86),(R u46 Z2437 46),Z3483⟩,⟨⟨(R u10 Z576 10),(R (R Z6775 u52 52) u116 116),(R u10 Z576 10),(R u10 Z576 10)⟩,(R u85 Z1487 85),(R (R Z2777 u38 38) u56 56),Z3776⟩,⟨⟨Z773,(R (R Z7114 u52 52) u116 116),Z773,Z773⟩,Z1787,(R u121 Z2982 121),(R (R Z4810 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R Z5739 u56 56),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1038 u116 116),(R (R (R Z7663 u52 52) u104 104) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R u108 Z2265 108),Z3311⟩,⟨⟨Z381,(R (R Z6385 u52 52) u116 116),Z381,Z381⟩,(R u94 Z1351 94),(R u57 Z2490 57),Z3577⟩,⟨⟨Z643,(R Z6861 u104 104),Z643,Z643⟩,(R u27 Z1559 27),Z2850,Z3823⟩,⟨⟨Z811,(R (R Z7303 u52 52) u116 116),Z811,Z811⟩,(R u101 Z1889 101),(R Z3100 u116 116),Z4945⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5997 u104 104),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,(R (R (R Z7793 u52 52) u99 99) u116 116),Z1158,Z1158⟩,(R u101 Z2317 101),Z3373⟩,⟨⟨(R u65 Z443 65),(R Z6590 u99 99),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1390 91),(R u98 Z2584 98),Z3656⟩,⟨⟨(R u10 Z682 10),(R Z6951 u104 104),(R u10 Z682 10),(R u10 Z682 10)⟩,Z1606,(R u57 Z2915 57),Z3881⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z7376 u104 104),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1970 37),Z3155,(R Z5174 u56 56)⟩⟩,⟨⟨⟨Z191,(R (R Z6087 u52 52) u116 116),Z191,Z191⟩,⟨(R u85 Z1190 85),(R (R Z7850 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2404,Z3436⟩,⟨⟨(R u27 Z518 27),(R Z6628 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1424 91),(R u37 Z2712 37),Z3722⟩,⟨⟨Z739,(R Z7015 u104 104),Z739,Z739⟩,Z1649,(R u121 Z2942 121),(R Z4751 u8 8)⟩,⟨⟨(R Z932 u86 86),(R Z7463 u104 104),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2086,Z3233,Z5366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5490 u56 56) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z7543 u104 104),Z1003,Z1003⟩,(R u108 Z2250 108),Z3277⟩,⟨⟨(R Z324 u8 8),(R Z6316 u99 99),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u57 (R u27 Z1258 27) 57),Z2445,Z3496⟩,⟨⟨Z596,Z6794,Z596,Z596⟩,(R u94 Z1532 94),(R Z2801 u86 86),Z3789⟩,⟨⟨Z777,(R Z7142 u99 99),Z777,Z777⟩,Z1825,(R u57 (R u27 Z3015 27) 57),(R Z4861 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5749 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z7682 u52 52) u116 116),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,(R u108 Z2272 108),Z3315⟩,⟨⟨Z387,(R Z6462 u104 104),Z387,Z387⟩,(R u27 Z1377 27),(R u121 Z2516 121),Z3593⟩,⟨⟨(R Z665 u69 69),(R (R Z6880 u52 52) u116 116),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1570 27),Z2856,Z3835⟩,⟨⟨Z818,(R (R Z7316 u52 52) u116 116),Z818,Z818⟩,(R u101 Z1896 101),(R u57 Z3117 57),(R Z5008 u56 56)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z6015 u52 52) u116 116),(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1174 u21 21),(R Z7810 u104 104),(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u46 Z2332 46),Z3380⟩,⟨⟨(R u10 Z460 10),(R Z6596 u99 99),(R u10 Z460 10),(R u10 Z460 10)⟩,(R u27 Z1395 27),Z2594,Z3668⟩,⟨⟨(R u94 Z700 94),Z6977,(R u94 Z700 94),(R u94 Z700 94)⟩,(R Z1628 u30 30),(R u57 Z2929 57),Z3891⟩,⟨⟨Z883,(R Z7402 u99 99),Z883,Z883⟩,(R u37 Z1974 37),(R u46 Z3175 46),(R Z5189 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z6134 u99 99),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1201,Z2416,Z3446⟩,⟨⟨(R u91 Z544 91),(R (R Z6694 u52 52) u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1428 91),(R u101 Z2732 101),Z3745⟩,⟨⟨Z752,(R (R Z7032 u52 52) u116 116),Z752,Z752⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2950 57),(R Z4757 u8 8)⟩,⟨⟨(R u27 Z941 27),(R Z7467 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,(R u121 Z2106 121),Z3246,Z5398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5408 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 Z970 91),(R (R Z7485 u52 52) u116 116),(R u91 Z970 91),(R u91 Z970 91)⟩,(R u108 (R u98 Z2145 98) 108),Z3260⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z6258 u99 99),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R (R Z1224 u8 8) u56 56),Z2429,Z3465⟩,⟨⟨(R u91 Z555 91),(R Z6723 u104 104),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1469 u21 21) u30 30),(R u101 (R u85 Z2742 85) 101),Z3752⟩,⟨⟨Z759,(R Z7073 u99 99),Z759,Z759⟩,(R u98 (R Z1759 u97 97) 98),(R u121 Z2974 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5535,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1021,(R (R Z7563 u52 52) u116 116),Z1021,Z1021⟩,(R u108 Z2257 108),Z3295⟩,⟨⟨Z336,(R (R Z6335 u52 52) u116 116),Z336,Z336⟩,(R u121 (R u91 Z1293 91) 121),(R Z2460 u44 44),Z3546⟩,⟨⟨(R u108 Z610 108),(R (R Z6825 u52 52) u116 116),(R u108 Z610 108),(R u108 Z610 108)⟩,(R u94 Z1545 94),Z2806,Z3810⟩,⟨⟨Z789,(R Z7150 u104 104),Z789,Z789⟩,(R u37 Z1879 37),(R (R Z3073 u44 44) u52 52),(R Z4888 u8 8)⟩⟩,⟨⟨⟨Z88,(R Z5849 u56 56),Z88,Z88⟩,⟨Z1107,(R (R Z7773 u99 99) u104 104),Z1107,Z1107⟩,(R u46 (R u37 Z2278 37) 46),Z3341⟩,⟨⟨(R Z401 u104 104),(R (R Z6570 u99 99) u104 104),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u91 Z1382 91),Z2541,Z3616⟩,⟨⟨Z671,(R Z6924 u104 104),Z671,Z671⟩,(R u91 Z1586 91),Z2894,Z3859⟩,⟨⟨Z825,(R (R (R Z7366 u52 52) u99 99) u116 116),Z825,Z825⟩,(R u101 Z1941 101),(R u121 Z3137 121),(R (R Z5098 u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6053,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1180,(R Z7815 u104 104),Z1180,Z1180⟩,(R u46 (R Z2353 u38 38) 46),Z3390⟩,⟨⟨(R u10 Z475 10),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u10 Z475 10),(R u10 Z475 10)⟩,(R u27 Z1402 27),(R Z2642 u116 116),Z3692⟩,⟨⟨Z726,(R (R (R Z7005 u52 52) u99 99) u116 116),Z726,Z726⟩,Z1640,(R u121 Z2934 121),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z906,Z7429,Z906,Z906⟩,Z2016,(R u94 Z3197 94),(R (R Z5218 u56 56) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5415,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z982 91),(R (R Z7531 u99 99) u104 104),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2188,Z3265⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R Z6262 u104 104),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,Z1233,Z2433,Z3472⟩,⟨⟨Z565,(R Z6770 u99 99),Z565,Z565⟩,(R u94 (R u85 Z1481 85) 94),Z2762,Z3760⟩,⟨⟨Z768,(R (R Z7091 u52 52) u116 116),Z768,Z768⟩,(R u98 (R Z1763 u97 97) 98),(R u121 Z2979 121),(R (R Z4802 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5721 u56 56),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R Z7657 u99 99),Z1032,Z1032⟩,(R u108 Z2261 108),Z3303⟩,⟨⟨(R Z350 u69 69),Z6355,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1322,(R u108 Z2480 108),Z3564⟩,⟨⟨Z621,(R Z6858 u104 104),Z621,Z621⟩,(R u94 (R Z1551 u86 86) 94),(R Z2830 u56 56),Z3816⟩,⟨⟨(R Z801 u8 8),(R (R Z7168 u52 52) u116 116),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1883 37),(R u108 Z3090 108),(R Z4903 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5954,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,(R Z7789 u99 99),Z1148,Z1148⟩,(R u37 Z2291 37),Z3355⟩,⟨⟨(R Z405 u104 104),(R (R (R Z6586 u52 52) u99 99) u116 116),(R Z405 u104 104),(R Z405 u104 104)⟩,(R u91 Z1387 91),(R (R Z2565 u34 34) u52 52),Z3645⟩,⟨⟨(R u10 Z676 10),(R (R Z6942 u52 52) u116 116),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u91 Z1596 91),(R (R Z2908 u104 104) u116 116),Z3868⟩,⟨⟨Z829,(R (R (R Z7373 u52 52) u104 104) u116 116),Z829,Z829⟩,(R u37 Z1961 37),(R u121 Z3144 121),Z5150⟩⟩,⟨⟨⟨Z188,(R Z6072 u104 104),Z188,Z188⟩,⟨(R u85 Z1187 85),(R (R Z7844 u52 52) u116 116),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2392,Z3417⟩,⟨⟨(R u10 Z481 10),(R Z6622 u104 104),(R u10 Z481 10),(R u10 Z481 10)⟩,(R u91 Z1421 91),(R u37 Z2703 37),Z3716⟩,⟨⟨Z732,(R (R (R Z7012 u52 52) u104 104) u116 116),Z732,Z732⟩,(R u94 Z1646 94),(R u121 Z2939 121),(R Z4327 u86 86)⟩,⟨⟨Z925,(R (R (R Z7457 u52 52) u99 99) u116 116),Z925,Z925⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3211,Z5333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5457 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z995,(R Z7537 u99 99),Z995,Z995⟩,(R u108 Z2200 108),Z3271⟩,⟨⟨(R Z321 u8 8),(R (R Z6280 u52 52) u116 116),(R Z321 u8 8),(R Z321 u8 8)⟩,(R Z1250 u86 86),(R u46 Z2438 46),Z3489⟩,⟨⟨(R u10 Z579 10),Z6781,(R u10 Z579 10),(R u10 Z579 10)⟩,(R u85 Z1493 85),(R Z2778 u38 38),Z3784⟩,⟨⟨Z774,(R (R Z7137 u99 99) u104 104),Z774,Z774⟩,Z1788,(R u57 (R u27 Z3003 27) 57),(R (R Z4811 u8 8) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5743 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u116 116),(R Z7664 u104 104),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R u108 Z2266 108),Z3312⟩,⟨⟨Z382,(R (R Z6386 u52 52) u116 116),Z382,Z382⟩,(R Z1357 u74 74),(R u57 Z2493 57),Z3578⟩,⟨⟨Z647,(R (R Z6874 u52 52) u116 116),Z647,Z647⟩,(R u27 Z1560 27),Z2853,Z3824⟩,⟨⟨Z812,Z7308,Z812,Z812⟩,(R u101 Z1891 101),(R u57 Z3106 57),(R Z4948 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5999 u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z7794 u99 99),Z1167,Z1167⟩,(R u101 Z2320 101),Z3375⟩,⟨⟨(R u65 Z447 65),(R Z6593 u99 99),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1391 91),(R u98 Z2586 98),Z3661⟩,⟨⟨(R u46 (R u10 Z684 10) 46),(R (R Z6955 u52 52) u116 116),(R u46 (R u10 Z684 10) 46),(R u46 (R u10 Z684 10) 46)⟩,Z1616,(R u57 Z2924 57),Z3883⟩,⟨⟨(R u65 Z866 65),(R (R Z7388 u52 52) u116 116),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u37 Z1971 37),Z3158,(R Z5183 u56 56)⟩⟩,⟨⟨⟨Z192,(R (R Z6088 u52 52) u116 116),Z192,Z192⟩,⟨Z1193,(R (R Z7851 u52 52) u116 116),Z1193,Z1193⟩,Z2406,Z3441⟩,⟨⟨(R u27 Z522 27),(R (R Z6676 u52 52) u116 116),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1425 91),(R u37 Z2714 37),Z3724⟩,⟨⟨Z742,(R (R Z7027 u52 52) u116 116),Z742,Z742⟩,Z1651,(R u121 Z2943 121),(R Z4752 u8 8)⟩,⟨⟨(R Z934 u86 86),(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z934 u86 86),(R Z934 u86 86)⟩,(R u121 Z2093 121),Z3234,(R Z5369 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5495 u56 56) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R Z7544 u104 104),Z1006,Z1006⟩,(R u108 Z2251 108),Z3280⟩,⟨⟨Z326,(R Z6318 u104 104),Z326,Z326⟩,(R u57 (R u27 Z1267 27) 57),(R u46 Z2449 46),Z3508⟩,⟨⟨(R u108 Z598 108),(R Z6798 u104 104),(R u108 Z598 108),(R u108 Z598 108)⟩,(R u94 Z1533 94),(R Z2802 u86 86),Z3791⟩,⟨⟨Z778,(R Z7143 u99 99),Z778,Z778⟩,(R (R (R Z1842 u34 34) u44 44) u52 52),(R u121 (R u91 Z3029 91) 121),(R (R Z4864 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5757 u56 56),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R Z7683 u52 52) u116 116),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,(R u108 Z2273 108),Z3316⟩,⟨⟨Z390,(R Z6464 u104 104),Z390,Z390⟩,(R u91 Z1378 91),(R u121 Z2519 121),Z3596⟩,⟨⟨(R Z666 u69 69),(R Z6892 u99 99),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u27 Z1572 27),Z2857,Z3839⟩,⟨⟨Z819,(R Z7334 u99 99),Z819,Z819⟩,(R u101 Z1901 101),(R u57 Z3118 57),(R Z5052 u56 56)⟩⟩,⟨⟨⟨Z141,(R (R Z6016 u52 52) u116 116),Z141,Z141⟩,⟨(R u85 Z1175 85),(R Z7811 u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u46 Z2341 46),Z3382⟩,⟨⟨(R u10 Z463 10),(R Z6600 u99 99),(R u10 Z463 10),(R u10 Z463 10)⟩,(R u27 Z1397 27),Z2613,Z3670⟩,⟨⟨(R u94 Z705 94),(R (R Z6978 u52 52) u116 116),(R u94 Z705 94),(R u94 Z705 94)⟩,(R Z1629 u30 30),(R u121 Z2930 121),(R Z3979 u8 8)⟩,⟨⟨Z885,(R Z7403 u104 104),Z885,Z885⟩,(R u101 Z1998 101),Z3186,Z5197⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6138 u104 104),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1202,Z2418,Z3449⟩,⟨⟨(R u91 Z546 91),(R (R Z6696 u52 52) u116 116),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u91 Z1429 91),(R u101 Z2734 101),Z3746⟩,⟨⟨Z754,(R (R Z7033 u52 52) u116 116),Z754,Z754⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2951 57),(R Z4759 u8 8)⟩,⟨⟨(R u27 Z945 27),(R (R Z7479 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2112 u97 97),Z3247,(R Z5399 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22866 ok22866)
