import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s23764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1134990677303123992) (lf 57349) (lf 57349)) (node (lf 483375) (lf 1153057303689166860) (lf 483375) (lf 483375)) (node (lf 14430134419) (lf 129752305074196) (lf 14430134419) (lf 14430134419)) (lf 1693423836756623476)) (node (node (lf 1215997190170861574) (lf 878307492533633076) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 2023609) (lf 891789696731021320) (lf 2023609) (lf 2023609)) (node (lf 9298167940976811278492) (lf 8117450188125295378468) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358887647)) (node (node (lf 101165808427156) (lf 136348770959472) (lf 101165808427156) (lf 101165808427156)) (node (lf 1135012671898730652) (lf 999913472794427400) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 122059750096976) (lf 16443547845) (lf 16443547845)) (lf 3326223)) (node (node (lf 35736342749209) (lf 1008901981559586862) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294601) (lf 130851279847436) (lf 4765294601) (lf 4765294601)) (lf 69826438324271) (lf 3359063))) (node (node (node (lf 1335431) (lf 125354795688036) (lf 1335431) (lf 1335431)) (node (lf 7449468943) (lf 1062947928685772826) (lf 7449468943) (lf 7449468943)) (node (lf 990909030104334484) (lf 8781532969282489057306) (lf 990909030104334484) (lf 990909030104334484)) (lf 16980599003)) (node (node (lf 1812127763) (lf 1116999922454822970) (lf 1812127763) (lf 1812127763)) (node (lf 4362543129) (lf 846758097832804360) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194702) (lf 8707854084876131860516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023808609)) (node (node (lf 121506840682651) (lf 7895918115857467949080) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325103) (lf 7231763265011608305676) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 130857722298476) (lf 131407143297191) (lf 131407143297191)) (lf 3326241)) (node (node (lf 106113677893785) (lf 1116998268758130752) (lf 106113677893785) (lf 106113677893785)) (node (lf 1794255) (lf 7674584203072756809742) (lf 1794255) (lf 1794255)) (lf 1657395039200723024) (lf 3514795))) (node (node (node (lf 4630618117) (lf 1035935127282958366) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 1112503470323793988) (lf 417827) (lf 417827)) (node (lf 9076798001593970114710) (lf 7231970441589584003104) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672121417788)) (node (node (lf 117110136348821) (lf 1135014321366990912) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094124059) (lf 990879885126008840) (lf 4094124059) (lf 4094124059)) (node (lf 123710025212113) (lf 108864805060676) (lf 123710025212113) (lf 123710025212113)) (lf 141304359002337)) (node (node (lf 8117414157133615939724) (lf 86871888494622) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17248559295) (lf 87970325725196) (lf 17248559295) (lf 17248559295)) (lf 8255299691) (lf 3424567)) (node (node (lf 6778331173) (lf 1135043453861691504) (lf 6778331173) (lf 6778331173)) (node (lf 15906611405) (lf 8191291195521168441358) (lf 15906611405) (lf 15906611405)) (lf 2056371) (lf 3424633))) (node (node (node (lf 4764852231) (lf 107213658914856) (lf 4764852231) (lf 4764852231)) (node (lf 6936804533563976614036) (lf 14765416540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 122056528871456) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 10671546503) (lf 123154631360608) (lf 10671546503) (lf 10671546503)) (node (lf 4362575925) (lf 999902477677985800) (lf 4362575925) (lf 4362575925)) (node (lf 15772442787) (lf 8191345268403510935620) (lf 15772442787) (lf 15772442787)) (lf 3227907)) (node (node (lf 122606352326799) (lf 116558702444628) (lf 122606352326799) (lf 122606352326799)) (node (lf 1613893) (lf 7674728317161321299980) (lf 1613893) (lf 1613893)) (lf 139104127639781) (lf 3342661)) (node (node (lf 15503532199) (lf 974856) (lf 15503532199) (lf 15503532199)) (node (lf 16040730831) (lf 7305793440084505690132) (lf 16040730831) (lf 16040730831)) (lf 16712114389) (lf 10470121539)))) (node (node (node (node (lf 286727) (lf 95667981738030) (lf 286727) (lf 286727)) (node (lf 1342130966965370914) (lf 846775146168942612) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 64327672045637) (lf 87971265249306) (lf 64327672045637) (lf 64327672045637)) (lf 17249018101)) (node (node (lf 11745353871) (lf 1035935128759353396) (lf 11745353871) (lf 11745353871)) (node (lf 1564839) (lf 999876089398525960) (lf 1564839) (lf 1564839)) (node (lf 53332690034775) (lf 108862657576996) (lf 53332690034775) (lf 53332690034775)) (lf 140204578824383)) (node (node (lf 1270046982769172498) (lf 139647305891952) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 4362592315) (lf 14898937864) (lf 4362592315) (lf 4362592315)) (node (lf 134706081079461) (lf 8191345275000580702288) (lf 134706081079461) (lf 134706081079461)) (lf 3277077)) (node (node (lf 1297071879269629976) (lf 8265006135112823734324) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 647235) (lf 8781650055176219508748) (lf 647235) (lf 647235)) (lf 110621361578709332567638062) (lf 3178845))) (node (node (node (lf 1597579) (lf 10469900355) (lf 1597579) (lf 1597579)) (node (lf 12819226767) (lf 1112496871106445348) (lf 12819226767) (lf 12819226767)) (node (lf 1098999269653250196) (lf 8117504225823265783834) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17114816699)) (node (node (lf 10403111059) (lf 954870336271843392) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 1062930883167813640) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 8707746011679214305340) (lf 1843297) (lf 1843297)) (lf 70927023611969)) (node (node (lf 103914386186381) (lf 864774698855563288) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325167) (lf 8781289767206029213708) (lf 17114325167) (lf 17114325167)) (lf 16711999657) (lf 3457321)) (node (node (lf 123708011454621) (lf 9372062987713613070400) (lf 123708011454621) (lf 123708011454621)) (node (lf 1925315) (lf 8781496933888400261134) (lf 1925315) (lf 1925315)) (lf 1007715) (lf 3309933))) (node (node (node (lf 10000375941) (lf 1134993976845107230) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 999906881429028932) (lf 1466531) (lf 1466531)) (node (lf 8255152219) (lf 8117450185926272122912) (lf 8255152219) (lf 8255152219)) (lf 141304224768189)) (node (node (lf 7822230218758660702340) (lf 1035944475614822484) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001394393243) (lf 1153009474127265800) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345490593) (lf 8781541999571487998020) (lf 141302345490593) (lf 141302345490593)) (lf 141304358772929)) (node (node (lf 18144022454287) (lf 864790094971142196) (lf 18144022454287) (lf 18144022454287)) (node (lf 17248559289) (lf 6936714439023520940044) (lf 17248559289) (lf 17248559289)) (lf 16846266603) (lf 3350935)) (node (node (lf 125906229469349) (lf 98416222961672) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465223) (lf 129751902421006) (lf 5436465223) (lf 5436465223)) (lf 9224480056518695862450) (lf 3187075))) (node (node (node (lf 13355901063) (lf 878300895061114926) (lf 13355901063) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 15838666860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12839492374438441861204) (lf 8191345248612301635616) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345000124)) (node (node (lf 18143619768329) (lf 1117015865977405536) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115557187765) (lf 13153894408) (lf 106115557187765) (lf 106115557187765)) (node (lf 64328745918533) (lf 8781713136357328388164) (lf 64328745918533) (lf 64328745918533)) (lf 3227913)) (node (node (lf 105014032031887) (lf 136349911810160) (lf 105014032031887) (lf 105014032031887)) (node (lf 954875284410613892) (lf 8707745985290935238668) (lf 954875284410613892) (lf 954875284410613892)) (lf 130307833233612) (lf 3195211)) (node (node (lf 8486285992611741450374) (lf 129754385448968) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040845519) (lf 8191237155624174780436) (lf 16040845519) (lf 16040845519)) (lf 16980549813) (lf 711652313336627224)))) (node (node (node (node (lf 9518817198302440767492) (lf 107214867234874) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 499725) (lf 999897533499818004) (lf 499725) (lf 499725)) (node (lf 121510330785989) (lf 8781388854094412939290) (lf 121510330785989) (lf 121510330785989)) (lf 2056315)) (node (node (lf 1712271) (lf 1144021519816441908) (lf 1712271) (lf 1712271)) (node (lf 2023575) (lf 738668406630367240) (lf 2023575) (lf 2023575)) (node (lf 105784551419033653416149022) (lf 8191291207615796346916) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445881518900173848766)) (node (node (lf 102815008792731) (lf 1144050654123114616) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 999920069864292360) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 9445732879214366670928) (lf 1892455) (lf 1892455)) (lf 3473689)) (node (node (lf 10805829789) (lf 954865383100809274) (lf 10805829789) (lf 10805829789)) (node (lf 876635) (lf 8781316789903305113614) (lf 876635) (lf 876635)) (lf 1144045712696983726) (lf 3293533))) (node (node (node (lf 7158066364012550996100) (lf 138548935221372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131404458745999) (lf 882808893070671932) (lf 131404458745999) (lf 131404458745999)) (node (lf 12618104422856248573974) (lf 120956614574106) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2072701)) (node (node (lf 46732801155093) (lf 1008913531800387648) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 10334978056) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329681) (lf 8117459208518689669180) (lf 70925010329681) (lf 70925010329681)) (lf 70926889525345)) (node (node (lf 103914654638221) (lf 9298113859841822457880) (lf 103914654638221) (lf 103914654638221)) (node (lf 70922862567457) (lf 8781316788803793485836) (lf 70922862567457) (lf 70922862567457)) (lf 15436906664) (lf 3326251)) (node (node (lf 8265006124671624773784) (lf 1008923971792142422) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8634058124478226382986) (lf 8191237152325639897102) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056437) (lf 3457393))) (node (node (node (lf 13221666949) (lf 878300894658461736) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337380) (lf 936857586157355078) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853203) (lf 9445615759235775758368) (lf 14832853203) (lf 14832853203)) (lf 141304224719085)) (node (node (lf 5838675991) (lf 1144030866671910996) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 11006148616) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1153045214564942032) (lf 8191291225207982391364) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 141303956119745)) (node (node (lf 34636831121423) (lf 1008908581582143546) (lf 34636831121423) (lf 34636831121423)) (node (lf 565315) (lf 8117306059743079727116) (lf 565315) (lf 565315)) (lf 1941613) (lf 3506497)) (node (node (lf 1026913085091496068) (lf 103366105989128) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 6375989319) (lf 7231817312605183361044) (lf 6375989319) (lf 6375989319)) (lf 8121131061) (lf 3441021))) (node (node (node (lf 1155211) (lf 1008913530592428078) (lf 1155211) (lf 1155211)) (node (lf 417831) (lf 999920075568562268) (lf 417831) (lf 417831)) (node (lf 1567320846489067604) (lf 7231970443788607258660) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 2089087)) (node (node (lf 10330428900450345598984) (lf 1144037463741677664) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100906021021) (lf 1153029265336860680) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789637) (lf 120959567364166) (lf 15369789637) (lf 15369789637)) (lf 3260685)) (node (node (lf 122608365592719) (lf 9371783745845017919518) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 8117459182130410602508) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3211601)) (node (node (lf 1333096278779002888) (lf 1112496869495832588) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 7584096337) (lf 108861583835156) (lf 7584096337) (lf 7584096337)) (lf 991351) (lf 954846693215076376)))) (node (node (node (node (lf 1335429) (lf 116561320050772) (lf 1335429) (lf 1335429)) (node (lf 7315365925) (lf 891797393312735258) (lf 7315365925) (lf 7315365925)) (node (lf 121510330671253) (lf 7674728324857902694426) (lf 121510330671253) (lf 121510330671253)) (lf 8523833403)) (node (node (lf 1712289) (lf 1008913531397734458) (lf 1712289) (lf 1712289)) (node (lf 3825639465) (lf 999877188910170120) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 122056797306916) (lf 123710025162911) (lf 123710025162911)) (lf 70927023841393)) (node (node (lf 8043618171440365453450) (lf 810733705034629144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575611) (lf 1062971565098647560) (lf 12953575611) (lf 12953575611)) (node (lf 16040911047) (lf 140752253354076) (lf 16040911047) (lf 16040911047)) (lf 3326235)) (node (node (lf 123705863954585) (lf 1008911877164236864) (lf 123705863954585) (lf 123705863954585)) (node (lf 1794253) (lf 7231844330904412749838) (lf 1794253) (lf 1794253)) (lf 70926084202605) (lf 3277151))) (node (node (node (lf 2483101701) (lf 837756401438113822) (lf 2483101701) (lf 2483101701)) (node (lf 1581225) (lf 990895284127760444) (lf 1581225) (lf 1581225)) (node (lf 1108007568553951430) (lf 140747824168986) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889361469)) (node (node (lf 10182981059645083369476) (lf 107215269527616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16711622825) (lf 1071941381091704840) (lf 16711622825) (lf 16711622825)) (node (lf 53332555735073) (lf 129754989428796) (lf 53332555735073) (lf 53332555735073)) (lf 70926621089857)) (node (node (lf 121508719730837) (lf 9371954879332323426328) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705601568) (lf 8781343810401557757964) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7449976939) (lf 3506485)) (node (node (lf 1017911383462019235) (lf 1144037459111051360) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 14027432077) (lf 108861181181966) (lf 14027432077) (lf 14027432077)) (lf 2056439) (lf 3473779))) (node (node (node (lf 1006706695) (lf 1008898684836642856) (lf 1006706695) (lf 1006706695)) (node (lf 101716973625493) (lf 1112519963132674118) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 8117504229121800667168) (lf 16846151899) (lf 16846151899)) (lf 141304224653501)) (node (node (lf 10268893319) (lf 1135024766928781398) (lf 10268893319) (lf 10268893319)) (node (lf 68723839311931) (lf 882808885621522440) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564843680) (lf 122058944790596) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 1157564758855778496)) (node (node (lf 88521357615255) (lf 105563586166848) (lf 88521357615255) (lf 88521357615255)) (node (lf 1614019) (lf 103363488743436) (lf 1614019) (lf 1614019)) (lf 7584194661) (lf 3195205)) (node (node (lf 1368103) (lf 135802974158856) (lf 1368103) (lf 1368103)) (node (lf 6375989263) (lf 6936714443421567451156) (lf 6375989263) (lf 6375989263)) (lf 7852564533) (lf 3441023))) (node (node (node (lf 17985282052) (lf 1116999921649516590) (lf 17985282052) (lf 17985282052)) (node (lf 1515699) (lf 693631310173929480) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 8781496945983028166692) (lf 139103053717661) (lf 139103053717661)) (lf 115457138711704186634616894)) (node (node (lf 87971199107220) (lf 1144039662764933220) (lf 87971199107220) (lf 87971199107220)) (node (lf 139100905971869) (lf 1062958370958917640) (lf 139100905971869) (lf 139100905971869)) (node (lf 125909316706469) (lf 140750776959046) (lf 125909316706469) (lf 125909316706469)) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 9372080983420424912926) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 963883583311200390) (lf 8781587004781436207116) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826572574823) (lf 3342673)) (node (node (lf 12416524453) (lf 16577036300) (lf 12416524453) (lf 12416524453)) (node (lf 5839167571) (lf 8191291198819703324692) (lf 5839167571) (lf 5839167571)) (lf 2040055) (lf 83570400452632))))) (node (node (node (node (node (lf 155653) (lf 1135014318682636312) (lf 155653) (lf 155653)) (node (lf 876591) (lf 882803942785318926) (lf 876591) (lf 876591)) (node (lf 8043744303020015894674) (lf 130851816718356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 13872528070710259515448)) (node (node (lf 1216014782356905990) (lf 954870335466537012) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1564851) (lf 936825693675814920) (lf 1564851) (lf 1564851)) (node (lf 9298154428528259072156) (lf 8707745998485074772004) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358887615)) (node (node (lf 1269787) (lf 136352529055856) (lf 1269787) (lf 1269787)) (node (lf 1135011022429913244) (lf 1062963868517138440) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16443547813) (lf 129756331606096) (lf 16443547813) (lf 16443547813)) (lf 3178773)) (node (node (lf 53328528793625) (lf 9371954891426951331886) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436399625) (lf 140746884644876) (lf 5436399625) (lf 5436399625)) (lf 69826438291503) (lf 3408215))) (node (node (node (lf 1597575) (lf 125357413072996) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 12013797408) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098999269653364884) (lf 108861986488346) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980598971)) (node (node (lf 5570256915) (lf 1135009370007896122) (lf 5570256915) (lf 5570256915)) (node (lf 8120705081) (lf 882786895388639240) (lf 8120705081) (lf 8120705081)) (node (lf 8265145767599913156766) (lf 7305793462074738245692) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70927023808577)) (node (node (lf 86322065875085) (lf 711652311524687896) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 7674485122781442850828) (lf 12819325087) (lf 12819325087)) (node (lf 9076870067985174806694) (lf 140753327095916) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375401)) (node (node (lf 123705863938201) (lf 1135012667536048192) (lf 123705863938201) (lf 123705863938201)) (node (lf 1925327) (lf 90169483231246) (lf 1925327) (lf 1925327)) (lf 1657395039200706640) (lf 3391845))) (node (node (node (lf 2483200005) (lf 86870747643934) (lf 2483200005) (lf 2483200005)) (node (lf 417811) (lf 13154803780) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 103364830920736) (lf 1794139) (lf 1794139)) (lf 114852675792886373586534460)) (node (node (lf 6641530511650192507012) (lf 1144021520621748288) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 94905178124558541550665754) (lf 999887084514967560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345490653) (lf 8117459212916736180292) (lf 141302345490653) (lf 141302345490653)) (lf 141304359002305)) (node (node (lf 8117414155484147122316) (lf 1144001177240715294) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 8191075021639542636556) (lf 12953559225) (lf 12953559225)) (lf 909419) (lf 3506487)) (node (node (lf 55528894308389) (lf 1144050653250650224) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832738445) (lf 8781587005880947834894) (lf 14832738445) (lf 14832738445)) (lf 1859795) (lf 3449251))) (node (node (node (lf 10134610055) (lf 1116999921246863400) (lf 10134610055) (lf 10134610055)) (node (lf 9002857885867424759972) (lf 14899634270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057755) (lf 129753110380576) (lf 68725987057755) (lf 68725987057755)) (lf 139104127525053)) (node (node (lf 14429708439) (lf 123152819290179) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311925) (lf 1071960072789655560) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 8707854102468317904964) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3318163)) (node (node (lf 122608365609119) (lf 123155772211296) (lf 122608365609119) (lf 122608365609119)) (node (lf 6778691653) (lf 107761535320076) (lf 6778691653) (lf 6778691653)) (lf 139104127590605) (lf 3227975)) (node (node (lf 11745419427) (lf 2023432) (lf 11745419427) (lf 11745419427)) (node (lf 14966972615) (lf 7674728321559367811092) (lf 14966972615) (lf 14966972615)) (lf 16712114357) (lf 92368305414184)))) (node (node (node (node (lf 548871) (lf 98966516621364) (lf 548871) (lf 548871)) (node (lf 499749) (lf 882803943187972116) (lf 499749) (lf 499749)) (node (lf 51132995510293) (lf 7231862351899992031258) (lf 51132995510293) (lf 51132995510293)) (lf 16712114361)) (node (node (lf 7600842271574514024582) (lf 107214464221236) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1564823) (lf 1062926485121237000) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 8117459195324550135844) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334)) (node (node (lf 1270064574955216914) (lf 139651063988336) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 4362592303) (lf 15838576648) (lf 4362592303) (lf 4362592303)) (node (lf 130307497435301) (lf 8781641085360360095824) (lf 130307497435301) (lf 130307497435301)) (lf 3326229)) (node (node (lf 1297089471455674392) (lf 9298023803242437673012) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 745551) (lf 7231790287708884205582) (lf 745551) (lf 745551)) (lf 110621361578709332299202606) (lf 3195229))) (node (node (node (lf 1335443) (lf 13087506544) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 936838887815667748) (lf 16040583343) (lf 16040583343)) (node (lf 1761367) (lf 8191291202118238208026) (lf 1761367) (lf 1761367)) (lf 16846250171)) (node (node (lf 14161240211) (lf 963877535526600768) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 1071938082556772360) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051153) (lf 8781532987974186729532) (lf 53332690051153) (lf 53332690051153)) (lf 70926889590897)) (node (node (lf 121506572230797) (lf 8265096191712208519192) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325151) (lf 6051198665889813790732) (lf 17114325151) (lf 17114325151)) (lf 16711983273) (lf 3522857)) (node (node (lf 12953329817) (lf 9372081002112122585152) (lf 12953329817) (lf 12953329817)) (node (lf 1925339) (lf 7305793436785970806798) (lf 1925339) (lf 1925339)) (lf 1007699) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1135014319085289502) (lf 11074117765) (lf 11074117765)) (node (lf 1466515) (lf 1112511166905303108) (lf 1466515) (lf 1466515)) (node (lf 6241869851) (lf 8191237162221244547104) (lf 6241869851) (lf 6241869851)) (lf 139105067180253)) (node (node (lf 7822230220957683957892) (lf 116561319690324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855787295844221082) (lf 846766893925957640) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345474257) (lf 9445624786226239815748) (lf 141302345474257) (lf 141302345474257)) (lf 141304224751841)) (node (node (lf 52229017165851) (lf 1008905283047260212) (lf 52229017165851) (lf 52229017165851)) (node (lf 17248559265) (lf 7231862344203410636812) (lf 17248559265) (lf 17248559265)) (lf 16040943843) (lf 3375425)) (node (node (lf 125906229436549) (lf 98416625664008) (lf 125906229436549) (lf 125906229436549)) (node (lf 6376005711) (lf 130851414065166) (lf 6376005711) (lf 6376005711)) (lf 8389599349) (lf 3219847))) (node (node (node (lf 13356032135) (lf 878304193596047406) (lf 13356032135) (lf 13356032135)) (node (lf 466995) (lf 16577822828) (lf 466995) (lf 466995)) (node (lf 1567305453124927572) (lf 9445723845626832846880) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 9445872513899808129212)) (node (node (lf 18143619751945) (lf 1135030264486920288) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115557187741) (lf 999906875724562440) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930162274341) (lf 114362497499206) (lf 59930162274341) (lf 59930162274341)) (lf 3178765)) (node (node (lf 122606218076303) (lf 138548935098480) (lf 122606218076303) (lf 122606218076303)) (node (lf 1026932878448541828) (lf 8781532961585907662860) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 138554371817676) (lf 3260747)) (node (node (lf 1384489) (lf 130849266098184) (lf 1384489) (lf 1384489)) (node (lf 14966972559) (lf 8707745989688981749780) (lf 14966972559) (lf 14966972559)) (lf 16443547861) (lf 837753102903230488)))) (node (node (node (node (lf 1106053) (lf 105563586388032) (lf 1106053) (lf 1106053)) (node (lf 892989) (lf 1062947928283119636) (lf 892989) (lf 892989)) (node (lf 121510330785941) (lf 7231970438291049119770) (lf 121510330785941) (lf 121510330785941)) (lf 8523849851)) (node (node (lf 1319053) (lf 864793392365174842) (lf 1319053) (lf 1319053)) (node (lf 9076653869361316282518) (lf 846754799297871880) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664121374) (lf 8707800041680603316260) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9408965512754617893054)) (node (node (lf 6862900449933387776138) (lf 1144050657881211000) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228243487) (lf 1062970465587003400) (lf 4228243487) (lf 4228243487)) (node (lf 13208400238163494748198) (lf 122060555403356) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3162395)) (node (node (lf 106113677910173) (lf 1008908578629353530) (lf 106113677910173) (lf 106113677910173)) (node (lf 1486246157188972610) (lf 7231817309306648477710) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 1076488969238724782) (lf 3342685))) (node (node (node (lf 1089541) (lf 138551552606332) (lf 1089541) (lf 1089541)) (node (lf 1071961176664227982) (lf 1112496872717058108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609976631495) (lf 122056126218266) (lf 122609976631495) (lf 122609976631495)) (lf 68727732019293)) (node (node (lf 10182836929063844724740) (lf 1026927930309902400) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526425) (lf 990876586591076360) (lf 12953526425) (lf 12953526425)) (node (lf 53332689952801) (lf 114361826410556) (lf 53332689952801) (lf 53332689952801)) (lf 70926889525313)) (node (node (lf 121508719763613) (lf 963853890657894424) (lf 121508719763613) (lf 121508719763613)) (node (lf 70922862534689) (lf 7674539165976971395084) (lf 70922862534689) (lf 70922862534689)) (lf 16644882600) (lf 3391797)) (node (node (lf 303139) (lf 1035951067114553440) (lf 303139) (lf 303139)) (node (lf 14027432133) (lf 8707745986390446866446) (lf 14027432133) (lf 14027432133)) (lf 2007267) (lf 3482023))) (node (node (node (lf 13221798021) (lf 878304193193394216) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337364) (lf 1112503470458011718) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846135515) (lf 7674737335355692335136) (lf 16846135515) (lf 16846135515)) (lf 141304224719069)) (node (node (lf 5838725143) (lf 1035945575126450262) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 990882084149297160) (lf 1548349) (lf 1548349)) (node (lf 1013431976714698912) (lf 8707800059272789360708) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1157564759124410592)) (node (node (lf 52229017165839) (lf 102265051283514) (lf 52229017165839) (lf 52229017165839)) (node (lf 581699) (lf 8781388846397831544844) (lf 581699) (lf 581699)) (lf 68727060930667) (lf 3522881)) (node (node (lf 8412526037914533249156) (lf 107764152565768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731143) (lf 84672327663636) (lf 7449731143) (lf 7449731143)) (lf 8389566565) (lf 3539325))) (node (node (node (lf 1171595) (lf 1026927929101942830) (lf 1171595) (lf 1171595)) (node (lf 516135) (lf 1062971569863491678) (lf 516135) (lf 516135)) (node (lf 139103322218709) (lf 7305757420083579682852) (lf 139103322218709) (lf 139103322218709)) (lf 70927023726687)) (node (node (lf 88520954929301) (lf 125357412712548) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115557138589) (lf 13288128520) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789605) (lf 122059079008326) (lf 15369789605) (lf 15369789605)) (lf 3293453)) (node (node (lf 7010483411371519295630) (lf 8265006123018195828766) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 6912925767) (lf 114358605185036) (lf 6912925767) (lf 6912925767)) (lf 62129856929895) (lf 3244369)) (node (node (lf 11342766245) (lf 9395658764) (lf 11342766245) (lf 11342766245)) (node (lf 1513271053890756686) (lf 8191246162823429537812) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1040503) (lf 1008889888743620632)))) (node (node (node (node (lf 1597573) (lf 123155772432480) (lf 1597573) (lf 1597573)) (node (lf 7315169293) (lf 12013748250) (lf 7315169293) (lf 7315169293)) (node (lf 134705007206549) (lf 107762474844186) (lf 134705007206549) (lf 134705007206549)) (lf 8255266875)) (node (node (lf 114359947870348) (lf 1026927929907249210) (lf 114359947870348) (lf 114359947870348)) (node (lf 3825639449) (lf 1062927584632881160) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 129753378816036) (lf 140202833862815) (lf 140202833862815)) (lf 70927023841377)) (node (node (lf 8043618172539877081226) (lf 954848893110747160) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575599) (lf 1071978764487606280) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 129757271130206) (lf 16040911015) (lf 16040911015)) (lf 3178785)) (node (node (lf 12953329823) (lf 9150593972437638709312) (lf 12953329823) (lf 12953329823)) (node (lf 1925325) (lf 7674566188674247294990) (lf 1925325) (lf 1925325)) (lf 62129856946257) (lf 3318163))) (node (node (node (lf 4630585349) (lf 864777999202385950) (lf 4630585349) (lf 4630585349)) (node (lf 12886327464) (lf 999902483382517820) (lf 12886327464) (lf 12886327464)) (node (lf 1108007568553951382) (lf 7231862355198526914592) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727329366109)) (node (node (lf 10182981059645284720644) (lf 1116998270033264704) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16711622809) (lf 846764694902669320) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313249) (lf 130854501072956) (lf 70925010313249) (lf 70925010313249)) (lf 70926620958785)) (node (node (lf 121508719730829) (lf 1143997876692451352) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705568800) (lf 6051252709085342334988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8255283307) (lf 3522869)) (node (node (lf 1351717) (lf 9298276029010826690656) (lf 1351717) (lf 1351717)) (node (lf 14832738501) (lf 8191246159524894654478) (lf 14832738501) (lf 14832738501)) (lf 2023635) (lf 3252619))) (node (node (node (lf 4764803079) (lf 1008913530189774888) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025317) (lf 13960110160) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070875) (lf 8191291205416773091360) (lf 14967070875) (lf 14967070875)) (lf 141304224522429)) (node (node (lf 14429659287) (lf 1144031962425442390) (lf 14429659287) (lf 14429659287)) (node (lf 4094124085) (lf 891816085010481160) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214430625952) (lf 129755526299716) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 1157563659344150720)) (node (node (lf 105014166282395) (lf 1135012669683630144) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630403) (lf 8117414146134136815628) (lf 1630403) (lf 1630403)) (lf 8389533805) (lf 3227973)) (node (node (lf 3154452519) (lf 135803645329416) (lf 3154452519) (lf 3154452519)) (node (lf 7449731087) (lf 7231862348601457147924) (lf 7449731087) (lf 7449731087)) (lf 7852433461) (lf 3473791))) (node (node (node (lf 918820095354028164) (lf 1135002772938129454) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1564857) (lf 720652908340805640) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 7305793448880598712356) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304358985967)) (node (node (lf 828750302635278484) (lf 126456924340326) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 864795044787683484) (lf 1071965570347876360) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 16443613413) (lf 8707854103567829532742) (lf 16443613413) (lf 16443613413)) (lf 3244303)) (node (node (lf 8191210140627843072142) (lf 8265006128515753967656) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1035941177349128326) (lf 120955675049996) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856897071) (lf 3375445)) (node (node (lf 1384613) (lf 999876089398845452) (lf 1384613) (lf 1384613)) (node (lf 14430150867) (lf 8781587009179482718228) (lf 14430150867) (lf 14430150867)) (lf 2089207) (lf 107212585173016))))) (node (node (node (node (node (lf 548869) (lf 86871888715806) (lf 548869) (lf 548869)) (node (lf 483363) (lf 9529876494) (lf 483363) (lf 483363)) (node (lf 1744981) (lf 140747421515796) (lf 1744981) (lf 1744981)) (lf 1693419988264583224)) (node (node (lf 1216014783430647814) (lf 1008913530995081268) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1466535) (lf 9395339272) (lf 1466535) (lf 1466535)) (node (lf 9298167940976408625308) (lf 8781532974780047196196) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304358756543)) (node (node (lf 50029859659795) (lf 138547794247792) (lf 50029859659795) (lf 50029859659795)) (node (lf 1135012671898681500) (lf 1071971067906097160) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845)) (lf 3195157)) (node (node (lf 53330676293663) (lf 7084387492795500675124) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436383241) (lf 8191345237617185357836) (lf 5436383241) (lf 5436383241)) (lf 110621361578709332567834702) (lf 3424599))) (node (node (node (lf 1204363) (lf 126456924700774) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 16577200160) (lf 11745419407) (lf 11745419407)) (node (lf 1098995421161226388) (lf 8191246166121964421146) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114816747)) (node (node (lf 10403094675) (lf 1135014320964337722) (lf 10403094675) (lf 10403094675)) (node (lf 3825541145) (lf 891794094777597960) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 107764756545596) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023743073)) (node (node (lf 103914386186389) (lf 9371657641756916432920) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325179) (lf 78074720927756) (lf 17114325179) (lf 17114325179)) (node (lf 16711999717) (lf 140753461313646) (lf 16711999717) (lf 16711999717)) (lf 3408169)) (node (node (lf 12953329821) (lf 1144019866925006912) (lf 12953329821) (lf 12953329821)) (node (lf 1695883) (lf 7231970431693979353102) (lf 1695883) (lf 1695883)) (lf 1007733) (lf 3359079))) (node (node (node (lf 4630683653) (lf 107212987826206) (lf 4630683653) (lf 4630683653)) (node (lf 1482931) (lf 16577495108) (lf 1482931) (lf 1482931)) (node (lf 6376104027) (lf 7674728328156437577760) (lf 6376104027) (lf 6376104027)) (lf 141304224768237)) (node (node (lf 7822122132367603810436) (lf 1008922877850550356) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105016045559963) (lf 1062937480237678600) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212065) (lf 8191246189211708604484) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969569)) (node (node (lf 8117414157133615890572) (lf 837761900137103400) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 8707583855704349605900) (lf 12953559201) (lf 12953559201)) (lf 16040960235) (lf 3391803)) (node (node (lf 6778429477) (lf 1144052852273938544) (lf 6778429477) (lf 6778429477)) (node (lf 15906480269) (lf 120955809267726) (lf 15906480269) (lf 15906480269)) (lf 1859763) (lf 3473785))) (node (node (node (lf 11208351879) (lf 1135014319756378152) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759956) (lf 15838576691) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725718605909) (lf 130852622024736) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513900345131228)) (node (node (lf 7895918115861830975622) (lf 123158389456992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389140541) (lf 891820483057057800) (lf 8389140541) (lf 8389140541)) (node (lf 1876069) (lf 8781641078763290329156) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 87421577519247) (lf 1117015863360159840) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953940565910645915652) (lf 8117450174931155845132) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1135037413930598604) (lf 3457353)) (node (node (lf 11745419399) (lf 120958292295688) (lf 11745419399) (lf 11745419399)) (node (lf 16040714439) (lf 107762072190996) (lf 16040714439) (lf 16040714439)) (lf 16980549861) (lf 85772108652568)))) (node (node (node (node (lf 286739) (lf 107214464581684) (lf 286739) (lf 286739)) (node (lf 303117) (lf 12013699092) (lf 303117) (lf 303117)) (node (lf 12544308438262509879364) (lf 7674584209669826576410) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 17249018041)) (node (node (lf 1171597) (lf 1116999922052169780) (lf 1171597) (lf 1171597)) (node (lf 2023615) (lf 1071933684510195720) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 114360215797796) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099734106302)) (node (node (lf 1270064576834289691) (lf 1135043454868357240) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4362592287) (lf 15972810760) (lf 4362592287) (lf 4362592287)) (node (lf 134705543946405) (lf 9445723872015111913552) (lf 134705543946405) (lf 134705543946405)) (lf 3375385)) (node (node (lf 1297089473536073758) (lf 1008905280094470196) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 876623) (lf 7674512145478718750734) (lf 876623) (lf 876623)) (lf 140203773452463) (lf 3244381))) (node (node (node (lf 1597587) (lf 136349911965816) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 12013830180) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672278) (lf 8707800036183045177370) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16846119099)) (node (node (lf 7748434236364146507923) (lf 1008911878976176192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622745) (lf 846761396367736840) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329693) (lf 9445615774628938547260) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 121508719730843) (lf 8486457120597125791768) (lf 121508719730843) (lf 121508719730843)) (node (lf 1581121) (lf 7674512144379207122956) (lf 1581121) (lf 1581121)) (lf 16644882660) (lf 3195179)) (node (node (lf 15100813465) (lf 1008922872280514644) (lf 15100813465) (lf 15100813465)) (node (lf 1794187) (lf 7674728318260832927758) (lf 1794187) (lf 1794187)) (lf 111830139851395718072385586) (lf 3309935))) (node (node (node (lf 13221601413) (lf 1144001176099864606) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 1062957276212330564) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 8707745996286051516448) (lf 6376087579) (lf 6376087579)) (lf 139105067180221)) (node (node (lf 7822230220957885309060) (lf 1117009268907638868) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1126004373065261234) (lf 882795691481792520) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 141302345474209) (lf 114362363281476) (lf 141302345474209) (lf 141302345474209)) (lf 141304224751809)) (node (node (lf 18144022421519) (lf 98966516400180) (lf 18144022421519) (lf 18144022421519)) (node (lf 9445602264933595545760) (lf 7305649320498383061004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16846282987) (lf 3408193)) (node (node (lf 810740302977712260) (lf 98417296834568) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7449747535) (lf 140747018862606) (lf 7449747535) (lf 7449747535)) (lf 8121131109) (lf 3391869))) (node (node (node (lf 2751668233) (lf 878307492130979886) (lf 2751668233) (lf 2751668233)) (node (lf 516153) (lf 15973376110) (lf 516153) (lf 516153)) (node (lf 1567320846489067610) (lf 8781650066171335786528) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9335178535360133824700)) (node (node (lf 31338296188937) (lf 1144037459983581280) (lf 31338296188937) (lf 31338296188937)) (node (lf 103916399665309) (lf 1062957271447273480) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604257418382426148) (lf 8117504250012521594950) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195149)) (node (node (lf 122608365592731) (lf 139648446742640) (lf 122608365592731) (lf 122608365592731)) (node (lf 1026937276495052932) (lf 7674737324360576057356) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1135037413930598604) (lf 3342667)) (node (node (lf 1333096278779019300) (lf 130849870561288) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 16040714383) (lf 8781532965983954173972) (lf 16040714383) (lf 16040714383)) (lf 16443547829) (lf 864774700667502616)))) (node (node (node (node (lf 1138821) (lf 107215269888064) (lf 1138821) (lf 1138821)) (node (lf 892941) (lf 1112518860265586708) (lf 892941) (lf 892941)) (node (lf 117112149942421) (lf 103364428267546) (lf 117112149942421) (lf 117112149942421)) (lf 8389615675)) (node (node (lf 14027071629) (lf 878307492936286266) (lf 14027071629) (lf 14027071629)) (node (lf 1515577) (lf 9529573384) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424395685918) (lf 8781587017975575740452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 2105473)) (node (node (lf 8043492070650799079562) (lf 1144052853146370172) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341871) (lf 1071977664975962120) (lf 8523341871) (lf 8523341871)) (node (lf 16040911075) (lf 129757136912476) (lf 16040911075) (lf 16040911075)) (lf 3195163)) (node (node (lf 10805829785) (lf 954868681635692608) (lf 10805829785) (lf 10805829785)) (node (lf 1695949) (lf 7674539167076483022862) (lf 1695949) (lf 1695949)) (lf 1144045712696787118) (lf 3162463))) (node (node (node (lf 872488965) (lf 139648446849150) (lf 872488965) (lf 872488965)) (node (lf 1433769) (lf 12617932860) (lf 1433769) (lf 1433769)) (node (lf 118211661586583) (lf 129752707727386) (lf 118211661586583) (lf 118211661586583)) (lf 70926889492573)) (node (node (lf 10182981044251920580612) (lf 1035935129564659776) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 999883785980035080) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329633) (lf 120958896275516) (lf 70925010329633) (lf 70925010329633)) (lf 70926889394241)) (node (node (lf 103914386137229) (lf 9371909843336049639448) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568160) (lf 84671790792716) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16644866216) (lf 3424565)) (node (node (lf 11208532131) (lf 1117015860944175200) (lf 11208532131) (lf 11208532131)) (node (lf 14832771277) (lf 8781532962685419290638) (lf 14832771277) (lf 14832771277)) (lf 2007251) (lf 3391859))) (node (node (node (lf 882795696851353733) (lf 878307491728326696) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 93091568007182266614972436) (lf 13289021510) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853147) (lf 108862389141536) (lf 14832853147) (lf 14832853147)) (lf 141304224719037)) (node (node (lf 10268893331) (lf 117660831318102) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026805) (lf 999889283538255880) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564941984) (lf 8781587035567761784900) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1157564759124410560)) (node (node (lf 52228882915343) (lf 1144016570403504186) (lf 52228882915343) (lf 52228882915343)) (node (lf 680003) (lf 7231970430594467725324) (lf 680003) (lf 680003)) (lf 8389501035) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 108863664209928) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302181903) (lf 7231844334202947633172) (lf 5302181903) (lf 5302181903)) (lf 8389566549) (lf 3359103))) (node (node (node (lf 1269899) (lf 1035935128356700206) (lf 1269899) (lf 1269899)) (node (lf 516119) (lf 639588113840177160) (lf 516119) (lf 516119)) (node (lf 123709890928797) (lf 103365099356196) (lf 123709890928797) (lf 123709890928797)) (lf 70927023726655)) (node (node (lf 101715631349909) (lf 1117018065000661092) (lf 101715631349909) (lf 101715631349909)) (node (lf 139101174472885) (lf 990900775847247880) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681093) (lf 129755660517446) (lf 130307497681093) (lf 130307497681093)) (lf 3326221)) (node (node (lf 8191075032088930599054) (lf 1008893185466564638) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 98531217821735768159698950) (lf 8117504218126684389388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826572574827) (lf 3260753)) (node (node (lf 11342766245) (lf 12013633548) (lf 11342766245) (lf 11342766245)) (node (lf 15101206733) (lf 114359142055956) (lf 15101206733) (lf 15101206733)) (lf 974951) (lf 1008913529116033048)))) (node (node (node (node (lf 1138823) (lf 123155772080195) (lf 1138823) (lf 1138823)) (node (lf 7315365901) (lf 16577151002) (lf 7315365901) (lf 7315365901)) (node (lf 134704470204565) (lf 8191237158922709663770) (lf 134704470204565) (lf 134704470204565)) (lf 17114833147)) (node (node (lf 1204243) (lf 102263910432826) (lf 1204243) (lf 1204243)) (node (lf 8120639541) (lf 1071934784021839880) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 130852890460196) (lf 140202699612375) (lf 140202699612375)) (lf 70927023841345)) (node (node (lf 88521223397525) (lf 1008892088639291416) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575583) (lf 1153043558988234760) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 130856782774366) (lf 15503777959) (lf 15503777959)) (lf 3211553)) (node (node (lf 15100813471) (lf 9298167925027583557696) (lf 15100813471) (lf 15100813471)) (node (lf 1679499) (lf 87970459942926) (lf 1679499) (lf 1679499)) (lf 70926084202577) (lf 3342687))) (node (node (node (lf 1409392645) (lf 1008893187278503966) (lf 1409392645) (lf 1409392645)) (node (lf 434227) (lf 1112497972765573188) (lf 434227) (lf 434227)) (node (lf 1108003719927611542) (lf 90170691190816) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68726792364093)) (node (node (lf 99516339658901) (lf 1116999922857476160) (lf 99516339658901) (lf 99516339658901)) (node (lf 9150449853405299277976) (lf 882793492458504200) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010214945) (lf 140750105870396) (lf 70925010214945) (lf 70925010214945)) (lf 70926084087873)) (node (node (lf 6936696433977169445004) (lf 837756402578964510) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664571351072) (lf 7231844329804901122060) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 893035) (lf 3359031)) (node (node (lf 29139809902627) (lf 9372063005305799114848) (lf 29139809902627) (lf 29139809902627)) (node (lf 15906480325) (lf 114358739402766) (lf 15906480325) (lf 15906480325)) (lf 2056419) (lf 3375481))) (node (node (node (lf 1543626759) (lf 1026927928699289640) (lf 1543626759) (lf 1543626759)) (node (lf 103915996881045) (lf 16577593424) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569883) (lf 9445669802431304302624) (lf 14698569883) (lf 14698569883)) (lf 139104664527069)) (node (node (lf 10671546515) (lf 1144031966183538774) (lf 10671546515) (lf 10671546515)) (node (lf 68723570860085) (lf 12616957960) (lf 68723570860085) (lf 68723570860085)) (node (lf 6913040483) (lf 130855037943876) (lf 6913040483) (lf 6913040483)) (lf 3162371)) (node (node (lf 122606352326811) (lf 1144019868938387520) (lf 122606352326811) (lf 122606352326811)) (node (lf 1728707) (lf 8781496932788888633356) (lf 1728707) (lf 1728707)) (lf 8389501029) (lf 3260741)) (node (node (lf 6912548903) (lf 417800) (lf 6912548903) (lf 6912548903)) (node (lf 14027448519) (lf 7231970434992514236436) (lf 14027448519) (lf 14027448519)) (lf 16980582645) (lf 3506559))) (node (node (node (lf 1171471) (lf 1135014320159031342) (lf 1171471) (lf 1171471)) (node (lf 1515687) (lf 846753699786227720) (lf 1515687) (lf 1515687)) (node (lf 8265136760400524181660) (lf 7674728330355460833316) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304358985951)) (node (node (lf 101165338640532) (lf 1135033563021803622) (lf 101165338640532) (lf 101165338640532)) (node (lf 1135012671898730676) (lf 13959299080) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 15906676933) (lf 8781650087062056714310) (lf 15906676933) (lf 15906676933)) (lf 3260687)) (node (node (lf 8191210140077751713934) (lf 1008898683024703528) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486466157489704943750) (lf 122055186694156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826572574799) (lf 3490133)) (node (node (lf 12416524453) (lf 1112511163147206668) (lf 12416524453) (lf 12416524453)) (node (lf 14698586323) (lf 120956211920916) (lf 14698586323) (lf 14698586323)) (lf 2023655) (lf 1116999920173121560))))) (node (node (node (node (node (lf 155655) (lf 92369446854696) (lf 155655) (lf 155655)) (node (lf 876603) (lf 12013649934) (lf 876603) (lf 876603)) (node (lf 51132995625029) (lf 8191345242015231868948) (lf 51132995625029) (lf 51132995625029)) (lf 1693423836756623416)) (node (node (lf 1216014783430770703) (lf 1026927929504596020) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466519) (lf 990868890009567240) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 9445615761434799013924) (lf 1826911) (lf 1826911)) (lf 140204578824415)) (node (node (lf 50031738740763) (lf 138551552344176) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 14764703752) (lf 1564735) (lf 1564735)) (node (lf 134706081079493) (lf 140751448047696) (lf 134706081079493) (lf 134706081079493)) (lf 3227925)) (node (node (lf 53330676293657) (lf 9297996781644673400884) (lf 53330676293657) (lf 53330676293657)) (node (lf 180325276237832) (lf 8707854071681992327180) (lf 180325276237832) (lf 180325276237832)) (lf 110620845065368920025317422) (lf 3490135))) (node (node (node (lf 1335435) (lf 10470121584) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 882803944261713956) (lf 16040452263) (lf 16040452263)) (node (lf 9003002017000365523092) (lf 114359544709146) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816731)) (node (node (lf 14161191059) (lf 1144021520219095098) (lf 14161191059) (lf 14161191059)) (node (lf 8120639529) (lf 9932275720) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 8117450201319434911804) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023743041)) (node (node (lf 121506572230805) (lf 810731503327019032) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819226783) (lf 8190993956846249820172) (lf 12819226783) (lf 12819226783)) (node (lf 15504023721) (lf 9445732885811436437596) (lf 15504023721) (lf 15504023721)) (lf 3424553)) (node (node (lf 15100813469) (lf 9298276011418640646208) (lf 15100813469) (lf 15100813469)) (node (lf 1794243) (lf 103363622961166) (lf 1794243) (lf 1794243)) (lf 958547) (lf 3195245))) (node (node (node (lf 4630814725) (lf 1116999920575774750) (lf 4630814725) (lf 4630814725)) (node (lf 1532083) (lf 990899682174271556) (lf 1532083) (lf 1532083)) (node (lf 6241869907) (lf 107762877497376) (lf 6241869907) (lf 6241869907)) (lf 141304224768221)) (node (node (lf 7822230220957885309074) (lf 1026937276360065108) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 138001528627387) (lf 1071944679626637320) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490641) (lf 8707755023276515573828) (lf 141302345490641) (lf 141302345490641)) (lf 141304358969537)) (node (node (lf 1302559) (lf 1008901984512376878) (lf 1302559) (lf 1302559)) (node (lf 17248559293) (lf 8781370831999322030092) (lf 17248559293) (lf 17248559293)) (lf 15906726115) (lf 3440955)) (node (node (lf 125906229436579) (lf 9372081032898448162936) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898083468) (lf 122055320911886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1728691) (lf 3539321))) (node (node (node (lf 13355835527) (lf 1144021519011135528) (lf 13355835527) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 15839158380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 68725987057749) (lf 140748226822176) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131196)) (node (node (lf 1253401) (lf 1117015862219309152) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 936856480001851400) (lf 8389107765) (lf 8389107765)) (node (lf 59930162520133) (lf 8781650085962545086532) (lf 59930162520133) (lf 59930162520133)) (lf 3383707)) (node (node (lf 122606218076311) (lf 1144037461124431968) (lf 122606218076311) (lf 122606218076311)) (node (lf 1026937276964839618) (lf 8191237151226128269324) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 138554371817700) (lf 3162443)) (node (node (lf 15503581351) (lf 122057803939848) (lf 15503581351) (lf 15503581351)) (node (lf 13893165199) (lf 8117450179329202356244) (lf 13893165199) (lf 13893165199)) (lf 16980549845) (lf 107212853936152)))) (node (node (node (node (lf 548883) (lf 102265051504698) (lf 548883) (lf 548883)) (node (lf 892965) (lf 990890334245060628) (lf 892965) (lf 892965)) (node (lf 12544308434414017740820) (lf 90170288537626) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1153058410315284664)) (node (node (lf 1319055) (lf 1135014320561684532) (lf 1319055) (lf 1319055)) (node (lf 1368215) (lf 720654007852449800) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664186958) (lf 8117504231320823922724) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881521099733975230)) (node (node (lf 1270064576834265106) (lf 1135043458626453624) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523358271) (lf 17180917768) (lf 8523358271) (lf 8523358271)) (node (lf 9003074083391570215076) (lf 8781650092559614853200) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424537)) (node (node (lf 1297089473536073752) (lf 9298023806540972556346) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 745539) (lf 81373390077966) (lf 745539) (lf 745539)) (lf 1144045712696983758) (lf 3277149))) (node (node (node (lf 1597603) (lf 136352529350776) (lf 1597603) (lf 1597603)) (node (lf 131403384938639) (lf 990890335318802468) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104419007622332438) (lf 8781587012478017601562) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 9372081034554964132026)) (node (node (lf 1220629) (lf 1008911876090257472) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 882790193923571720) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051105) (lf 108864268189756) (lf 53332690051105) (lf 53332690051105)) (lf 70926889590849)) (node (node (lf 103914654638229) (lf 954846691403137048) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222010401) (lf 81373255860236) (lf 35738222010401) (lf 35738222010401)) (lf 136354878750888) (lf 3309867)) (node (node (lf 15101075617) (lf 1135023662652325972) (lf 15101075617) (lf 15101075617)) (node (lf 1925259) (lf 107761669537806) (lf 1925259) (lf 1925259)) (lf 2023669) (lf 3441009))) (node (node (node (lf 11074183301) (lf 878297596123529256) (lf 11074183301) (lf 11074183301)) (node (lf 33538661720085) (lf 1112519962998456388) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087323) (lf 8781532972581023940640) (lf 14967087323) (lf 14967087323)) (lf 139105067049149)) (node (node (lf 2080579607) (lf 1135023667417153620) (lf 2080579607) (lf 2080579607)) (node (lf 1126003273486450842) (lf 936838887815544840) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345375905) (lf 8117504248913009967172) (lf 141302345375905) (lf 141302345375905)) (lf 141304224555201)) (node (node (lf 52229017165847) (lf 864793393506025530) (lf 52229017165847) (lf 52229017165847)) (node (lf 1597507) (lf 90169349013516) (lf 1597507) (lf 1597507)) (lf 1126030764565946594) (lf 3440961)) (node (node (lf 1026919682362613922) (lf 103358119960584) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5436465167) (lf 8781650056275731136526) (lf 5436465167) (lf 5436465167)) (lf 8121131093) (lf 3416479))) (node (node (node (lf 9740061028098481635332) (lf 954870335063883822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 516147) (lf 17181335680) (lf 516147) (lf 516147)) (node (lf 1567320846287716436) (lf 9445732852826087604256) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 9445872510601273245884)) (node (node (lf 10330428896601853558792) (lf 1144037459110920259) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139100906021045) (lf 1071964470836232200) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906676963) (lf 8707800060372300988486) (lf 15906676963) (lf 15906676963)) (lf 3244301)) (node (node (lf 122606218043535) (lf 1144050655263965304) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670172895966150788) (lf 108861046964236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 138554371768524) (lf 3178833)) (node (node (lf 1333096278779019272) (lf 882803942651101196) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1712209) (lf 9445615752638705991700) (lf 1712209) (lf 1712209)) (lf 16443416757) (lf 878307490654584856)))) (node (node (node (node (lf 1204357) (lf 116558702665812) (lf 1204357) (lf 1204357)) (node (lf 4093943821) (lf 882803943590625306) (lf 4093943821) (lf 4093943821)) (node (lf 134705007206597) (lf 7305793443383040573466) (lf 134705007206597) (lf 134705007206597)) (lf 8523833435)) (node (node (lf 1712269) (lf 954870335869190202) (lf 1712269) (lf 1712269)) (node (lf 4362543157) (lf 990869989521211400) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 120957285662756) (lf 140202833862871) (lf 140202833862871)) (lf 70927023841401)) (node (node (lf 8043618172539944263818) (lf 1144052856904466556) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8523341855) (lf 1153042459476590600) (lf 8523341855) (lf 8523341855)) (node (lf 15504007367) (lf 130856648556636) (lf 15504007367) (lf 15504007367)) (lf 3277083)) (node (node (lf 106113677910169) (lf 8412724209487914467392) (lf 106113677910169) (lf 106113677910169)) (node (lf 1679555) (lf 84671925010446) (lf 1679555) (lf 1679555)) (lf 1144045712428351662) (lf 3211615))) (node (node (node (lf 1409359877) (lf 139651064234110) (lf 1409359877) (lf 1409359877)) (node (lf 1581231) (lf 16577429564) (lf 1581231) (lf 1581231)) (node (lf 122609976533143) (lf 130852219371546) (lf 122609976533143) (lf 122609976533143)) (lf 70926889492541)) (node (node (lf 10182981059645284720658) (lf 105562445316160) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 12416524441) (lf 1062934181702746120) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313297) (lf 122058407919676) (lf 70925010313297) (lf 70925010313297)) (lf 70926621089889)) (node (node (lf 121506572181645) (lf 1008889886931681304) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 8191048000041778364428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1925227) (lf 3473717)) (node (node (lf 15235063971) (lf 1135030259722092640) (lf 15235063971) (lf 15235063971)) (node (lf 15906513101) (lf 9445615749340171108366) (lf 15906513101) (lf 15906513101)) (lf 2007219) (lf 3424627))) (node (node (node (lf 1105927) (lf 954870334661230632) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 1112511167039520838) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070931) (lf 114359947362336) (lf 14967070931) (lf 14967070931)) (lf 141304224653533)) (node (node (lf 10671562903) (lf 1135024763170685014) (lf 10671562903) (lf 10671562903)) (node (lf 4362575931) (lf 1062939679260966920) (lf 4362575931) (lf 4362575931)) (node (lf 9445746397716005126304) (lf 120959433146436) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1157564759124213952)) (node (node (lf 52228882882575) (lf 1008911880117026880) (lf 52228882882575) (lf 52228882882575)) (node (lf 811075) (lf 7305757406889440149516) (lf 811075) (lf 811075)) (lf 68727060930661) (lf 3178821)) (node (node (lf 1026919682362613892) (lf 108859637678088) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7449862223) (lf 87970862596116) (lf 7449862223) (lf 7449862223)) (lf 8389566517) (lf 3383707))) (node (node (node (lf 1155085) (lf 107214061568046) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123072213014) (lf 666609712007053320) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 8707709969688055742500) (lf 139103322218653) (lf 139103322218653)) (lf 115457138711704186634747966)) (node (node (lf 828750302635278484) (lf 1135032463510175844) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 139101174472861) (lf 999907975236206600) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681061) (lf 130855172161606) (lf 130307497681061) (lf 130307497681061)) (lf 3162383)) (node (node (lf 8191210140627843104918) (lf 9371954882630858309662) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442498) (lf 8191291194421656813580) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 62129856929839) (lf 3293521)) (node (node (lf 1384615) (lf 9396215820) (lf 1384615) (lf 1384615)) (node (lf 123159329751244) (lf 8117504222524730900500) (lf 123159329751244) (lf 123159329751244)) (lf 974935) (lf 83572212760600)))) (node (node (node (node (lf 1204359) (lf 123158389817440) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 990890334647713818) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364932) (lf 8707745992987516633114) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16980599019)) (node (node (lf 1812111379) (lf 107214866874426) (lf 1812111379) (lf 1812111379)) (node (lf 4362543145) (lf 738671705165299720) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 140748495257636) (lf 140202699579551) (lf 140202699579551)) (lf 70927023808625)) (node (node (lf 103914654638235) (lf 85772108431384) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114341567) (lf 1071986461069115400) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 140752387571806) (lf 131407143526599) (lf 131407143526599)) (lf 3277089)) (node (node (lf 10805813401) (lf 9371954901322555981888) (lf 10805813401) (lf 10805813401)) (node (lf 1695939) (lf 7231862345302922264590) (lf 1695939) (lf 1695939)) (lf 70926084186193) (lf 3490145))) (node (node (node (lf 2483134469) (lf 1008913529518686238) (lf 2483134469) (lf 2483134469)) (node (lf 483379) (lf 936856486645727300) (lf 483379) (lf 483379)) (node (lf 1108007568553853078) (lf 8707601881097975398432) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672658419772)) (node (node (lf 117110136316053) (lf 1135012668542779456) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 10737680392) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 7674737355146901635140) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 141304359002361)) (node (node (lf 8117288054694580748428) (lf 1026907586928869406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575613) (lf 7305631306099873546252) (lf 12953575613) (lf 12953575613)) (lf 7449960547) (lf 3408183)) (node (node (lf 3557105701) (lf 9372081019704308629600) (lf 3557105701) (lf 3557105701)) (node (lf 13758931085) (lf 8117504219226196017166) (lf 13758931085) (lf 13758931085)) (lf 2056403) (lf 3408249))) (node (node (node (lf 2617368583) (lf 92368305782824) (lf 2617368583) (lf 2617368583)) (node (lf 134702859460773) (lf 1112519963803762768) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846119067) (lf 120957017227296) (lf 16846119067) (lf 16846119067)) (lf 139104664527037)) (node (node (lf 14429642899) (lf 1026943873429831776) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 990895278289027080) (lf 8389107771) (lf 8389107771)) (node (lf 15504023779) (lf 140750642741316) (lf 15504023779) (lf 15504023779)) (lf 3195139)) (node (node (lf 122606352326807) (lf 1008922875233304660) (lf 122606352326807) (lf 122606352326807)) (node (lf 1859779) (lf 7305793435686459179020) (lf 1859779) (lf 1859779)) (lf 13429788193594314408036) (lf 3293509)) (node (node (lf 6912598055) (lf 1466376) (lf 6912598055) (lf 6912598055)) (node (lf 14966989007) (lf 103364025614356) (lf 14966989007) (lf 14966989007)) (lf 16712114405) (lf 3539327))) (node (node (node (lf 43432789794823) (lf 878304193998700596) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515671) (lf 882782497342062600) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344028) (lf 107763145932836) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358985919)) (node (node (lf 101165808427158) (lf 1144040762276560998) (lf 101165808427158) (lf 101165808427158)) (node (lf 9298023808194401697948) (lf 990906273405468680) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906676901) (lf 120960238452816) (lf 15906676901) (lf 15906676901)) (lf 3293455)) (node (node (lf 1318945) (lf 9371954888128416448552) (lf 1318945) (lf 1318945)) (node (lf 5436399685) (lf 129751768203276) (lf 5436399685) (lf 5436399685)) (lf 69826572574767) (lf 3539285)) (node (node (lf 1515689) (lf 1112519959240359948) (lf 1515689) (lf 1515689)) (node (lf 14698602707) (lf 122055723565076) (lf 14698602707) (lf 14698602707)) (lf 2023639) (lf 1134990678310223896))))))
set_option maxRecDepth 524288 in
private def p23764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd74201407b80e201ea1b4c35906d11a462fd8690815b092c0564265848a0992697c5fd1a5d148e2fe85229a5b1764696437986b60de2271c35f09c50d9e1ac836686df0d641b7436d86b20db20dcc249037134ae1f28d4a909b17fc69544398bfe10e2220c5ff088110ee2ff843a887f17fc21f47ab861a2132214c35908511e663d587989c7b0f941d84e1188a638423d6c22503d11e6e3cd87ac9c7713c428085c89c730eec1b5c35906d538de33985889c6b06f40594e338ee21bb403c4e318c7a11b20ebc1fd0525073e0eb8019039d38be0b282929c2311442e44d879c22163a38ac7cb0e291e2e6c3878a9c5b14d429984df0a4538ae30486da8ddb1f2c3764cad86ba0ec2653c35900a60daa3c7cca70c6a32b23aec78f0f561d72714c6270d1d389e25d846c9c4b1724708835f0761388e1fd85c89c4318341494e1f8c1a1b523dac7b50b59387601081d09c3711ac70cce010ee11c163e58704832f035c0cb4e178de21c7c0c747078f761c1a70ac09f021d1c4e38987c90ead1e163e18784859b091c1664e138e261f2438d4dd9889e3762390c7490e4110f62ff843c9c2315342a585c89c1f09641494655813e02ca264c4c90ca9383634085949c17188c1664e0986be1722703c4ad08d9381620c80c49c070e2c6e34de586b2379237ac7490de91c7e3d5871e9c031f2c3c54dff9aae11b26fec359077e0134282836a9bf701d4052866e9bf317fc2fd84a69bef17fc2fd84a09beb0e6c1ca8df38a32164a6f8c08f18bd370e6f1809f1b851c5e3d587168cab1a0425246498c9219542e44def849609240184ded9a2612e46304deb800e042a6f4c51906f5379e0128017078a01ea6f2c051077610641b44de3807a01e23d4c79b0f5137861df807a9bbf014c1b642b7856e03fa6eec0df08751cf62fd83250e791a3e2fd868e9b47091405e82ad04c90b2e03a8247059522ee6d188bb121a1acc4804ddb83b61c426ecc4c509011db63b683929baf1bd43a4877885970c8c165460f8bf2183a374c7bb0dd1375616f880e9b4b2024100880e8fab36943ea47a78f961e9a6a8c5f91aa135ee6bd82529b770aec6a84db980ea01cc18e80e302e5365e6cb88ad1b721fca6cbcd971b761fb26cbc1871b2d374e0148027002a00741d280db01a9374634b86ab1211244648886991201373e285856c858708fc1614dcd80ea01cc13f827b02e52136184830f10721cec4264dcb8e961f5e3eb87d49b9311340aa810a9b8f027c08547598f961d626e2c6630901370e0858dc19a861baa21ec3fb087936fe37a87490ec11f4e3ca87c90edd1d4e3a987550fa51cd63e187349b7b02c41294dbb830a1fa26dcc181030e20f26b3c07505de359a6dbc1c90ad136d6416869f106936ce14580f69b6313bc2e44daf81a60fe42174dad82f2094a473c90112221a944734d9f8b7e19a26b9c3290b2523866b988e112021aec45b4d739ae6367c35b88ac9b3f1ae435d88e091db23b435b86a112111e062f885cf1a7a18146d287809a9f09dc6a787228e770c946cf46e58dca1cea129c23d04a536ae2fd861d0d1536a640986b9104d35de23b81a91aed369e12282f5055217a41324d7780ea01c46bb4da58fae1ef26d1cda30d5e1aac45b4da3920a1ae445f4d93854e17c46c947298f661ca26d0c07500e6126c0ba4d9f80ea091c31482d091af20c4355882682fb034406788d702fa21226cec74f0f831f0c3e04d9b85c236326ccc5e50cd123b6470869f11d9365e0c1883a84d309141344d7f80ea091c6bf4d958c3a199a6c9c1ef0c0a364639487b30f89363e12282a904c9363615385f1047a17440df860504a205e639987be82eb05d414581789b17062c6c4c6ed1b0f1f2c38e4d858b7a19920bec32b02f9360e2f4861d0cd1360637287528e1f1f0c3874d7f86320b2a0bec07500e6038c0be470d9ada1c326bec3ad073a04cc23e4d7b8e9a1cce3e787328e7b18a434746e78dce1cf413b4d798e9e1c9e3e187268f4b1f5c3d24335866a1c3c3e1874e8f631ecc3d84d7785ee0502388c2a503de03c439487b30e2135d62f682669ae722ec35e88e69ae30734287417d893e05f26b7c2470bf618a42e44263848a098a133c24504cd35b63eb87809ad7187434640fd81b603f20f4c1b503d11c263d587089ad30fec212466f88aa0452130c24504c119ae33785b10cd5359e1238623059d359612382ca9ac70c2c19d82771a9e1d2a080c5b10b7e108a07cc10104fe03e26b0c99f13721ae44de49c19342270434e89c29a6f1b2418f868e82c703fc0b18292832f0acc0cb80fe86930d241a082928eb71eec3ad44318bee10c2214c04d1a6d0dee1ad837a884310842da84289abf16c42df841e9abb036c07f40d581ae035425183ad0061356e154834c9ab31bc46abc7ab0f1d1cbe11080848dc71b8c3974d558a8a0ec2396c7cb0e5934fe69f872c9aa7116c1d84d518bba183a6a7c7d70e7935361c08cf89a9700bc010851906f53526075818a9a8f01840424d458dd61bde3e486f69a871f243894d418e2a34fe3e586f88f3f1e843cf4d3d87f210b269dc3e90b2d34e61f6808a9a6f0efc1b54d35861a061419d4d33856606ac07f4d318bf61634697c1e70a4534b614b823d038a0b841284d2b81b610ea0fbc1ff03ee0a4a694c29705aa0cda300c5f10c01) (q (ReplayFast.packedGroup 6 0x112c0854f619bc63d7e6ac846a9ebb112c2364485888a0f2c3a1447f88fe0e642424f5b8952062a7a9c6ed0dee3d4c03c4dff9bfe0e4a7acc67309253d5e2258dc69eab1c643c94dd79bae0fca7a9c00101053d4602080789d5b03ac04f80b50e061bdc6a18eac9e9f004c7a6c12b00f53c6e2258f1a9e971a44345827b0adf16c430745678ace0e6c2b74f4986fe0e0457e4d9380da364a69bc4971a6d078e0188def03c60a4a7a3c5cf0c061f1c6c08d348c43187c31083b09e8b0aec07f4f43832a02240bd4f41862a19da79fc35907760ec26dec5d505420b8c6de4f3d989218d46264da385f2368a79dc5450ad53ce630e868e9e6f0edc1fb4e07888a381a79ac155089a3be40414f33889e0fa41d84f0980a63c22798c3ed0b2534ee3408d3a9e5f19cc4dc4ee986561a4a772cd451dd11cde29b86310ad51ca639487368ed73b946d744ed83da1dac2764f2d875615a23b5c76b0e493cae1d5847c9e53012409b807a9e47013427e8f229e4f116c792c1231b5d3c8e03d836f08f215ba790c45502313c7e0498c429e3b112c2354f1b8726355c2344e7389fe39ca78cc5f90a5d3a1e2b785690c3e3a1a78bc6e10ddd3c562a48547082e10442e44f139a8a397a788c54501c13c3e0478ba69e1b1c043bc4e47813e391a785c14901052f661068bd89e13142c71c4f078eaa046a782c44b0e853c0e26184809e030f640a980869dff14741494efd88b605ea77dc5450b293be6380876c9def39640874ef589be1722779c45908ae13d2778c06107aa020a777c1191d3a0452776c635097611c2775c29d0c053ba61108d469dcf027c71a43258c520c943464ee586460462771c7950c7d3b861fd84229dbf04042a74edd82a612bc75a44f589ea141c2e44edb9c02394a76ccd5707253b5e7298ea70e021e4a756c0591d593b560a480f49da714140e94e4786a601840a480111c8d10fe071843e9da31bb46f14ecf87ae1d02385c70b0f253b361b188b29d97104c7444ec9811605be0b781710525394e2578e529d8f049c762c0a502313b0e1d881190c560b32053c0a70866100a760c1c7006138d60a5844d02151b7671a86dc9d7f018c03282929d370ef474d4e2f82d238ba75ece8907613aee22581490216384e709818a9d73112c0a48e4902153ade01081d29d230d6c7484eb59d4e3ace0c58eb18e3e1bf2757c06b05253a9e1ec8ea69d5b0524755ce0301053aa604f80b49d4f054c0414ea580c20f540a48ea381063a866a280789d3f0f0432e841b0905354e2a280751aa53a7619187549d37142c72a44198a16106274cc4fd08513a5e28c85309d2b0f14749c04b00f53a462a28e3c9b7f36fc706470980f21c243784e8f8cae354273dc5e31cf53a361ec8155010d3a2e26684809d131524743c5470b913a1604f8dc89d0738442e4854907613a063a18796819b0ef40664d298a8a34a2738c3d91ce139f673e85c89cff06dc73ec51709c539ee157860e9cf300ac0e840cd8a16329a063c0cd002e031a73bc45d0b9139d61e08565195b19743258e11195a1722739c1fb009e074401580c49ce305540414e6f881602d2736c6510b9139ae1e086570ac939a61ff849d0875399e31885649ccb014c285836e9cc71b6c36c861d0d25398619286290d2536c627d8db09cbf0f6c11087ce9cbb0e541d185689cb70fec21d4e598e2e0e4a72bc4e50ad139562a285689ca7111423547618ec2394637a80789c9f13fc2b44e4d8bce19a2070c3bd09fa15a206ec0dd01c200c2725c6f70105392638b86fd0105391e37c80829c8b14641bb4d5387d2354a398c7310ed924460db89109c87149436d4e41888a1db271fc3e700ce087c0454e15836a00c2286c44b021913e627c850d0b91383620583649bd3350c2258de90215382e39f87d89be7350c225810f1bd3003c3a04dd1889638526d7c0a5022934f601a807888330eec028841906dd34a61f28df281eb016404140f381e603d4149491189e6145427147cf80b202123e6c3e700ce022a3e5c4430e851f2625287c38c520c9416647bb82aa37243dcc0070105058e033874881b3035c0b140d581b203523dbc3e91c1913261f484c88f6b374448847b38bee36ba289c5f50a250d961a88364885b17dc21646078bee34f22f8c5f10c0d180e2f886028c0b17c4302442f8bee10ba33cc5f30cf119de2f9867686eb0d4c1ba4251847a094212ac23d04a91e861848d288eab091c705474987ca37a2395c7550e5516b63e185ac8e7f1f0c39f47318e921cc238cc7490e311c2e3a4870a8e031d2438047438f961d0a008c7cb00211e1e3d087868efb1e843be47658f661d923d1c7cf0f691e563e787cc8ed71f3c3d147458f9e1d12370c7bb0dc11d8e3dd87628e831f243a046dd8f921b723b4c7c90f2916b63db85ac8ecf1ee42d643938ed60e4a3a1c76907251d063b3839284ef1d0c13b473f8e8209da36fc73f04ed004636f80108dc31b8400846dd8dba00426f0c07500e605d26a3c3d51a8d36ee2fc8dba9bbf01c46f04ddd880237726b5c5fb1ad5352e1ac8dde9a6f17ec69b466f80ea19ba08bc075022d044e03a8112823301d408c411b80ea046a1bec35b06f90dde1ad83769a7301cc69c408b80e6022a345c5fb0d150b4612382d0859f091c16746938bf61a4a346c5fb0d19045603a81148807) (ReplayFast.packedGroup 6 0x55425f41f18e4e01b410681f0862702640138d350626204c3f681a700da22b457e83f1116d0c4e0bf81a5046e1f944028809019e01b46ed42758f5634d413a81a5046e2014189880884eb1eac13a827302fe1fb403687108f571eac184830f032220d439d880e9aff204c41386b91cf620b2470c6951cf6238269ac1910336204a02ec05d00be1cfa5e6c31d06992f1e03a8073032205d2449c17f1bc2365a3f5c8930fd6060441c4b8f855e099250ec0751f2a32e2233c2af0bc6098a0d6c073075e0e7410a820d1792393c5d141ab85f2068e6d4882c832b3c4c69e410f8bde03046c740bf85d235fa013c10f004d02f61d7839d0cb215aa013ca1d00e22d0403a8b3500e62c940d18b73004e02f405f82ad075a0e741d28817032a06ac0d68805102611f440d815516f612dc5be8467094a3f6c41682a31e8d043e0138a1d017a09141d683a500e6043c1068211171e06540d581ad100a204c40d81051bf2129439d880f0402202411a8329100e209c079829f0d7a076469a874f0e4e07b25e2c20d0422303c12e8c14971f310c12e8c3c943b068c0bf807100e6026a130c809075e01d41d28073172e08842ca8c3683470ab40d180d701fe06540d1c027017a01c4039810f143a098450e8099021e068c01380bd00e603ec40280290982131c5e28bcd178e20c431c8b8e978f009c05e80731ace203c1608b8f974e09741068ba2943b02640388b41021e068c01380bd00e6201401484c1098e317c6338b8f106218e450e4b8f80e22d0401380bd171d068e01380bd017e0eb41ce807108fa068c5a08c5f1036119c5c7cd67101e0b0450ecc4304ba13e61068c3c84c303ec59241a3875a0e7423e83a500e603ec40d8805178a061425d84670052204c5e686c30949043e03a8071166a043c0cfc2111829043e03a8071166a009c12e820d181d04161068211020a09745d38155196d04165d18155193103f61068c96804f03e404c802681f70524402402980522e740a58bc6805305540a48c60804f0ab403a8071004e2cd401480fb04ca2d642d882c1059e067c40740fb8052009c12680e7171e0d1407d80fd033e01c403a8b35075a0e941808195035a1cec40284a502aa2df207ec5e91b46359c6d240fb805209340738b8f00e2009c03a8b35165e027c15683ad074a087c6e48b7d032a06b407e84a2805301c403a8027166a09340738b8f055a0ebc1ce80fb1682035c0a48805027a0be442488430ad6156c5bf4027849a039c5c782ad075e0eb41ce8075074a009c5e98c27007a0f3c03c86eb0dde1bc437686f70e0e1c7c3b880b30176001c0418085028e088461b802901f6302406d8ea71866374c25384a90d02063c1f984db18720cc42cf8c15186a0356331856a8053101403a8a1d17a60ab412283ad073a00a413282610b6a16c42f484f91836102c6188483034611ea014c40500ea2f4c1ce8015005230c42058369183500a60d68d7c804f09340738fdd004e34f45534027849a039c5c78fdd17ea0f3c15686eb0dee009c0878007001e020c042810504061d02013c6eb0f762ffc378871f01ce00a40138015074a03ec5eb80db01aa05247ad410f849a039c7ee86eb021e3f7e10a8c00821f09340738b8f1fba2fd41e787bb17fe350c37b821117be37145fe844b021e081c1008741001602126e2c3ad073a13140998dc4971f01d40388073171e2c945cb8fdd807a027c38480b288cf205c23388309fb71afc6a84fc79f8e12423cec7010f393f6609d8e928cc319842e44fd784ae07f40e64f8587b23e127eac4b907e53f4e0b480a51d853f4619683049f9f06e4018458b80ce1ddc2c5879b072216122c4c58901093f3616085431be53f2e70c846c829b01740a6808299532da41088ca89f93051c196818c9c3b004c70e45898dfe1e6c2c44fc78f3a1c040414fc5889605240864fc38856161428883769bd705240c6871d0e361c5437b808701020e2c6f54fc184ba07327dfc50909ee17227decdd71bc5162e1f387770ede1e6c3b48493091e051c215808b06fa087c288858a9f7712ac7dcc3cb07e53ede1e683cb19cd3cb61cc8f2c82a3054407a4fb5879a166c1f94fb387ee125c7224fb18766329a7d7c4ff078a39527d6c2bf0c620c0a7d5c4af088a38c27d4c3b306cd1d76318855e88d31d74234475f8ebe1ea42af4fa789fe159a7d2c46d1ca21e4a7d1c45b0866100e05584029f430edc7cfc4c707ed3e762f384229f37370403c4f99868608ea303c6590acd034e06986069d5f01a47574951877e0da24a5c95112ae0b544a54f97809a0dba7cac2c1186918166c886049f270c740bb827f06993e466818f8f9f12336a71ec35b1c793e3612789189f17019c1f383789c8b0f947224f89870a2c2a7c3c28b04f603fa75bc0131d6d36ce1598db306993e160aa80f49f070eec1b34f81878604ec03d44f989f23dfe029836e9c570dfc68146538ca638aa7becf7b19d60e146604f7b87020e0c6664f7999b633d41c08b0a8f03034c3c04f77879e02123ddcd430dee0f643dd4f7580b201845404f7380b202026b1c1db1ac53bae1e780868f83174477547af8f821eba7b8c5fd0bf6163a7b7c06906f53db602780c29d1b027c6e4ce8d1a8237227b5c3e107ed3da629c83cd0e81392e02c8e4b0dd53d9e0a3842b09293d963dc810a9ec7))) (q (ReplayFast.packedGroup 6 0x1a04194817d0466076439f419b904e156c418418781f601c401280bd16fe0d1c34a82d300ea2cd405f8b2f013e01cc59280271ace0be4413880f10261f94184820105420cdc3a587510fae1e7c6e48b7d033e20d434086c11702206c2cd8187097d02f607d80bd1cf600940388b8301f602fc1d7839d0ad604166d381aa81f701c401283af073a2d641058213169e393c5bf40bf80e2009405f8b7f075e0e742b580fb16b202f417c82f51afe2e0a07dc3af073a01c401280bf16fe082c7278b4e817f084c1078b4f04ba2d6203fc20d042a326a012c02700ea01fc08280bf0fca009461c8c0901f606040c1881310361b2411b826081f701d40828025187202fc402819b042a02f461a4025804a02fc03f81ad033603ec1088c42833702fc1d7839d0596066c4188dd5042a15ac65c419b820a02fc165880f033601fc6e680270fca0ebc1ce85e904c6081440982d71c9e09d2102c07500e605d41d683a51b721b3c36184a083370aac65e40258336009c05f87e5020a01fc0d682d3004a359c17a880f102608140a382750cb23464106844b193e370c12e833484eb01d40398175090e0a8418480f1066e061c3a5881b0fae36840cf8834840b01d440280fb062619640784025817e06b401280fb00fe0ebc1ce856b01e100960cd80bf00fe009c1d68075002a0e940128073028e05d4102825d018a101407e844b04ea0c0415f873b064604340b98d430f1211ac07184a9094109d612e8105041a0d1c64f4205828e081403f8dcd020a093419a803d013e09d42028709017109d61ce801506de17b42828266840b0ebc1ce8205042a15ac66d4205817e04140d68027002a00947a886eb0dee350c10280c5066a027c70181090402021a102cf510dde1d6c02080bf1062066c03f81ad075e0e7400e83a5080a17bc1b2841f09ca15741fd856d06f203c47528cf48337009c05f87e5020a01fc0d683af075a0e7403a80730676066c216880502ea128c66f821500823d4469186ef0cc615b43ad848304071394202836483370eb41ce807500e609d418e848110623d4410186eb100a1eec0ba8dcd0596081424c8da1101e37540cd8812867702fc082807f035a009c1d6839d00e60cec26282750902120c10185ef100a373413244c5875e0e7403a8073085a20140ba84a3041a085464f8d230cc6373a251c3ad073a196c781442d875a0e7403a80730626080c1c4c65b09010cd610a8334867700540128e04866b301405e8c00863b329462380fb05820b2c407431398ce052461c40bf820a01fc03a8071017e0be413a8140855701d41608c3884eb084465e86570183085465c40bf817e01fc1d7839d0ad60304179827500fe009c1d7839d0ad603c46cb810500ea01cc10682151936348c36b86810d0a07ec0b9823b051e08ca060c3ad073a01d4038813d0282030423d4275804e0bcc44980f1842a318a05fc07f035a009c1d7839d00ea03c42b580bf05e60bb413a8bc7041a085464d8c63186a346c12e87eb180208047464275842a041403f807500e2348c10684c31936097409f419b86120a8419b874b0fae067c46d891501a2066a0cfc6190cf1066e3a687950e961f5c3a787850c2a19e410a88db0c7e169c21640bf875e0e7403f80f10ad604140d6807500e205040cd82a9017e08140cf41f182a630ca0cfc073033e080c0f8420580ea01cc0ba831d09860d32101c0290292130c63341f19086212441c855b1439066e03a807f00e205041d7839d01e215ac039819b09862f1c0cf80291076210c42481a385ca156c65c419f80ea067a0cdc105042232f2078c07500e203c2082c07f00ea01c434a8e7b020a238445d81a301e30be407841058d2a39ec154810505e60bd446b882c820b1a541a6831f0f6a04140cd8d77121a241434f8914833736d4413410591da239a078c477028101fe07883af073a01d403f8807042a04145e28c35033a15a2082c07f041a08540cd880501e2201c3f08275035a009c00a802500e607c412e80c5020a326c2028099068a08d46e280bd191a204c0d88809104e325c64f83cf0952080c3598f1a83e306b40cd807f100a0554078880703e2016401a821504ea0e7400a819d10420dac189833508420aac40b820506c62f9219ac3ad074a13146be84a30bde35a2189c3af073a15a468d42ab875e0e742b48d14840b08146f1407f84ea03c40d68075026604bc1558ab1160e2a9c2258de3007a1bac6a181f1040a37447ab87e300fe081c3a042ab84ea04bc09982f9035a01d41558bd31bc61bac37b8e5f186e0c4c10a8c3486270e7479d42ab806a06b403c821500b200d41ce86eb0dee397c15582051a2e3cec68a42ab98063cec60042058dd6350c37b86ef013e374410282010dc20e24042427581e209d4155880684eb03c413a82ab875e0e7410a820d042232e46db8c7484eb069c42c8099042232cc1f8885e833b0aac2f681c904cd066e0c8819d03360854108881b073a0e941fb88e1104e0fc46838d03017a32ca0f8c3af073a08541068b0b1b6e2b42078c027013203c40c8819d0fca206c0368afd07e2209a078c313053e009c13a817f03e21f94402806d019e03c4108833483e30c4c14f832d004e026413a817f035a069c470833b0e9e1d443cf870f03e21fcc41e806d019e03c20f8c1f100ea1fdc3f483f1184e) (q (ReplayFast.packedGroup 6 0x1a9c4bd4f17863e1652781c32302f53bfe32386d69ba7089c6e94dd78496375a6d7c1251b5d3a762fe85f90a65374e11582928f5b186463c8e9d0a3514861228dd283e7019c0f985210f5907a6306816e80cb01940f44ef78d9639ea767c34704753b1e584838119e53b166828ec1870a2c3275acf4906c23ab67be8af29d1b34041c28b089a9b35345874e838a3239147b7858f047a10ec2df868e9cf30f643a04e778726355c2374e6f9d5e10dc1be4e658a7216642af4e4b8bf606b2723c2ef02312b862228ae09c7f17e42fd86d89c6f0b042864e2799fe102c5fa4e0987ca14647048f6f1c0a07da70ac89d0235383e26f85e50a69383628185e9039d38261f285190e9214cc7b7806b0c1a0a4c702c22b0d0606b226fc5350a66137c2874e03843e051c0404dfb876a132c7b54df980ce0de26f0c6351c4d17ce2f985f50b09377e22a812d0901346612e8d188b4f0ed42d3451b824e146a216c4af0859377671787cc9bb73e6c71a4dd986be06dc0184dd7848a03226eac5e50a1d1f562f887d50ced161e1e685869ba70aa41494dd187ae239a2c6c58d0a5d373e6e48f551ead161e29c85869b9b10ac0a3879e9b93112c6e2c40b08d51956075824f0ca936fe0a38618909b0fec42680c29b7317ac20f4db781d62fd26dac31f0d21128e02784a29b5318ac1674da5858204326d1c40b18bd35763e980cb018a0ab46ae4ac389562b0a6d0c1231d89365e2268e811a4d35fe15f82089afb049408c4d7981c605da6bbc4b31bd935ce77f837a94a7051c71f49db80560732251c073024e186405280cb02ca05a425149d993b2276c1c08a5293b30e141bf89d893bb0f9c4ee4d6b807603ac04f8e6e8f17063c3c584709ad30f0c7a64d6788963f547b4876e83af07d40eb4d639faa37a43b74d4b8152046a69ac12b0a37115424141e98a3607a2693c14b089a12423a2c44d1cb23b9a36fc7450dbd346605281251ed9327e2058e529087116c42142718a8a09c2135c45504d531e622a8ec698df12ec633c331031930e60e58ec0978f005c73c4bc583f209640e74b458236092c0558e88963b05144218140945709745154ac984222b8a515c12f143b0d141824a0587320eac2b549dd8bfa17fc033837c939f0fec20f4955841a084463c49518896111455a494f895612dc58e49458cc6159a48acac70b3a2b22488c4ab096e31ba486c3c11d0524261e08565075611ea3dac3950f6924161068c8c91db0f2c473c44d0e81238622285431d9d236e0fc884891af112c2228c2a821b11340a5810c917f091412383029177092c1238118916f12cc25e8d26915b17ac21248a3814a0494027825d0195227622f8e76912712cc7dc487b8ee23eea135c0730c32049c7e94241848209ac502485f9bae01e242cc01b005e0732424c257039d210e052811a907b17b4131483b89b21202402c2fd02220c12137c5fd1e3109ae135809110620e1410889ce84d709ac13784ff03f6159c0e782f5047509c628c880484df024441d426b85a60244114822d046e08d441d81bb09fe159c0e786591ad60be4177826b04e209bc11f895312aa25144a781ed0d4e35e419b483b90760e144ee483b841a28aa41cc3c10cc604cc6ec483587ae38da418c211196520b627286310acd0e3612e81ce84870e34121482787ba3eca410c29f1ac5206e1ec8f3490270f54723480f87863d3a384c0370e1105e614e817884eb1aac13a4809806e3ab2403c3c51e4520161168f30864f0c9c7a147ff808a3832270c4e10ea51fde1ef8fa08fe7036c7a247ed87863ca23f5c3c31fb1043e179810e8fd31b2c6dd47e3809a25423f0c3bf1f2d152e2a589108fa717fc6ee47b5874615aa06ac3c101a91eae06b817a8b2f198c2cb479f888a12423a9c62b0a9d16062c084928ea315fc2494243888a12ac2bb85811f761f4c249424186a2090402c89dc8483090c12080411e2e3d4211ecd730b1d02e6121823d007a02e23a5c04f1f811cfe0208dbf1bc51cee25b83f28e4f14146a54711897211aa387c04d1bbd1c26121823d0d9b03ac0594619824e37ea2d3c4cb07ed165e22a812d090505760ae845b023e04522c8c4451ec116263c986f51bc515b62918530898b0aec30744bf87c60ec2251c2ab1c1d128602c8ea6885b111423643af86ba38221d2c5051f610e761de833b89fa0daa19ac3bd1cc90ca60a983d9095e11147e34321809201ea18ec4451d9d0c4e0a98eb4835b165c1d1859082f306b40bc87c085db0f1403d42cb8582150c77b42ab86b601ac70a42a1853e098213ac5cb0c0509860ed81ec840b1d4c31f41ad8ba209420d5c6cd056a35420cfc0d701fd066e1078b44830f1854161417d86521a42082c6130cf103ee19082d0817f0f3c05ece4b1a7901763a587d70ced009e1078b4e804b009403880fb017e009c5c18e7b020a009c73d802500e22e0c05e8b7f01f622ec179819a804f061c07d8071004a02f45bf83470d2a14f41698075166a02fc597809f00e62c944f989f7004e066c176817d0fee22dc44e82a10612080419b874f0e9601743eb8dc916fa067c484868117020f6c2c4417d81f601c401280bd16fe061c0cd82ed068e1a541698075166a02fc597809f00e62c944f989f7004e156c45f87ff11460a841848201066e21ec3a7874b0fae37245be819f122a) (ReplayFast.packedGroup 6 0x1cc0288def13ba401468381e3868e192425141b980ce0f9c1bd85170a3a37e421b835b00e601446f789dd014a05ac0188ff3037214140f1447f827a0c74028806707ce0d6c0398df906f61f4c28e85170062401479a81b8863b04f42a8857108fe0f1c18e806707ce27742a88cff14b637e41bd8d3d086e10cc28e85170de2355c26f8c270896378468383490ca6128c24c84970f9a1b541148e208ca7192480244df87ce0d6c039845b02d6210c3a983b0863b14e4269876509be33446678d3d0dd61bc43ef831d1aae20747d581251965137e29c83511d1a33fc69e831d0dd5128e36d86d70c1a1a14149447f8946019c1f389dd1bf20dec21b84330a3a145c32985170a3a296c219843713ba137c10e8cb30272193c4b5847f0932125c3e6896d046e1a744ac447f827225ac34a847f12c6106c35686b512d225643fcc3430c1d194e2cc84df94b6341c1a484c30ca6172433e8efe894700d425180790dd614e426f8cd10ff2306226fc5391d1a1fe461344a38aa218640b28c79048e05a44ee81f7024e019c1f38df906f610ec28e85b508263f8425184df0fe60abc06347df9a861f7c3fc831d18511fe66a18dd10fbf0d440078e35183104f61e9813d0ecf08545b7413d827a19e610a8a848923136479741e9950e11147da806707ce0dec2888df90856166c1e687770ede1e6c3b4858714a6124209ec13d030b0854597413da00607a409e867882e312e45bd413d827a03e403380eb07ce27742cd8df906f610dc219851d0a2e1d9c25e89f5170605c41a481848ecf03ac03383e70c2e14441bd467983d2400c09e80eb00ce0f9c1bd85110c2e12cc5be46178b363ed43bb87790e421e6c0c58a530b0d161625c84b3170904f6075806707ce166c1e685390ae2378c37986eb0de21bb43cd871f0ee23ed47f488931bf20dec28885870b0a087c18a87cd028e038c0c4832d0ece03e44ee851d02d6166c3fc891f1ed204f430b82d30cf21f7c6c08337052a0a5c0b78245124d1d9e2548ded00ce0f9c1bd8df90776347c21d84111cc614941b34765a012340224fc7650ecd0af62f685c882e30d240b8849f03ee0af20c2c929030a248a686cd0d095e344215ec2930c1a14d436a82bd0a0a140432482688adb14142b65009895e33fa731ce630db208a4803c32b0f9907a6801900715d22a9c75a8a8500ce0f9c4ee859b079a14e46f186f30dda37e41bd879b0ee2144428e889307e63fa42c385850952087c33887cd01c6277c7468b0f069207a2803d0031efa0e145f28b6301d6019c1f389dd0b360f3429c8de30de61bc4376879b0e3e1dc444983f31fd212a41bd85110a3a161c2c2821f0ce21f340a38189065a290c66f8cd903d307a436c4fd1849a3f42802c21d1965400e10a8b7284b7096c28181ce9fc338bc14982290115324e16a818887a7023464983d31fc22a1410a900309fa2c2a801c05106d60ef45854fe19fc2324c1bf8ae8992702341c183d319263f84764c3bd00a20cea649c38107a63b248018c9316e5400e80182151e6a334a801cb611e6b07ec282838c9d9332cc1088b72978b07ec79a41e387d6013c5e281d11c3a2f1c0da81e31d9139662268e5902190f4e04683d2a00315241684ffb86fe3dee1c18ae89c7310143f143d39ff62dcc7fd8afd1ff60f4c5fa456d80a638e21e9d00101d60f4c6f186ef0e0e15b42828f7a8adb00d41b88f7b03f615c4029836d080a02ec12681d3036e06d42b6500198ae3fee1bf8ffb1fff0e0c5424ffb87a60e0c7fd4fbd89723ef27fdcffb1ffb08545854ffb819a2ba21e9c3d306c23f841bf83d28cc30f0433043d387a63234482c38315a11d76272875c87a70f4c1c189049ff3195c2b34ff789fa181a7f9c23501153f060a58ee7089a3f02482c90516e53fae10b8cb287a73fac57e8abf150a3fcc1e9803f00f21bb43b88fe9161e13f4303821715b93fd625988ec9fe72a1410d8b0a9fe313f41b34fef89fa25127f6cacd070631f27f5cae907063f827f4c4bd0b3a0fca7f3c16b10853f960528d7c9fc7112c6f04fe19e9202446664e658c6a39927eec00d04113f6672c8f5683db0a9c0f64fd38c7a11c2705c8e10f1210b23a3cf7b15cd0b0e3a382c2865f0cbc70548ed889a052c1eb8ddb00f2003c37586ed0ed223b43b884930aea224a245c48b0b092d2e107821516953f1e26c89b8942b08441068c7083c701cc11481e294272854509829296af082c5ab4fc18e2a1e5c2494fb9860a201409f4fb38b3a348a6cfc5b51b3d368e6d18bd69bbf083464846618cc6377a327c64f0cc1324e10a8c92916f12e445b4fb18976342263bc21518ed3e861bf8a549f3704bc12e82fa98ef084463b4f97881634523dcc1490f723d8a7cac2eb023507960f181e505252f661088bd89213195c2668908959708445654f6d84763d6e13e8f5a9c8f073c5e38f2d1c8d38de0a48e369eb709ec1194b17823a04624a7c94f162212c458b4f598ace197c7434e078c72381a5cac14b17293d561d58482979f0f345e74f4f8c7211c27a6c5230a5d3d1e0a48f629e8b1d542b34f4382ce3d0a61fc20d187d3d0e0b682929e6b13fc1c64f3182fe026a649c20d19253ca632285c8959708345654c77841a31da791c46d057e18c41804f1b841a323a78cc5bb083d25fe1ed844d02aa3d624bdc97d12fe)))) (q (q (ReplayFast.packedGroup 6 0x10063b887b90edd07a627781e8836f06dc28f840093cb195c50289e4945f1dc43b987050dd2288605d81bf00dd287e3a480130739286e20287d8942f163c11e8e2894270e8c2b24a1180d202a41bc80e30cdd283e7b78e5a8933126472d4a0d8bca36142874a0b96c6282610a8cda938f27144e089a7938a271a4d1c9a7138227144d149a78d3e1a9c34c89a6938f1acc4e349c58d721a8c4e249a38d3e1a5c4d149c58d5e27123b0c0410ec20d92501ced10df111f622a812708f927a67298ed70f260004728431d88be0c724f3cd8b1bc5279632b8e8a93ab13943f049d38662063a4e8ca05090127361fd83789397023c1e949c988b601d425fc35b097d25b669f82088f731c5437b87b892d73c5479f496980820d4422587410dd601e24a0c45708b20eac1f486811e7615a42c786511de924fe32c8f3a927b131c7b549298982113c3318139090124360948e92917f052477848bb8bc23b8240ec2b50bbe1b443074255853602c412a48018b5e3c623efc7df1002266c35389bc90031a9435e89a88fbf1ae435b869f133d10062a384e281bf0f0432b8f3a815b100406f80ac8eeb1784307475d80ae28fa3a9c31f063218ba381c2150219186e02981fb0c3519b603383e706f50cee1e787ce821b0cec08645c58126015a2e0c1fb09fe073a226c54507823cca19dca67077a113419d459180ae024c4fa444d809a27d40298249841a28b2089c4ab0b21028e1de84fd0ac9015e2268a230146015c50341038ee23d4c3b7405780ae01dc40e40f7848e092c51087df14e5015e38186f70b8a040c1e7805713ca01643a980f480af040c4fa85c502261c0c03883cf0b8216dc13c8249050e092c3ae8123025203dc336877500ae018402c89d513d227441ad8031009608644e647758dee091c12580831d4e051c08d844308b6279c51d8a73142214f431e80eb10021d023aec1031435044e08989cb0e1e0e1450b47038b8a27d408187030e361e2445d875d143e27940918129141e28e40758037070a291c3f18dfd080a28bc12780ba8ebb286c2db85c7024604a43ae8775127a12e448688bf1a92274a486c4b9070a102c7e989d08eeb29341c289e88ebb108c3f145c593ea040c3ae8a1a8207040c4fa8149079e299c2e2809f125212e42258eb91ec6002c38b8d430eea0e4c3c4890d1fa924a64f28809070a10143f18a468b8b1714533491f9c020f3c25c844b1faa1d0c486c55308d917162e28a0f050a27222e2c149079e01242e289e50972112c486871b0f12062c23580e7080a375a2e2ca61050b0f3c0a480f50dee1dbc37c8e0100b212e42258eb91faa11b400785530e85040e1418287020605cc142827913ea171448f8a1313d220241c284050fc6293248fc279050e09141258049026e03fc06145c5829217142db891f02761fac387850f125124f64e48385141524a649f85591281247e1e7891f0292091c10989d101ea1be438a893d026e042404f8a08924f1dbc7da491f858228d236bc1390dad243637b8d430f71028e051844d103922ee50d811385060a1c123824b02263bf445d48e79f42290a40ec3ef0135028e22680a314451d4e75381471039028e05189df0ea6239c74c8a0291cf12e41e78e99117e03d437c86fd0e2a1c7c6a48a0b00920bb40918135142e38dc51847539d32291c3a987ed03c628c41058a26917f091c12581470292054c50b87df14912076123824b143e1f7c538461b84920914769444d94460234086861b08c20d64039824904961134033803100a20fbc2db85c708461d243ec8a6d027a299a3ecc3bd1fe11e160758a0c8c370d64039824904961134033803100a20fbc4fa8a0d14c2378c3a486ed14da1dc41e6813d1fd2299c53784fd1ff111364ef838314a9043652180a3870a277a050c44d029612cc1e5803511da376c00780a3014234f437586f10dda350c3b488e70e3e1dc40868d270926186c0c6889306121a9c33b83830fb21e14217475d82561d723d0c29705aa35ec3d047df88b6046a3b3c12d0eb91d9604f8eb88ebb115445d475382761b5e33188be855b031415680ca8d0b07ec27f8fa705f2073a329c3c11d0e19742b3461780ce0f9c1ad80731bf20dec3e9851d1f9d16163318fa683d313ec48641e383f613fc7d381cf0a6a19745c7413d827a0f4c3b341b984fa0a241a6417195c22b7a09ec1e3027a194c6f2821503d206e4033817107ce0dec288859b079a14e47da87770f36161c10f87cd028e2cd46b18b7a83d304f40f18653042a37942c2861703d22a2230bc06707ce0dec2888df91bca01442cd8fb50eee1e6c2c3821f0f9a038c269843b082a0db4293897d00da185a329c215150a078c10a84df870a2d8a0f1c1e307a633aa0f1c1e315f911fe3758f50863b02941648d7c83c72dcc09e831d08fe00d46f2835b00e6019c0288def07ce277429c8df906f610dc28e80790de61ea426f81e309b6126424b83490f9a3fcc11482930c1a14d43ae86d483c706e403383e706f6145c28e8df9086610dc1ad807300a237bc8028f35006a01e43788d5713ba078c683821b181a3f8c64744df9bca019c1f3837b0a2e14746fc8433086e0d6c03980511bde27742a8859909be136c24c849706921f347f982290526183429a86d50a0a192463b44df80ce0f9c1bd85170a3a37e4219843706b6) (q (ReplayFast.packedGroup 6 0x38962a2858e8827104c20d8e249da318542e84e8b875a355261fc66301aa3a2c61f4e11936a26dc3578998871313341c444e38bfe17f41bb445387ba3cda1bdc3bb08a2114c71d8367082e0e841d58e110a2e138c010837a9d870edc2b44ebd84fe09ec0bd4ebb8cc630fa1d6c451075a0e840f44e79826a3a4a72bcd6d0ad529b614e8a6c8ca3191432883ae9adb193432f83ae98eb0e442af42658bd2099260ac04902460bb23c6c1290e1d16ae3eb8d6d0cee16ac217446b88160d4423587890f1a1d043ad85371cae1ffa39bce010e861cdc2364bdf888a39e251bc45b022919063208a35996628be0608adc8c83025c5ac821519720edc1068c7509fe3e9c2e081fb0b0f39741fb8ef71bb50896249821f0ce21652060c385194a03045ac804d044a0e7465c4225844a3aec621864117be03ac2c38cb51d7a31d401c84b901822d641c28ca508521f8c2f5840508460fec7228f8b19762e9c7da8059145d19061128641079e0f345d38163197519061128587196a3aec62184b9146e28d432083f31f6a167c65d8e09197919061c28ca501822d642148ebb1886161c65a8a37146a1dbc37b808d174e01641428083182a051c3208f249d7b0e1465280c11bfa2d6275dc0c101262d622c3c0c116b23c7c0608b59070a32946f28bdf009a02345d389c71ad23052112c383195d03061c28ca5018215b41068c74818303041128385194a0e0c6578ebd0dd61bdc50f8cbb1cbe3c3a112ccb51d762f7c1c28ca5070632bc75e86f10e3e1bcc3cd807707de28dc51a8c43028a03e425c80eb1a9224740a3809b09b6134c3e6866d1f16058c10f82250452144421b8cbb052608342c3860d18ea32e42858de89d770e1475d8ca49d7b378c5ef8ebb9d92030259dc29f066d066e59d819a9d3f10cc1be4e8b87563a7c7654e85868e1b52731c54501a9141e1d9836a86df0ef4028836f014e141a72dc64d0b912e3e35f8f388fbb0ad43688774891b0d345e68319022d0c5e2eb82e304a104162f084c481a7123418b80d3020a1e1c3ee45e38bc62e3a088c111011205d2386c5e3055e099a077c0d107f202c4217870d01dd38a63128dab0ad51cee1e6859d0e75275620289d493a304ec33189d08b8b0314064825d028116463188fa4849316442e282450b8209222e2c5c514cd171e23a841e8b6f16dc2e38473083d29be04f8eba8b8b171404b8e28940f10ac19447038a720f6c3b6461b83f6073a2e2ca5b0b8a38a207fc10d14b503de30d89df0e06026451185910e06024407b80fe8f0b1bdc76a40ff9a7a1bac37b8a630942281a07bc3b304f20a1c1ef87af07ee131c07f85b704f2183c25482450496288c5038a6114de34f407b86f10f0a355c0288ec90192299c2028eec81ef01642438d3d0dde1bc4374871f1a4e062c0f58147029214d427e821b01ed394622284ab1f491c0e52d87030b2316444fa809714b5271e71c88089357268c4e389aa945b0ed43d749ef842a27ba30dc61b145938a610a89f495c31d240098e45073615341b4836b07f638ea283c50715c1311625b84bb1889127624e8e289c6b0d741ac83970902109a709c45b1fc937e61ac83970ad6143a61fcdf901a91a3e18f868e8b7716ec2114b65970e2d942758b509677085461f419b83362cea6e8c4af1ba10dbe1de836e8c87384c3214e21878a1592488c91118bd384e1ca8399094906d60da81d08c0b076c0f682a70b9e181259fcb4707a62cfa6fcc39b1ea9034e24680d29bdf08e429a4de983ee14d26edc4ff0a691e3e6ed878f1971376e31c863719c52406480890318712d561098b549baf07b42e58d910c011e5e76d875182a611141e784b90df21dc43cb80870ea23f526e8cc9f0f261c840c54dad8a86206a194c0590651362e38084a09a8b35147534d89847a3ce26c2ce171a7935f62a283c3025611546f38eef0ad5247e1e781491d72020c00786f90dee1dbc48f45cd8b9a180a6bbc43f0fa610e41ff811a8c4b189434548e186a223826b1c40b1ec1355603983ed1aa907c61cd8f2a805300a460481f1172d17462e887c11a833b8c3df4d3f9a7e3a2432884fb0acd34fe2b4856b09f613bc7944d27807201ba688c4bb096a344a614c5b10b7a143a2d9c5c30b66107a06bc0d7093605da2d2c5a50c052d262bc85a08fb715fc2d0c6770b421ec43ed4321826a0c82570c3591de63af220ec415083a3a1a539c45b108636bc3e444f580a213d41b54a118c3231e40938a111e0523b6259804111d9249e7b489268f771eec23f4a719d0a35047c247af8982190e1ef83f6846308c469c464188be117471d4321878a0c822d2c7af0b410cf632085a50c850ce635f8daa84db0cf41368338930b0b9c16f898494db17446d687c0938b0cdc6ce87c0930f0b5c17282e1130d27064d189c1138a269252accb918ee083c5a44a5384fa0a3c07f48939d4e3c344494a31829628c24d1c671134507d60bf83d280cb07d4032491182fe35da27bc4b9122106de27b81b68ed702943b542558bb6095249fc3c5127d096e0fe825a814f115c0534a498bc2273a13ac2a704e90c9e06b83268933038c24c46dd80861b72523c0751d85162e1eb858a947f36247a84a3b882a38ea51cc3d90dee1d040058ea694633b9c25980eb1c25161e2cd85868f730f6c0a48de90dd601e400080031d71) (ReplayFast.packedGroup 6 0x282c0e28129026231ec6058c811876112c6f08789011a1bdc45f8b9e85f7030c4f8866b05f200bc00d85dd0f1e0754332861d06b2224417d88f90ab20f223c7c35f06b2143c295885885f717744f886650c3a242a061c10713e2353440a8871188a20bc06186b50d5220cc41b85dd0c3a1992061cc45105e030c73d880c8187207c622882f10e2041c4f8801b005a09343f487e701861e3c419866b0bba199431182fa8f1f0934622882f10e2041c40a89f11a9a0d7c1ac835d0c621a743c7883705fe336c6b786350bc22f9c05888188fd331144178107102a35343f488330d6620aa622c107102a31146a64871820e20546a68871105e311635c882a90e3041c40a8d4d10e2207c35e882a90e3041c40a86af0fd21f9c2398819005a006c06283591cf620340588be48d5f35341d3839706b2006c1ae802d1066120c357882f020a39ec2f084248ebb240c4858697120d136e3508902820f041c26d45938a4a164a26dc4db13e21d72083c093020d1d761ac8b5489b70d1408342078d62207a083c9f1020e081c11c835906b6218426d8b4b1116282c0df8c7b012e3fb226dc35905e640545054207820e27c411b88770472218410382a9069a0c647f2420786b22d2c44581bf1906084c6384107820e27c46f54107820e27c46a683a906b20e7c3ae82071ee2136c2ee83af0c3a067a26dc1071a9a27c41ac8207073e0ea47b8875d06be0d7443882f70c9e311426d881e90e335344f88359040e21c41a681ff020e356c5a58e0e9ab70bd46ad410793e235341ac810705523bcc1038871069a0bcc7b18e7b020d3bce0838e7b020e27c477982f3202d041e4f88deb020d3bce1ac809716a937ae1ac80971415041e6a68359020e167c1078c7d169707ec42c483f8f863c0a083c9f1107e041a438c3a9073e0c6c78b483f86b200bc00d81ff06860734346ccb90416320a083c9f106b235341038107073e0ea480c82371d521654100831f069a0bac45086ab1149041e80c832d13e235341ac82b5020e1a34103883f19a6313425e8871043e08ac116834d176604b46f58c1e90e30ad44f883a900360e7c2c985950a520c7c8068f81069920fe6a6859f06b200bc00d8239039a083c63e468d93e20d64017801b012e08e40e68b4b2019067e11b8594820f041c80c819f0d1a0ad400d802d0eea03241d483a7072e0e7c01683f7012e135411b8145027e1654175849b02351a364f88d4d06b2336c1ac859919b915be15a831f0ade1a320cfc2b51a9a0d6462284db033d081e103859f0b323352103ccd30b3a33a20cfcd4d11d61a64478831f069a0bac44c8201046e21c2083c0f9056a406408381391f0e0d32083c2b5033e0e9c80c82b52036407409a82eb065a0e5c1cf810707ee039c19689f11a9a0d642548ef30bbe186c103888f11ee2d2c1e4c1c51905081e1ac8f3d16962da46c28aec820f039c4f88d4d09b60d64622834f06b623ac44c883f1e7a156c6638cd3183e0f241038107031e1c843b6501d874e406c6a68359069a050418f8097188a136c475869911e1406e0918125024e0d345e68319163940666a69019003600b407c80cb020a3d8a80cc9f11a9a0e9c1cb8359003600b40619017106620343f386b1103e1f74241881901622f9c31a8beaa02f3d8c6a65015872e006c03d501390b621c4442825111d532a624d873c96ab32a410a8b54a0230d6466d500f91e61574483500d90b20d645b4820d190510960618424a01706fc0e08886a01323046a6835d06b63c6445c85250d621a6445a88b111860dcc24b88aaa00b0ae46a8500390e2080444c42b190c20ac445c4497892e10e27f8c1af1ea93f96100889e9fc317ec30e83ae862f0a5c18b4fcf840222827d0c52b03993aa643b88790d5621f24f8cd4d07520e5c7278ea913e2092472b49f187520e5c2b583590bf217ec51489f11e533ca448589030d4622e24f8c39706b2006c17b807b041a27c27b4c61d1e5131261ac8c7d06b631ec1c18acc988b311466784bd18911d4e1d483a7056a1d4c1a64f199e32241c48186af11713d567aa88e911d61aac4724f63906620ac355882e9eab3d5448386b7121d3d5635886ad12053aa67548f5386b20d6c7be8ae89e9f1874794890b0d46240a797c8850d522242754c0971d520d645b14f299e521a9c35c89129d530ea41cb8e4f1d513cae79586a70d66245a795c90b0d3a241a794c8c30d3e22f278fc06d10053c6678c88c10d5622f278cc6b90d66243a787c6b911d13aa61ac8a149b93054c75141839b923aa40c18f569a9b0d641ad8d4d19bd07860f0852285bb220416e88949d9b3b344544f0d85ae0b7c4604f0385b60b9c45244018972100272bc3a9072e395a300ce7b0191173e2e786009dff1bdc77ec2211dd53bde2a283e10b29389e25b8f4e8d131a2477d415982b2352a234c40b08d21ffa2c4c58908dd36767138ccc9a8b35146f146bf8c3a177435f86669af7367418549cb8122272a394cd7b04d909462eb81bf04a21ca41304ef585e6363a779c6d109893b8e35983369d033a04249430b86160cda770c52b0acd3afe757837c886317dc13b8787086130f675f808a981f325c61e8c0f191a326c48f8ba29db70ad43ba4ed3877a142c2b444f5877a13d23a8c445079e12e43a884850aee15d4043879d092510061e7840107e5))) (q (q (ReplayFast.packedGroup 6 0x14c4698900306b21ac425d84bd11e63c6c5b241d19a9a050c07782b5033206842fc831f069a092472b802f03a20bec295874b03a6177c77a8207105507460218d4d081a1ac40d3c5d31189064e44286b1111503be0688d4d034e10bc0688193110203440cc88c303a222ac13b88a900860d8c459852b0bbe402442a84c505321fbc03680ee85d3055460441939cf610ba0a1c0d11a9a050c0c981a791621ac445c4193834e10940a1c1af0126064c0a141a192161ac4478419385f20ba20a1c3a9072e15ac1a282e9056a06641d3802d08ce11d43e185f50342064c08d8775074e0e5c00d802d028517d61a2819907520e5c2b582e908ce11d43e184268287032423d814288eb22441738a54884f109c52a42e99a9a3fc4174442785be2042174c0d105d2353435688b1034e10960688814883f118421342e981a222f47f88d4c83830aa418c82e9069906660cc8d4d0ce21d7434f8699121d06660218d4d0382107c13b842508ea20740cc44759a9a107c13b86990382010c40e840c884b233c34c88ca883f107c34c869b11c9107e48386a511d50fe61b98cf6838303446a688c10d3222e2068cd4d01a219c4795419986c623da068cd4d065a3c640cc89171a9a0d7c1ae83f90a56177c29288651ade23f40e0829f03ba22942fa81d1098a08fc18488d91006034437387231e3e07ba1fcc1990086353447b81c104ee0d8c467427786b2006c1ae802d020a17843ba8475055e10920cccd4d038218dc20f81991a9a1acc206804283333534359835f06ba14ac2ef8525098a3cac46588610ff623ec0e88d6f053e17d40ee88d5113e0fe4068823f061209dc3c381988d5f23e41b188d0883f0d641ae85e108ea1abc20f447586b20d7423a87e68ccf0d6c75a46379a9a0cb478c442f9e3235320ccc373085d035e195819901ad174e1b188de881b23cc1b188ca862f0d8c47a42ef892e18da0e0c3170d661ad44724131874e00b408c8ca90229041e2f3835906ba107a061c5e90c460bbc3334043820e353406180430262070478c84770ba6103447445d39a9a041c06180430262070478c84770d761ae44724497892e1af435388f08383070417cce7b03a700bc00d8fa103a9070602180c30382074c23381390e19074e0e081310086030c08389f11a9a3c646a6847705f217a46ca81d28383041c6a681c11e32070409880430186353423b8529881a3c3c472440d8d7a1aec48141d383a623c435188e883a71aec35489128383074c0e080c3008611dc0988d4d200a103224bc90b0d522392206c8610d7a216a1e4c2791aa107060e980c3008611dc0e084e5026227c46a683590792402c51343c98bba17e41af835906ba193c1d786bf0c463cbc0e18c7105aa226435488a683a707040e9888f0bb204c40218461018635341e48475119e3cac0e888d907f210343bf86e51a590f266a6831791d61af448341d3838204c402180c31a9a074c2e986b50d661184795888b11ca07440e1847511aa0c5c46583f90e721df420641d38262353435a86b306b20d6c79588e510c2074446a84971981070609880430186041c4f88d4d03a63c6417d81c083a70d7c1ac847703a6375446f86bb11e9074e17d88df0d7a23ca0e0c8f70d6623ca098c10713e235341af83590262070428782fb0bca3c620e0c107116604c402180c3020e27c46a6835906b622e40e988c11e32155c6638c830382041c2948d4c83a70d7c1ac835d08ee22c435286b7118622f42fd86bf0c9e04ec4f78a4c8263030c017801b03a60f2409882f903a90f261e48131820e074c45988c113e235341ac835b11723c6435886990aae22c44618cc703a222ac73d81308793010c061810713e2353423b88b111721a9435b88c30d7e22f20e9c0430186041c4f88d4d03a60f2423b85e50cce22c430e863791861a9445c43c9820e27c46a688c106b2336c31b8ca483a7030c08389f106b20d6c0e988c1117240242ad8cc683a70be45a540438186041c4f88d4d005e006c02181d3118219ac17c83c9039a07542f2852b0cca3da445c43c9820e074c46089f10cd60be44408359141a282c45981c517cd074e1ac8d4d13e2074c40983c9020e1fa417d88b30a5207060e088548a5314a445c88b50d621a641b988b11186074445541d39a9a18c40838f191a9a27c41e48631020e22e435886991162230c0e888ab1cf6041c098c02f003640241b981d30a5222d2021c13100851fa66a686310fd1204e64186351901125e294837311f50f261ac835b198e18d466141d186ba0d6c24b4131826235344f8835919b618d41078c8082633534318810703f63c64017801b0791010e061810713e23534017801b03a222fc33582f9008607542f28f4f0cc9010e4f88359141627c43358131026a04a41ac835b17ce083c6638c4d183e2fac0d98043102602345d94be7812e312245fc1d10fd23532438c35f06b206fc0e0888f11ee21662f6850e8fd3041c78c47e78bc2107a17dc35f06b21f9a0e8c02f00360bec3f481fb03a11fa6017801b0a560f2673d81cc85f7030c4f8835f06b20f2417d87e78bbe143a1e4c35908ce1c3409a8a0a85f70bec47b80c313e235341ac888f05c2071464183c918e10bee06189f11a9a19ac2ee82f90f1e0bec35388f30d4e0be444582f9005e006c2ee878f03aa40441e4c35906b6) (ReplayFast.packedGroup 6 0x69c1f88cb305aa1f0c3564245873e0e5c1fb835906b6239c52d41798bf618740d180d7110e0d8c0bc888283470d7c1ae824482f309242ef410f8c3a035c12485df1d9a1b0c3478667145a043c17b869a821f0ea41cb85690cd5035e32a835f06ba043c12681a3057a0b7406b8179119a17ac6b785c705fd05e606b82dd05a6043c0d182bd1e320d641ae8a6d02f202bc45688ce82f3043c0d182bd1e320b7416980d704a60a743e087c71b020c2c3e087bf0f2a29b4057817903760d7c1ac835b04c6143c2f5886f1a6208d4299426386be0d742a884fb083e09d46b78615112d094e1af8359118222a42f587c102f229b43df81bb015e1e5420f850e81af0b74169810f03460af478c80d704a622f414b88b884a7043c0d182bd05ba035c1698f1904a6240c6cd886104c60b92129c10f03460af416e80d705a63c6412982978f8229b43df840b0f2a156c19e4253852e176c16984f30ffa0c343a7874d0e6a1e54129840b098a0cf2186c30b066e21e4186884709360c9a279c2970bb609346de80b10e661ca4279874d03020c2c417884710f2126c08840d785a63c644878a6d0162200c14e88c105a609344e2830d1096201406b42dd821e068c15e82dd1182144c16a87c311490b7615e82dc8a4f0d641ae8db885bb093416e851386b632bc1c08adc898b156c48142e5846a21da15ec6c901de243c14e82bd114a08e416d86b4857b1b24077835f06ba18a46b7873d195234dc2f58487109623643c088ce8347043c1cb839f07ee0af448388eb07e20b940d142bd9eaa353436d810f057a23a447284c511ca0ea41cb856b0ab60b9c65c44c585a6207c17588990ab63b4215ecf551a9a1b6c1a384c5021e09341ad82bd06fe0e142e98ada898b0fc47aa8d4d0db60d1c15e42e59eaa35341a386da857b0e7c1cb83f7021e068e41f8cb2821f043c07781a30d9207be1cf839707ee199a0d1c10f0bf6068c44082bd0c5222543028f0d03dd068e08781a30c0a0b940f741a3821e131444583a9072e15ac0d144c5821e131444080ef0d2a222c446857b0546180c3e38d810f8a1ec43de87a505a6169429388890b9616a42ad83370b4609cc1bf85128b970b4c07786950ab609d22d2c88d01de1a541af835b0a6634c41318868898b0b4c0f7860484eb172c1518d410c0507be077869506be0d6c69881ef1172240c131887683df03bc2fd82bd0cf607841ad835f1a6218a40f7886d10f221ac42784c504e907be1ad835f01de17ec15e867b0a4607640f0867d0cfe18a434a83590d7a22f442a85cb04ea0a9c0f78dd70f8a0e140dd87b10b491af607786951f9e098e2e582a31af6180a087c88f021e098c302c5ed07520d7c6fc81c90a65098e2fd82bd01a219ec1af835b1a62078411d410f8bda243c1af835b05521af416982630376072443285331a6220cc43e810f0c0a233a35ec5fb057a18a4452835f06b61b346a686bd1a62080475446cd920e0e5c1cf86c911d60fdc1f8834719651af611c85328d6b363443246ad912e0d8c44d469b90320d8c41146938d96354232ac5e504923f822e3c35906ba17ac2e34317862e233231bcfe104f23f6a2fac2a305aa2712122c2450bd217222f0c2d7114d14a61878309114d125e29488b1117a1adc45c42ef85de125c45844db89b61a9434f88e889b7136c47245df8bce3f822c1c69f0d6e23c22b7c5830ade242a2c1c57f0b0623ea2ebc95504162d4a20fc0ef0d2a0ea41cb835906ba15442b284fb083e0cf22d2c5a30b4a15442b88c290d25174e173888a85c70d7c1ac8858857b0d7c1ae824505790b763e182e305b9164e2fc85fb0da907861af835b03c115ee2eb85cb1119034606880ef118106660778199122d1566807855b0ab223da251cf7d094507be15381ee8adf15ec47f44c58f8e360426242e385c60b6443f44f391421e8444641ef83de364413a44c5853e0c2416c8ee289473ad4574448186120b6419b4475861e2d22233c3150fb511460dd887083c716140f141d3850e074a177c4a905dd10be2ef878e871304cc1c4411183220442212c2e513090bee35389a685f313cc73f42b38a0a329a117c3e11e6d0196117806481df18c407742b19c7e128a14dc3e51d050a0e2cd8d6684a3114441d4207873225020e9c27f1cdd074674e8e2c83830f044f241a1806e1b320cdc3cd1fd104f60bf813c828700e432a413187562d12077cd4d03363d540cd8143120635340cc81a101de0ea41cb82371d5215ac2ad81c11f9e0c7c31482d105d604c20e0c7c319720b7c450414381de35340cc819b03420c7c0a180d10b961aac0e8834d05a6074c43082a7038208dc75441c184a2080444581c1113d074e11c80ee83a30d7c1ad82b305621fec6c981db03ba3aa469888fa8343244c355890a8337064c13b80ef056a17e40a181990086066c3a9834d05060c7c1d785df0d5d066e0c9827701de0664021819b103a1aba0cdc0ef032608e416983a9073e08dc2b7859304ee010c73d81a106c621cc42e819b110d068642b886f1106066e14c8250832703bc11c80ef03a217840828143056a35340cc81a10bf20c7c1a682491cae0b4c1af835b0336064c3c785311a62074c35887fb10c221dc14d825083a71fd414d901283370d741af85e11ade0e7c1cb83f7074e0d6c17984811c6a405412e819b05f6)) (q (ReplayFast.packedGroup 6 0xa5e052876b04c50a3e2028f1c851b3ffc1bf8e991ef50a1e1c18b06850336c473340dd8b3e12dc42f401b803603720f2c01b03c909f600d8d5284f3006c22641e9803607a213bc01b187109ae00d826a84eb006c310427380363cca131c01b148d098600d83b08063006c018425588b63e5451b425389ee31aa123cf2d1ddd091620b85010fc107d639b86f883df1cec31c84b71f9507b6724850c837306e455f41a7803615141e28d5507da01c422681a7075a14547108e6b1b1238920ecc5fd1c9507464038c6283730e0c62a41af82de30f20d3c01b0a8a0fb403983c11d1639d20ccc14702d63d5c604419382aa0f6475141798bde363a088c09716f503be2f58e2281a7112c6e140bb80760d9205bc0bb000602da068c06107aa3ae40018ea480b70f043d686630a35010e719819a804711e448e401b81a2006c021835906b6330401184c7099e336462383d115d2016c04b809116c62ebc01a8dc881a30e5c1cf83f7004500be0a9875080473d4c00dc023005e0e5c1d4801b0aca0d641ad8f78805b318c68d81531791008e00d802f0ab1006e011802f003603441cf85270b4e199a011c02f003603441d4835d073e0d6c33380230a4a07bc36284c70b1e10e401688d911fa241c48b857907f100b61d48667004614941cf802f003603440f786c50b1e133c26385a70c120fbc2c98695005a091c1d7861101de034c45488c908ea2342069c2bf06ba0d6c21c802f0036034434a817911fe22d4469830f0b42034c42081110afe21d2088c111104905e61ae835b087200bc00d80d10d2a05e4455847511b905e61a7835b06e633dc62a8cf119e615e41eb857308ca102c41b87411cb22fc43758c231ea2048c5b740ef86ba0d6c21c83a9073e163c465890b11aa23ec1b980d319ee21142b78877022220aa016c3a9004600bc00d80d103de1b143048593074e05e200dc1ef00361f74011401b80460664017801b005a1b1c077823710fa064c0d38e7b01960bac10088a4834f00bc0cc86c701de064c0d3834501f1069e0d3823910ca114411b887d119e200c15282610e4a1ccc12a888f05e620ca0c9c193063e0ad4363834c832706940d786c7032620ca0d3c3a9072e15aa0ccc02f033207bc368802283473e5c60041798c5e09241d741079616032663180eb180100be017802280bb025c5be402f8356177431b80c91cf60d7c01785f906ba177430782790c9e041c6a68179085e0172064c02f0bf203220cfc09516f500be333802f072e0e7c36583f6805f05e435f8d4d05de05e43358d4d0d7e11dc01741798cce0ea41cf8179004617743658d4d04ee067c7f081a304fa09ec15a82b900ba14942c7823b012208ca0d1c1790d26008a0cfc17900461b2c1e441798cce0e7c79b40d7967e2de40fa8b6c81930d7c1ae82490c910176766840d0d4e1aba017c82b102a1a9c41b4023833e09241cb83a9004615ac328828d034e191474e82cd01ae08e40d182810522195c34a8179074e0d6c72781d1107a27640488097098e05ec58e8815101a20bc40885290be9008e124819f0d2a05e406b835f06ba0d6c0dc802f019217b41718e9d0a6606ec2e4861100461b5411d86231a5e15c40ec82a700ba360439581ed048a09cc46185e11675091615381ed04e61f520ecc913117a228429482d70cee372c59d402382f200bc06485ed04920d7c1ae80d7033e06e474e85c90c220b8c0dd85330d2a0ea4011839f005a0d6c11b85950a460a3c0ec8d33048a240448988790ffa15fc233806d06fe2bea122c2a703da1cac02ec7c70be100be06b8179033e06e4124869507520d7c1ae839f005e218c43388610bda3a7429985c900ba1b5443282370ab61654427857f1a41017630888610d2a188c429805d0d9e08dc42d884f07e2119a02ec31106be0d6c11d88551a5e0a8c16b857100ba0cda0dcc35f06b208e436a85e503f6143a017c359005e006c0e6886310a2383c43282e7037103260d3819f02f2035c1ac802f00360d6c0f581cd1852383c36a86d3035e0d0416680c91d6a025c2658145084e20ca064c35b06be07ac0bc8359005e006c0e6853301ae0e7c1d4819f1c1e1b5411b85950a460a3c28785eb005a34cc06441d186b6026475a41a7833e035c0d38e8483732194433885110c2184c2ad85d0834f067c0bc835f06b200bc00d835b0bca196428781a703f63b3c12485331d3a3f5c6e98d2e834f0d7c1ae8287052219220cfc0d71a9a3ca411c80d7049205e46a681a71e5206bc0cc83a9073e0d6c74e819f046e16540dc81d0833f17941af8359005e006c17a8d6d1ae105e6333819f01ae0e5c1cf817907ee11cc265819882f3067c06b8245020e05e2122c107033107862a18968834f136c48985831215068e24b86d91a99067e06b86af062e0ea41cf840d0d3e069c0cf8ecd05460c3c0f085711ee209141b185cd0f7a1efc3eb87330cee18440d18d2d1105091618782a30d3e231c2e787bd0fae19dc30881a3110e0b844e2419f81ae0e7c1d4819f03c314d40f0852c834f0c5c06b86af081a1a7c6a681799bde1b52087ce2b15f20e1467740d781ae0ea41cb810f0aca0d641ad85591ef1043e1ac8179021e16dc2ef410f82f21b046a6810f01ae103435c831682f3043c19680d70bf60e5c1af835d073e0fdc24b8d4d02f209142ef8649081a) (ReplayFast.packedGroup 6 0x1d540ac836302be13221b1c4251d6a32fc22c8362805705740fd84ff1cba094c7d38755085e03fc7d785451c9e0f042128bc71e5a00ac58b83f8805710bc07f815d1f5e151472783c1084a13fc7968e5d0aa20bec01583f8884b33b42628cc287f30fe44188b6c87f311641b183851502084456d43639756305c6518ae5198a01641fc42fb821a29420dbc1b918a503fe0ae8551084a03fc1f285191c4a18742a2823d1ee213fc0db82fb03a61a040eb852f1cf6177475b8e9f0b910bee1f285450a3208f47128f7109fe34a40db8f3906c62e3c361858d05f607f40eb84351d7d10967d3815c834f069c212842d1f62316a232c2e9172a2e6a188c2c71762312c0a48c1c858f0ba45cc814b1725072e32682c705f9071e4da8311136d006e12b81c70396006a22bc03b008a010453b41a7834e343462e442d896a12b462c4425897a13dc2588c6887a326e44db869d1331039621a80e4863f005c4ed43118d2e26e2181c0411f490c06708830113761ae44ce43018d661ac4355899a84631a64358899e82d305a411842fb8db619ec7364277847608b404d4271913a0452132c21116c107e62f389ce83231f7c6b089b50d4626620adc22b1df61a0c6c140a992ca1a7c4b3402b8a8a3dc42b3802b0322056c0548bc683ab261c212898b05b6263a0e4c9a31356270417d86ab1351064613d825304ca07242b3415b848e0644228402b805615147b885671e5a073c054822b02b60f42054c1d70eaa0562015c5451ee2005c01580a9015607340ea8fbf03f2075c6e98688848f091c2b3425384563bec18f823a840f09dc1328566834f22dc129415d834e11940ae8271040d0aa613c827b063235d4182427986060c041548d7484e30924216420782ba01c41e28e91034e081c49f827114b60c42103c15d00e20f1474883e50a32389431385451ee20924704849c834f115c2178af3040e057422b842f0a8a03542a8810d034e01c413c80931afa3c440dc87ed08d20e145f08a31182d11a62ac8bf3184a271c5dd445782ba15440868207085b01c41e28e9107ca09e42a28f3b1ee2037c656851f142d107e31682cc840f05742a8810d040e0c461e2854500e20fa413084571ee2107a103c15d040e24fc19083c5085e10b44a7831115ea2bdc55284451e22395479d8ae509ca18c4234442d885e0c44216831102ba081c2178f110642024c04681b9070a15645f08bab0a5303ac02c8edc862305741888206899f301c0758c6884e30f94138431180e20f1474883e5127e09c62a28519142d081e13884cf0aa204340ae8311078a151403883e904c20b9c7b88206862310bc1388311085b3c441c28cc2862305741e28f3b0c6210bc13885291e220c442ac842d0f121bdc2508385175515661c28cc48a5302340ae4207840e127226fcded0956244224ec5691b322812168c4b9158509c62a8810d02ba01c41f285451ee20f147488a0504ea15a42f28e090cd1057626f8c8d02ba137c232415d89be2dcc138852904920f942a28519047a38947b887491c8a38247b7801f003a3abc24e81f7068638f429885330136158c157829b05fa057434382d08a5b1a54268452989be3faa293c1530871149610f8d2889bf137c56884df085e322426f8385143e31fa28ac2b91f31137e10684de8a270cec5d744db84e2136a287c42b091d137e54284fb09bd14362158e4489f7287c26d44f38b22159226dceb5085e3c4466044cf885e2bca262c38515e9126e02c8dc8892f1c7438d87150dee3d92242cebd1799120e25d81491b9d1136205844d0e7d11d623a8b4d042231ca23ac20d16ad119e25584451c363eea232c42f19d511661e583cf1775081e2a283e9040e098200dc01b05250bfe16482fe88a3159c7968f0687a30f4408d444d905a11c2217cf11085d10e625a8c6686d711541b58367002e11e4777442f850e3d243a344278e6e1c7220fc2e71b62395220dc3c104d217bc32e848285d3054c174440d9ea237046d2440389ca399a1fcc2c102aa07b21e8c7c31df50f26343867b09a900c603a80a500610d8e3608f388347068c66d428787060a1c10a83631ff6033458543b183f608ea1d7c1fb04760d1404d43ad9dca378a1d4c3c10b2d06be20d8eca80cb08b41f4806503f608ec1a1833f03b206ba1d3c69509b10e7e2258e30850f0a1c7ff4397950e29fc4708a8886ff104419a42eb8a920baa1b8c1471c290d8e1c1836286b713341ad436386c60a1c5424363841a24121afc6311ca10d7604781b886b713f4124834b121239ac71f8f1486b3121443d434f8296034a1a0c4031c750cf674a8cda866f117408c4317888a12ac7e58fba8623024c0dc430d897206e2185c5ed0fc10bbe09a870e850f01dc1b88093050d0b9e1f482e685d711641304287850e3ffc6fe8ffa85cf11642a6826085c70b8c4ea8fd285cb150c78242e38c7a31d471842e1878a0efc6714287850e3ffa16eca851fde082c06042d78256246216ac04d054f3e04146c2130c81069e2a281a707da3dc2143c287041e2412143c28707062c2a143c28706fe0e0c4038ae8850f0a341438ffe85431e34320428783720dfc14382a707062b445858ae905421e3410c8a2e8543018448f8ab0853f0a7c6a782a0854f0e0c15342bd8a9e0982153c08d15290a960b58aea854710147e9429d8246))))) (q (q (q (ReplayFast.packedGroup 6 0x124c0a98b8c8407072c118869509ae053c000802b0406094412983d316e612d434a802b060e33b4188869102fa401a188c20d191e1a144b3430791c211fa129c4b507ae0d442a1825316ea2c8c22281531d01094e1a8804104a60c1c1068ba0860f0f5c0a98221010e0a2637c86ed1ea1094e1298bbf1f4e18c4705425387ae054c1108ea1010d094601584b51a162de42228041160a34f46b18fa50de22fec31886b30e3e28140c68147029636bc6174203896a19cc34c8d0b16f2111418141cb84621a5426b814f096a00040158cd50ce60f5c0c383c5064238a45f18fc112ce04a460c41878056333c34a84d716c2111466a83d70ce612d434a854315ce094c69e8fa50dd61acc3a088ef1b6a22ba0a7c2310002315a081c9dd14b102fe312868b0c4e0982019c4d904a10006000808d046202fc0c3814f06221a5401581ca8003053c0c38103078212c411886950056000471484910fda0f2c25884c507e61dc43b787790eb21bdc390803304060cc42938a9d060e2e42101cba909422b8a019cf81027600cc1014001829e061c08180bf04621a540158001039719cc26c84b10d2a10b2000c3cb09622d1c59483f31126054c3b8877900021d6439081cb08722d720e5c9ff06a2035410181390a6e04b40e5414f805608c425880bf0206053c339818707821a541444187820602fc2588231005616740c3814e862300ac1fc430781d6063a128c3c113a1072e59887451671053e5b58c4f15de1fb45f680eb011a2ed402c8312820702fc11886950056135c0a7810309621a5412882c6820712c434a810303960946339842c8397131425888e304a1040e25880570d2a040c33989b90bf61a447308db50d1636ac195862712ea0c447d381cb078a38a20a7c231017e00ac0a7859d058f02345c0414f8b3a040c34a814f06a21674258825184a20e141e584b115c62a3458a8a9d06620f142228153084e0632128c3cb070a2a3458a83c506420a0c5554103879612c45da8b6b19ca313c0a98aef01ea1bf438f8c6f1a9232ac1908bec817f040c24e8103017e0f2c25882310056094433983d307e61dc43b786ed0ed20c1c03383e707220b1c2c543079a7a2b92163c21f0a221f347b3837c84a30d8c5774103830e040a0a7c3851229040e2ce80bf00e6053c1e084b10462015c34a802b189e293c1438aef1992028401a83e71842040c655826b06622fb403c80eb1c2d040e1e08663128a04b412881e8817f08c40a780bf020619cc1e084b104621a5401582899c523f1a081c4b1005612740814203928a080c75d41038796313c5da810307e508fe26c8660817f061c05f41df947e149a0c3c59d05f502fe2ce8231005602fa0a7c4b104621a5401584d7099219cc2ce89b9084a1a447308db50d1636ac0be828b05120c1c19589930b7e16f44db898112ea08fc16c82c70f9a06e422085230666053c0a589b11366061c2fb81df0dbd0b1e258859d0ce626e419589750c4e17ec03b80571f4e072c16382e900820e140218a8e839716f42d8827b022e385458e80a504ce072a264c02b05f63372262c385158d12b6020885e893b01041e584b110bd040e0a98102817f313c5da8153017e2bba234c38b1f490e461f380670b3a12c41eb86730eee1dbc2c5879b0ed2144441a837d0722143a216c42513720cb46d58f4b060108c60478230884b26e46da89988463024c1184283888a11aa118c23116e608c41cb8b62846308c434a8283084a323401581c91fd51096118842d084911661068c98885b0e1401581c90d2a0a0c5654425805608c40e48695050628521b1c03510bd072634a866301aa04cc1a28a1d0c4a39ec0e4423186c60d44118802b085a2a0c5ba8b2316f210945bb442d86c608c421644359f0a1e744bf442d80561a54141820d085910be7448e7c885b0d4464a8acf19222e84647842587ae11142a18ef91cbd0d8e118869505060d8a1cbc385150908c6118869505060bec2ce83cd084a08341c2894f07e60e5c3b744258b3a0d441c28ad515a6150c1ac43f9870a2a3217dc02b1d8908c60158fb704620fe41f9876f0dee0bec53f8b2116d6107e02c82211eed0bee0158695050608c47db83f907e61dbc37b820d05f50fe60158695050616745b5820d19090d8e5b0820d18f90bee6428b9f1cbe2b3217ac3351da6187c72642e193260b6c4c642af92a60b6c4a642938fbe064414986bb0d52270a149c1910fbe269435089a085073e9c27f81fb04ef07f46ed4253806a010457340a981521adc352896e846312dc2588ce083f3107c6b2807504c1074e1ca8a1282bb13fc14981d7109100ae26d84fb02ba151401583c11c9d06664ee8ddc82c305840cc41a985a6175a08ec11d203504e636b813881cb01a407241838d6608c2077c5ff01dd057e1f181d282b70f0c1704045808a060a0acc04f0b8904e609c8c3e81ff0f34141402b82b2057427f8551085e03fc17d8fa70b8207ec72e8f2d1c1a369c17a815b04de013c0da852104a6356c334802b01e6057c30e84a7094a07e40d48e7284a7057427f8fa71cba1b0c11b8efa8057057427f8e5d02b23e9c2e082f502b600ac6ad415989f605620fece7b1aa207f40e7415982ba13fc7d78551085e03fc17d85451c9e3e9c2e081fb1cba3cb41e08277047609bc12982271bb639ec15786590526) (q (ReplayFast.packedGroup 6 0x38427e85670152197c34a819112ae00cc2fc860f05e20ae409880890475035e0a0869509ae1674000802b01ae0ef434a8e29029613f42b380a985ee06ac054414b8b3a0ef434a8e29096206440c1899d1aa239ec27e827f04f6236c4c4899702ee07144b9814b182105062ce802b02fe072406bc02b18ca00041de8695005638a406b86b30d4e13441a284b10d2a064406789be81af1a5425884d1068a00041de8695005638a40c88183133a033e04780339aa23d6c28a4001800208c434a80cf0782035c3f6814118b62fe40198cb70662061c22a812b1d26379c337841b1922023475e824f091a25220c3cc5b160203ac0158d0f1856066c0c48c5b0292061a0cdc71b0dee053c0c3c08d1781050606b80cf000208c434a802b0282069c0cd84550256379c337808d1d7a00cc65b848d0662061c2ce8958833706fc65b8331030e12f40cd87790e4206341c28ab50292023454c41bf8fda198c06a89450fd604ec13c82a92001069e0008cd8829f0f6c76a40d78002340400081410056033c06b8695046208fc65b814f03be34720a7c331097a2d9c673819b00861de401e872117d236fc0c640d7800208c40158c6101ae32dc0a781df04222e220a7cb67029e339a06bc02b0002033c1188c6101ae34740df83d3034e04e44ee8a56837f16741e684bd033612b43b78b37164e1bdc0a48efc834f115c02181ca820b198c50283c10d2a11ec0e38edb07a1035e5b38a4b19ce04e45f4803d0085033e00082310d2a00ac0d384d7019e0f14714814101ae33446848b01037e30545fc840b01d604140948cb7066218e43c541058d2a258c054895f020a24720dfcb010056343c46b8c2b02ea2fe41908cb70c7202342368bc10f120f6c3c241759b8a1c2c6b540d78d2a035c60a8175030e16740df8cb7066226646d9893703b626dc31c84cf1621076e6d382e10632188c6cc8f44837f1674094896282eb3edc6738aeb17d2167407583f312c61de4094872113a632da06bc3c502ea061c06b83851621035e1e6835101ae0e144a84187870a2c6a0bacfb719ce338460e859d0896238c06bc7370ee2066a067c2310d2a069c00080cf19a234245bb80d7042232da06bc11d01ae2fe208ecf511ab2113206bcbc51bbd033e0a080d704621a5426b81a7000200ac68e859d02ea32dc198842504222e144fd863912c626dc0a28d9f0b3a258c33a833113321a54143819b03de1de411c823708861c844be8981023a31bc0c781db04fe0a54067843b086226c20bac02b000208c434a81a709ae035c0a08d1d0b3a0f340ba81cb000208c434a81a709ae035c0a0802b1a3a0f342ce818702eb2d9c6708fbd17d204944b141418462000463040d784621a5426b81a7000200ac06b8175196e0504198896312ae36d40548967056a0d3418d89470afe34720bac02b0462000406b869509ae069c0ba8cd11a1e34245bb835111ae01041288db5037e080c1298966837f1a540158db512c60bdc1798567038e2634295897d0d0a06fc64842518056343c128817d04ca1acc7d2426592ae094e3428dde84a3080c4cc869d1f49080e34c85750afa37fa0bacd1d02ea077e0c381cb870a2a220c3c041008505d65b3814f808600d457540d78d2a069c5a18c6d18b6312c020859d079a217a000c187029e12d400082310d2a00ac0e5825119660cc406b82030ce602341e0802b1c5205d40958de70cde3af45e6895c82eb32cc015846502ea0b7c13240d7830e08c4000814f0396077c17d802b04a232cc129867306620f0425a86951c520c0406b8a8307ce09ac59680eb09b2267c6d989388603094441842fb84a200ac65982530ce60cc41e084b50d2a0e9c0158e291966267c7c989770296084459941df8002053c0c381cb04620e9c0ef42df878238a44a184770ad625e46d482df12e10996232817504ca36d44b941df8056094465982530ce60cc41e084b50d2a38a44cf826503be0c0459141df896a077c10b89671742049c0f1426588ca05d44bb4253866212d45bc8b051ea21bc438f818d031e051c0a580eb185e18645fd42518d2a00cc34a802b096a094433984d907821a547148663140a25140be847b137e17ac35581830ff226f2128c94509ca198c502802b14be2de409c804117f6136433183c10056198423d8c2f080a3b9c38983648397061c0a784b5000208c434a802b19aa19cc0e58cb304a200040a78695046212d40c3802b19aa19cc0e582651965072e0158cd507ae290409c8be31f8208fc60c4187830e053c00081cb19660cc4118869509ae12d40158253078a38a417d8d0b0ce6267c0468bbf0603054c242897685f71a5401583c51c520d446598331096a1114703878905f619cc1eb8425133e1d042bb823713050bee0158203960a080c0468bc284a7061c0a78001039632cc67f825306a218e47054253896a00ac6858b79088a18e41814187829e00040e58cb3066208c434a84d7096a00ac66a8673084a061c128cae7040602345d6420382a612847588438839708c434a84d7029e12d4000802b039605f433982fb19a905f634a842513720cb46d5817d06023b8411d41cb84621a540a780010056072c10183c5064238a417d808d0d2a135c25a867304a22efc57f8bf702a60884075897713060c9c49c42518a860f5c1a8844511c20e4c3c48799193e) (ReplayFast.packedGroup 6 0x3c0fa402187de02b200dc249006202340498287019633740108cc118fe006c035c2131949006e0258071025224341cd83e903f614642a58df51ee2006c11e858f06fa057c34384331ba6096c2e44021975e311c1428c1a8037116c00f802100d6387451b8119039a0c8c00d40cb87de3df4046809319ba33645d78189188d02b60158cda80632d8c018820d18fd00c6056824901962d8c574803101b6039611f8d3c81b70fbc06d8b548063013c143846107de01cc0d3827b02fe12e469e86f11aae00c42b8813d03f63e3c2e084ff1f4e376c12c8e1d178e06d429886311bb2148c2388f8b080a1fcc0ac81991c5e08a4228403184f6013c1f7803101b700ac1088caa806334f43788d5708c20fbc1e38f7d0972058c0338cab19d23eac0c38ce700623f9c27089c881972d8c05680cb01b6038412940db87de08c45aa40cb815a032c13d83ef01b603860fd8ddb0bc6170206dc13d1f21032e14383ef019612e406d8aa315b22b945778de300ce00ac11686f11a722bb46ab81471f560a9415440db81960a1c69e86f10e3e33741168cc109721f340a381ab0315032e06580e5045a0fbc69e86eb1a861da406d83cb095603847be40db86ba08b404787cd17aa058462540cb811e313a056c0ad07de092406d817f01360fbc12480ad01b603cc0658b6b027a2f145b440cb850e2d7c1f3806701b605fc12e804f045a01940d48125019503ce1f78249015a036c079813d07de2f147c840f387de03cc577802b047103ce06d84b91a7a1bc438f81fb178a1d2c01080f3045a34e47e4823a81e7085467440db88c2036c0798b3c81b7036c23080f394560d147cd862301e603ec08f40f3850e11841f780f31d59047e0fd8bc51c1a3b3c33240f3809e01d445180a51a320b14155880101e503960478abc81b72f1410a8c4c815b2d8c08f83ef049205940568aa3006a0934021813d17de09445f540ad879a05fc1f7803d1f7a010c2cd809b049202b4576825115e102b66f186f10e3e12e414383ef1a92051c05682651f2102b60d38f8f198219b47c587cd03ce02b4114815d0b823e9c28b80db01ca097c72d416582ca0fbc7984165850e069c149825717c22fb403381f3045a34e40b48e2f02ca075c7cc4257852611840bf828707de00f466e802b045a0a5457281f30f9a06640b5834304ae2bac1af8fb8852b378c378871f09720a1c14a8d4884cb1a14132429388c205fc25c828707de04fc1498bed15462f44050806517d10a4e6f186ef0de21c1c6ab8293005608b41548295828e0a52154cde30de21c7c0698d49155d0a563e68215198d0a4e01e8aef184203ac04f8f5d1b0a02cc3188fd0823f047c5b1427b811e311a129c23904a6378c11fc6eb0dee397c5d7411f988e023c08f823f04a708545f5423f9bc61bac37b83ef075e087c2898239842a2bb208fc239047e094c08f82659f4e13fc0fd8e46847f0fbc0158aef189e2fb41a28de3011e1bac5da86f70676087c1d84239847208fc129cabd1a7a1bb43b8873b18a2094632c8fa6847f023c1268de30dd61bdc11f8aaf1cbe2e4a126cb8b032a2a8a11fc44b0a860f346f186eb0dee37cc3a0820100163ddc5d7423987de08c60158cdc8337066c6d74203850e2dc20f8c44b1ebe3d420e3c3cb038d07be3af87fe83bf19ac18e866483b70a1c66041cb850e33c20e4c28719ed071e1e78bce80bf0f6425784451f56017c3c485391471017e0a984451f561e243c986f70ed228e43908ea7029a021c249853b031a017c7a08315065d052e25983cb10be0c5c2aa814a838b18f418b41ab81d62f920d4c3ed00ce14643e6837d035a0cac6bc41a793ba28f20d2c2e90105066e3b587ab1a31064612681a083131434194418798420e7c65540cb8a32032c1be418387b205e20c0c28719e905f62598c6282f300d424d41778b5e16ea0a5c00506b105061438b6e820b3794553410395c20a6a070cf8b1b9a1f3206bc4ab160d032e3e9884d0195033e6db8afc815314641f28a0f1c8902267468cd880db0dec3ec83e712d500ce7648f9d0fb1008e2588551021a000434a802b0066022427e80a909b2008c4dc8673050e159c07088070136040c329837f00d9008e34a80010112136401580a90066033c2ce84b101c2201c01182930472035c03640238d2a39ec01140e189fa154408683bd0d2a367c0708293047209bc17a8e8700da179c3f040e18d2a367c27e8551021a0ef42fc85dd1d0d035e2858335083205e40e740cf800213f42b3406d835225545ae40238c961a540d58e8f1b7609ec15c82cd12f613f40118ae30fb211e44a5402380da008c7c140a98c4a36ac051408980020ef4044852d09fa159c2398366811300041de8695005638a40198551021a022407084fd01520a4c0d2823903e209bc78a40a98aa204342fc8f150fb1022634a80e109fa15242b38e4d0fb100ce2588695005600cc04480a90ce613640be40a9811200cc00083bd0d2a00ac71484b10152136408240a9811200cc0008695005612c426b88e301c214dc1ac8d16811312c401581c900020ef434a8e2909a213f42b383450d2a033c0c8403380023fbc0a0869509ae167400083bd005638a425880a9065a1acc3538191137e31946a88dbb057224e411d8181006602244bb40a982821a5426b8001077a00ac71480d70962))) (q (ReplayFast.packedGroup 6 0x12e47ea87711c021e9c1718ba681833a645e4406381b60efc03880630ae203742cd84290fc6140427884050182024c3c682ef08ce15442308101084603cc2a783fd097d03ce63082851865030606e80930fc6101421484e5077e0acc230814b020603cc2cd83cd0181040e21484f10fc615441df85710206053676f89c88297166c29c846109be3ed43b887a70abe18f42338cb6820701341df812300f503ce2a8805908c20fbc6218219181d03a67da8e191fa503761df8071012603741778e9908521f8c28084f1080a01642b8846118c604042118ed707fa346c1f182bc81bb3a6465c83bf0566082c64d40db81b603741098a2e81bb036c06e8b7f019a2d641058b4e81bb036c1088a2e81b7036c031824908c2085407d802681b7018c124846101f602840458b7e81430ef43ec839d1d9213f40bb80131cba27347ac408b841a326a031c0631396022c0468b6e8117022c1f78077027a0d72045c08f03720a1c0458cf5145e033410b8c88811700d4021828719ea3fdc67c406380c602841438bb90b360f3404581b901833f543b786f7083d028610a806380c6060474c814081170a1c0498b6e80c734f414386eb0dee397c5dc4031803600c4031808b058e023c050824918ca34f43788d570972118406080fb0e4e0a8c51740c1841e3272050c2c7014211847c58d211a3a13f4019c4330066159a050c48701ba3482045c1c900c700c40b1803100c602340a040658c6a167c18b4063803600c404781b9050e0c3406d822d049200d469e86f10152355c05080c100c633cc6118065073e28ba031c22d07da33cc67c816b08b61edc34085050116129c1cd8063087a3dfa060c287041e3222050cd3d006a1bc438f8d570dd61da4054828707da0f2c22280a11ca6052c72884050c7618cc2a981d90e820d5c1aa80c1028e022c00f801306d20db41cc839b0b2a19c4247842b0bee1ecc074878314321e8a074c11b0c520d02060c44507960a1c6a4818b031a0304249840f01d20c3c2d5877a81b7058c14383ef01b503061e584ab0f3d00c600d803101822e0410a80f281f70acc1cd82f90a0a07ec1378727072a3cd430d8e1d02020de42f78e2281cf05fc0d880e700de20844ac83f112ad03ce5c080ed019a3482076c20d1939037668e87d91d9210140898c0280470fbc65e8023196d03061f78249005603740c080ab818202aa06ec21500620374124814101570f9427180aa81bb0a1c018824916de03061f48e450a32138c21b843315c2163c11e868703ee38ec29840ab9c12040a054c4b70c6a11a406e4031812600c405480c1097202ac1e78ed50df21f8c700828e815b0cd4285841c815300c412480ad050a319414280a9037102b65e580ad07062ee2056c249015100c6124803107de02b41c18cf701b700ac67a40c198ca0fbc0158c62815b0134054839d1a4102ae5e583ef00562f22054c42909e21f8c1df80711c8a02a417380ee806300c41098c0901560a1c61180eb015e11845cb80591dba10a43f185eb186e30cc21184331c8902ae06082ef17a500c610982a080372ba401880930062023462382490062006c05583cd015a036c5d7805901da053c75c86f9001e0b92076c20b1825036e06d84b9079a03cc02c8c1b029e112c0a484011d721be424b818d03da062c2ce800f1c0203b47828f1d08da12042a085d505b20812079c3cd17662e4c5cf8ba508963f343c4846d0c623e9a056c0ab01b612e41e680ad064204d45d98c1f00b2053c22581490df2125c0c681ed1c020cb479140ad8156036c25c83cd175e01640798beb17a20f140a7844b015a3ae2079c059079a1d9460d40db89723ed406d876f0dee084c20f8ba481b7083c25c8fb50ede1bdc3b88e010a720f3406d8135083e2e4c5cf844b1be609747d6846c81b70f342cd853909723ed43bb879b0be61de439087730dd21dbc37b87710e0a2ebc07d828502a20534111815d17a102ae046816102b202ac1058c408157036c0558c1519b502ae079859d02b22ebc0b080db19b60f1425c85430366107c110820b0df21bf45198bdd197a1cb438f8d3f041235242da85c301560afc1b840f381e62eba0accc4702c2036c0ac812318fe038466d415981b605640b2859d0972107c37e871f067a28a46418c87078a30546f38d3f17b616d42e18d49028e09c20b2c3cd1faa1dbc37b841f175d05862b880db02c206ec0b2859d02d204a414385430366107c11086f90e5a082415f8187198e28f466583c51bce0cdc69f41878252336c6f381190742117c22e8f2d09c636c20b4c12917662edc60a86590c0e0d1c1828d75033a3d6c7cc416582ca2e64079c41f0dee1dbc079416582520f347ea87790e421dbc37b87710972107c5d983c5182a379c5c58d49028e045422188290e6d058606d8c7f02520cf20accbb31d2a2e7a06dc08d01b503ce1e680f2823f051c6a440db81b6047c0ac415d80b200dc075870900de0a7c0c740fb80b203ea0acc2131749036e10780db023f016411080fb8b360f347bb86f70ede03ce7ea8c4681b704a4143859b079a15c40388b9f17322eac025890d09723f541cc87710ef21e9c382872103f6036c5c580a5071a1dac15584e5046639947678bb681b735240a38115013a064418f401b80362ba2065c4451471006e065820f0036032e0108cdc815b) (q (ReplayFast.packedGroup 6 0x3e0414383bf01f201b40958e930116014c0758c891f1a32ba02acde50395008602a80230042005402a80050046335c03580a19f02004c3a44055802a023402a408b84d2105c185406d80a60a1c4e38c2280ab0054002805500da056c66b8baf0116024c66e8cdb188e2f9405081e318fd02861e780a10256379c790866f057e051c07a86f90e5a150c11081b3041102861e78c1b1daa1be438281bf02863292045c049026e3e041768e930d1901b666b808b175e0f3c0498c47035601b402587eb1ad22f946528c1b006e052476a809f0df21bf438287150e3e02cc649810881170f0c09b8e9300db083c63f405580aa01b404588071791022e049808b1bca03e40268f810126201c6fe8245197203241348c011936271c12782d71869022e04981d080db3a6468a4055809a0a9c6fe820f192d005600a805500da0fbc0158a0880db005402a8023050e0fbc015821519e9015600a8b630282008e12480aa8033084c5ac4015800a092400a801903b633745b18cd7011e008c14381a700da311c04589450b0a04e427780550c2d022e1f7800107820f9c01a807319b2337c7fa865718363e9c22a826b04c201542a3861680db0a1c0d3803500ce311c0218ff919bd019e1f3807303d210cc7c54023811e336c1f7813d188d006600a8cdd01ca2d8a00ac005002a00640e5808f0142008a029c28717e1008e0dc81c9050e0fbc09e8cf48033005400282490032008c1dd89dd07ce01cc2b68de506f601b43368f8b1e7e145c029854f0b7e16c413a862b087609fc07182670f9a08dc17e81d51971014e1f3807313ba0dec79f866d0a2e14747c5806d011e0eec21b854f04ea2dfc0298d21006a318c0218d2280a7130c1a482b08047023c10a8b8107de04f45a040198492006468a83e700ce3b247c580dd01e63fca00ccd1707de04f46f84015800a005400c802301a900b61068c8880470854143820f0ada2d3200cc203050e083410a8c8b19f6014c28581fb077a08447d38e4f036a32c432c81fd0a8e3d3200ac0050032036c01682490046113c1f1856d09c60054045402381b6092406c805301f60e7401140db842a00b206cc0fd005b00b406c401587760e743ec80151e2a098206ccb7b0ada2dfc16e8b4e8033001400c8141042a072c06ac18101433c247f7828708e900660028249003208540164065843a1902016c02d0ada009a016c21516f5006600c806501420fbc06a802d1f663482016c3ef01aa0eec32d83470b262dfc6f2837b071203640648c01005a279c63140d581aa0e8c0818ebb0266026a050c0a11a29019600c80650202028c6f28035038e29945348d211792346c60080db0b3a01646a28d3d1d46348c63186eb0dde051c0ab834b099a048437b86e901ce0cea080cb7f01471f6427e84111cba138c329406580ca008e0118cb880cb0ef408082b300c9006600c80a302960eec5bf82b30115052e5c3820d01f63282051cfef0141006600c8cb900460eec5bf82b318ed008e1088b86803300641f7809b077a3b243ec84fd05660d6c0518023082e192c23c836b04d20b3c157401980320ef4080c2b301f900665bd83ef0136052c1ce87d909fa0d6c0518019082e1044080864b085d052e3ec80a308f211cc4b140a389fa1f6405181d30207138c78a410193fa12c450040db986a2f246008a711a3503660be8d1a80cb2d6c1058b508063101419a40058062001400d405f80ca017a031c6f700c5006e1438af2800b00c400d814b011a006c018814b02c6006c018814b0492023c06c80db161a05a41f7810302b2112c0028b0a81b7040406d4159981204f455b4103951604f453d40db811e036c586818b1616056454240db811e036c0818ac91519040e1f389dd00e60fbc081818881b7023c0c380db151a2ae45638b1b069e2aaa06dc18b02ee2a1406680db15aa082c65b4187830e2c320c4c18902ed036600d8031029603640a58249161a023c08083ef1616063609e8abe81b32c3404780d903170fbc0c440d982ee023c230818b028a03620c5c08f030f0fbc0c38189827a2aec10e8a7a830f3b240bbca8b042232e20b7c3ef02cb00ac585414b8492052c0558b0c829b0fbc0158b0c8297052c0a680930f1a3a640b28abf152a1004558414d82960efc1e68e99029a024c0b4816f0b3632e4159817682df05bc56e83f30ee238043d382e282df2a6c5628401156d05360a58e9902de11841df83e308b60a742b884290fc613c40a6417784162b5a0b7c16f15262a6454d859b038905be04983cd0fc610140b7859b158a1e5c58c416f85a211841f987711c0205bc55d81710e2105be23384710c7a2c62031c15300c6032a0a5c24902962a120b5cf5b03c905a625c8abe8297052c23080a11ff905962cd8b0a82c3083456b415d89562c220acc0e1159505460a480d282972a141088adc8227082c56a40db877a036c1598bd881b7286c08940058b360f34493800510bd018e1218eea8063006c0188063011a006c06d803082070ef4175836f082a13d2080c461014103ce7c580e30cda14744ee87d901ba0fec0ff816f087503763ec84fd117614d206cc39d09fa005c12340c5859a18ac0fc40c1818a0ab452980d880c7036c03180dd01261e340608b9d0b360f347ea87711c0212e45cb8e391e39037606d806301820f34049859b173a) (ReplayFast.packedGroup 6 0xe1a062c0011a0102ce0008cd28153000466640a780022fd2051c0011a0902860008d0681370004616408b80023032044c00119d901ce0008c8c80db000457e406780022ef2031c06300ce025c5a040678132018e0008c5700af024c0254053800233fa026c00118ad012e0008b72805f082c5ac402182a6374200dc647068e04b417f400588b60982000c0010009005628c83e51c8a3dbc21d4001809a008400a801b0142000200dc02f0042005400d805707de014c0258eb503f63a7428c8d2b1c1214c42998fd70a06183a029c05300c601b202ac3e900a9006e0298067003500860298021161901361f78eb4804301b400a804d00421fac0298063841e2b42010c053160e018c0268015004204a4036859b0a7200bc02983cd06a22afc25c8fd5124e1dc43b784430e5a1bdc1108efd1eee051c0048d7f022d018e03180531529008601780530ae2008406d406d8042014c5854063811a01361438053004200040268af880430084029801a8043018c0008021002a3e0409d8017002601b41d486610cde126433187b506f101b60008021037e0052010c06d0002005419083cd078a014c1b083ef004202245838283154d01b61f18001002a0c8401783cd078a014c2a8810d06c2108403684e3160e2a9c205846b08962ac409480f30b3a2582036c169160d018e029814c80bf2cbc2058b7a800300bc00a8053000a092402f8067150a035c1f7809b13ba2afc7c583c107de00ac0008ec500c634fc1fd83a880cf014c542800500a60054017805f01ae0fbc04d83ef09a60fbc000866d068e1964721860680bf0054029800500be019c06b8a8480cf2a142c2804680bf0f8c017801500a600141b083ef0492017c1cb8f9109c62afc5838041097201e405486ed161e1dc47048fb51d89017e1f183ef00560e5c76284e3157e2c1c02083cd097201e406c811d0dde181c553875b09ca0d9420280a71b620c74072402182ba0082017c093002a014c002802f01920e5c1328047841a2b42017c01500a60014017839701ae04cc1f7883903820002017c053000a0fbc01780b302c900be0298005005e03540478397042a011c1e78a9a808f085455b81e1163d00be00a8053000a00bc033805e805f014c002805f000a014c5868047005e0e5a033cbc515a1017e5838a8515622a9c225840b00d900be0028241079a00540978551068a05fc1698053160e2ac44f08969089601e429f854100da1bb420484070ee216b439d874f0fa22c3c136863f0cb2256a00ac015011600bc0298add078604ac749805f16160864568405f878604ac22a8de7022a3bbc79083230f6a0312021c455024e0a5a017c04300a600ba021c0530146010c5588add011a2afc1608a950292039c58640438086014c3208a8507de08740b24043800a014c051804300be2aec5568a7d15262b8c7a881491dfe1baa02fc21114f229ec5468a75058205240734043850e014c1f780430056058c56d821315f1010e14380150146014c002824900e6017c06e8af307de010c585813d1d89010e4ee845700e6019c7fc8a8500862c3206ec05301462afa039c0e300e62ab453e8ae311da32da039c063151a2ae42068b1a80c72a1458488ed1561017e14380150146014c002824915e60fbc02f8b0b031a3b1202fc9dd07d6113c03983c104c2019c0d780a70ca500560298b0700a60054017c641042605ba00ac08b0146014c002808d157e037400a81c7005e2c7c57189ed13d62c6c02f8a9c805f0d440178fd50ede2b74074806304262c62017c59b005d00560028ec101ba09240028053014600540458abf01f619041b083ef01fa102c0708f9081fb084c55440fb88b63c9c6d0816d059a3c9c09180a500920d842dc8d5f018103a61098a9a81c312e407440dd800a014c051801501162afc0468c1501ba071c1e284b901c22a840b8846a81c3038407d846b088a044a07dc20b153d037600283ef1d6a0fbc0028ec5002a022c1e2800500a6092460a864106c22a9c20580dd07c6138c079c421161e3e8c69f40dd8e763864713402f805e2a6a00ac0a300a6037400a8ab315be0b0456083ef011a2a5c0a480e7162a00ac1098b1281cf150c1108efd0df21c543968fdd0211005600283ef002a00ac1468f88802b014c558800500a6028c06d800500a6028c06e808d0c820d4400a83ef1d8a112c25c8351079a0b2c7e6820b0a86001c3c48f0508da1be43188f0b0ace13fc5484015951e2b1c55d8c09079e112c11085430e62005206ec0a307de026c002805301ce0fbc0158397042a0372073c0e715be084454340e787de3b141e6839701cb078455840e394f6084455d402f8b3600bc58c40dd82c6043a06dc36106a20fbc7628ab107de2afc7c880ff160d036602083ef00863b1206bc36107de08547c8400186c2000458740d5950e085458940c986c20fbc7c880b3842a0e5a051c093011700143208211072d01b67a886f11aae1d84416846e80d70fa421985191b0d0156340858e80a70e1400240158a86112c1608fdd05950016002801515d1001600a80050035013610a8a80800b01340028015160e201c16a8b0a809b092400a8005160e01340294043957e010c5874053950a15b40518160809b005433c402181ae2c4200ac005002a00840ed804d050e02345dc404d80aa072c04981b9009a)))) (q (q (ReplayFast.packedGroup 6 0x102c3f8826080bb351402e8c5e8187011402f8059004200ac1db83e10a8a050c7a886eb0dee350c04c807d0052040c7558c3280bf00840ae804500b20084061812f00bd057e01585450702053c0a0ccf30a5233c2097c0970055017e02f8b408187008401583b707c215140a1809716fa29c459a4045808a2a9a044c445095e030a022c02102ba011202ec445081604a47b04045804200ac02e80e9011228b40228da318be30240f88129895203ca022c0e91bc61bac37786f11a861c1c6ab8b07008a2ac2044c02100ba03a40158089157e2c1c55884830fee2c3a063c0e916f604cc59a8b8309062d02044c0210a8a056c542405d8042022401583b70a8a2afc5848b0702a612bc22280c700b90226010802b076e0f842a2814301122c2408ac7bb1561037667987bb18450226010815f0055017e5be805f1dae2dea02ec40b0eae1e243ff840308e100860108cdb00422f9401080dd02c2017401b8089004201640548c470356378c37586ef0de228b437b86e91aae335c093806f19be07ac25d8de11b0a0e2c088c32d0f9e087c11d408980422f94010808901bb026405440898042058402c805d188e351466c405d804202a404b8b6280430084600805d0132022402e802102c200ec02c80dd16fe041c07c8de31ef21bbc51685190dd21c1c3ad84211a2a3e5c496806f016e1ffc26e81c303ba0a642ec84ec81bb025c02e40898042300402e802102c2025c044809900b2318c6a28d1a811300845bf405d81aa008602e8021012e061202ec0a700430854010816100ba022404c8097081611841248421168227e407c80eb01c238240a08b8307ea12ec495408980ba058402b840b08c2012c026842101f20374404891b01b604a40a5405d80420174516811080bb014c0b0804b07023ab43a480131f02052a010c05d1fbe00840ba805d80ba022408a873f09ca086c763812f1931045604481151a250176010805d011308540b081150042022404c80970a522d02044c19f16f60f841dc83f70952016462f80eb0625008610a80a700ae031408a8161070200847228053140e0132010c1b7011203ac0104115842a05840b7817500ba025c1ec8099076a0f845a080eb02a60fdc254811482df05bc12480c50096024c1ec835101b23ab40268e090e923914050829b085612d440785371b2e036a0bac097165d05c604c8b4082df0e040b041699612351455f416587b2054c2578445044a3c020b1c44b02923f620b0cffd00da057e04b8a8482bb0264015415b80e20f0c139415987663daa031c63100c5055e1d98f6b07c201442a683c90b29053e1f0851906ee163c7b78e68829b38246fa8f6b028213520a5c2131469050e03a845504c1030e06386ea8087030c021413b876e24a2099c7f7005503ee1ec817915f5016e22a807504c206bc02d40c787b21bdc3b480870926087c33880fa80870ed41f0804281870f8422a87670186031c09d4127927a0e6c26386810f6e380c32140c7898237da061c3b507c201d422a8127014a186463c876b04c605ec16487ab0522104c09980c70a36132c061413b89820ed41f08075027505063a4801d0026007c72284370a32209c03581ad045608d40f2860b0a65014602883b30a0e28ec1b44039807200dc595413b85ce04ce22a8075082611f2097c1fb1d2d04b604e8255047500161ef8004825707ec27f85c11f4e0edc2c3412183f613fc2e08fa70d0a38745e382071b4e3db208bc45b0f92210a08aceb301e9044e2758e64821f04a451a410d9e0a1be47854109824a066a081c3d9034904062258174802f005c71240ff8516057a031c0631e7503f60318e9081f73bdc01540f3845e00aa074c06304f90116205804481cf36c476140e3828e18641744063876e00aa00bc3e100550046031801b012e01cc00880db0fda04ac039817f01f2033c05380e31f02005c073866e81c704ac51a80e31f19004603680590292053c37c86fb0dd21fb438a870500da00e406780a71a4e027c0d08dc7037a0e3c00840e7828e04ac07282bf1ad2005c79040e587b6150c11081b312da021a071c3c304d217a42f78d34817f1584182401b96f6018c025801b017e07ec27f8fa71ff209da05fcb25017e0f741ed83b5150a2dfc29c8a2d16fa054c25086ff0dfa1e6c3cc85a707ee2e0c25485990ce63f0c24a40bf874a038200dc04b00c6006c592402f89fa3ea200dc01b02fe2a145a7802f07ba28b479b85a716fa12a45c18543044206cc25084350df22cd4105872d142202fc320402f969e03847f7802e817f2514331812d04120afc13c401b964a0ed40bf8571145a006c1ee83f70b4e12a45428b7f16fa2e0c21a85990ce62cd403a8a11017e03e459780eb1275006e5168b7f01c22a145be84a10df61d8c37486ff0f361be45a78f7502fe379407c8b2f01d6349c0f5801b170612d4189401b8e2a2df45978ee7166a2dbc0a983530a720f6c26580e3062603945b7857106ea15e400d8921124a39846bb401b96de0dd428885330c1a10fc00d40e58a720f6c2448742803715c41ba85110af214c429989351aea0ce43638e611dd2006c0ea8b5881c724dc07183730915038e499843f124503865428b6307022dba000c0011b39033e00080ce81bb00046db40db8002309a06cc00114b9035e0008b0281ab000468140c98002) (q (ReplayFast.packedGroup 6 0x2c3437b8d47043e00f41ea80611d46051c1a980c101d601bc0f583a5193a085c36e812d197500b60608a2d0102017c064808100be01846a28d1c802b005400b8cdd007a00b400a8cc0819303ec67e40b99a2e054461b402d9dca01e200ac01501720e04030802c817300546f186eb0dee02e406040c784423c0205ccaf3145a1284679402d81820ed43d7808102d10056016838101020d8400a83ad161900b60408361002a33dc01680c708161cfc6f186ef0e0e02e437586f70dea397c1a88af913ae1c0c06484e709d2111c224849e818f00b410a8cfa805b031c1d680c1025600b2063c08106c20054586808106c200541c08cf68183030403640c3895e11140a980cb0b023c02060ca030112397c05140959e26378a040c0990112028c11080810129028610a80d4812b0264047c0a301130074015408180d20f6c50187ce80d700745864069813201b2031c0670146018c06a808f01020132031c06b00c60234025858500d1018e031807280d7028c047804d00d60354040c08d027901ae035808d009501ae0318073011e013403480cd178a1a14210800101f2033c48d4069842228d2031c08d041a012a01fc01d00862b445848abf160e00fc0a9808900f1017e02e805f1cc60844320405f803a346c00e8b0b00b2318c015801702b2379425481070625017600e802b002e025c7888b7e80af007401580171d36025c5bf80990085008655f89e91611007610a8021012e007202ac21f02ad007600e8026804300741078072803b008404c801c8043015c00ec01d074a005a00ec04b002e0efc00e8e79029500760368017077e013405389c701b624340a54003889612ec31a8de11f4a1e240018d431e8d005e00b80a90132005c010805f0152290c522806b002e311c66c83d902a600745b180bd15d1007600b80970151005e02a802b0132005602a802b00be005400e83b70a32005a00ec01d00aa00ac02f802114ce29ac031401d802a0154516802a802b005402080550056017c0218545003a2afc6308059032601a4604401d80aa005400e804300be01f402e808100523d4437586f70a4a3dca040c05f0a8a0154015806980ea053c07e405d80be0f94584805d160d010e6318b0b0306346a00ec05f00aa00ac00a807d0042010c00e85451bf60a6a00ecd1b0f7630d200ac05500be008400a802b145a0f94271824900c5005e4138016802b017c722842b0e9200740098021002a0fec1ff8d5d01fa2dfc6318b0b1a3604dc1948d14805700ac06a4055842a015404c805680ab092402a835100be008404b89f9150a016429e8069166a206c5be806b945a018e3a4801f00c501a6010809700fa010c05289f900be018e1f287490a320534009806906ee374c70482350a66292415d860080ab0924025806301b601b402c80d906a2017c03e853d1036031404a80810d020f9428c80ff00aa34ec70283ab044e374c0fb81730692183470f84a70a5e17940354081809a014c0a480a11fc61e2437b8d43010208047e240958fda0082012c3d91b160092031c05f0a3200841f280d90fda014c09180a500da01240268e451ede10ac19480c508b63c9c060876b1abe16cc0778a491bd1017e02f80990945017e2518021012a017c06180df018e330467a8c55184601040998cf901a233c422584bb00c5034609d8211195d031e063802101a6336c60d80d119ae04ec1088ca481bf030c02f80950946037c6608c5518463d4437586f10dee350c6ab8a2d19e23f8c7a38cf9000e049a06fc0c7145a034c66b80d11835034e0208ea507022ac2061c05f01d2030c7bc405f812a128c03e80c300be318c6238c6118aa01041ec806101a600a475140d3876e151462383e1004201f403a804304c2110c22f845d18be01042a28a25144603cc2548db109e5017e0618095094601f4073802901a63bc437c86ed01be3d4402f40df80fa00a477886fd0e3e1be437680211ea2336c5228cd90272037c652852719bd039e061809509460f84010807d0086039c6608cf300ba33c2073c07509460f8402f804101ba15141db8f7104c2110c22f845d01e612a4073805d0606298c14040e794c2039a02fccdb19b2335c1db805e81bb01841ea8dc91a35010e03a83e100860ed422a854504c1034e06e8cc0818f311c1c08abe8187085404a40b18e02009204ac4a3012e038202ec35100b9017e257806107aa0d4c22281f51d4d017623f87690dee2f7c29b8164808b17940ef402586a23902010c0210056009402e80e917ca306c0228099188e05240698a2d19ad0116010805d01d2009460d8be5008a00ac2a28b6302b6025466b8c47035604a4537405d808a0094010854500560f841db8be519b229c460d814319ae14a40ae8c46808b2ba4012c02100560264022805f004a008402e80e917a600ec0158bd7026605245168c05017a2ff425d838b00c7018c7d2405f80be0096010805d008a00ac061809901d201dc01583b707c2151407c8a2d084204fc012810104c1009601288170fca02c440540c3804200ac04c802100ba030c09780c6820300ac2a2838101e612a40a78cf118aa040461140c3945a00aa02ec05d004200ac02280c317fe060c081c09917ad030e02e805f804205d4015405d808a008402f80c30842057402c802b076e0f842a280f900ba318468980eb02be) (ReplayFast.packedGroup 6 0x24ac070814508c63e7c7d189310736192417c80268027000c1b08461015e10841a8800b168200240068b8116fe14e41ed816313e627dc0008013170618d40f784e509d62d3c30d81fb1cf614d2009c449088e102c0578461098e26b44b08463028a07bc4d782d305e213a427382f7132216b44ca830905850036001801d16fd0026001800900ba2e02005c099000100260018a8500020024006800b02e100360018a85001a2df4000854316c600940b8400d80062a14001800101322d04004854304420f6c04286f90df61bf4380872d0e3e002c5b1835100760e04086876d16de2cd42218453025612a45a781b304161b841048b59013a0afc709811b023e2cba005c22107b6021437d86e90df21c1400080031d920e940178b2f00722d3c20280eb1441002600180591509000600080058006012a000c093009a001404783db0002112c04f814902161c5c37e80f500d9000600080da800b002c053400180160134006804d0016023c1ed8461000a029c05480010442150c1a8800900d9001600580a708b6013404783db0442150c03680cf00b200dc04286f91c720012006c0a7018a14a4036400980b2021437c87cb0011002e04780490026002c51a813500f60e64026800d002a029408c8f25057e051c0164015811e0354003820f01150036026800b146a0bbc009808f07b60054006809b01ae02cc02c83510a86043200ac00b146a012409a807b04ba0e64009824900e20224230807d014a0424792876b1a32059c06c82b7032e05ac30d8ecf008a0c12006c08f000e036a005c01304260352003c00700160f6c006800680270c8451a8c1500da013402c808f07b6088404286f90e2a38dc06d4007889614e41ed810d0e06001c38c8f46801f3eac0658788801b003c75c4009806e03ac002c72d0e0a02dc05a809d001a082415f82db021e0462001c003002a01b2001c0150026007c04c8abf00422c1c4f189df00122a9c1db80030a8608343dc821115a22ac456e807508b636bc0b681671a32049412e800503ae34cc05f81ce804328b4009401f9ffa00560ca80038012023c001801d002e026407b801f161600545358de5004634f467a86eb07aa1bdc02a87ce803f007c001c08f00060edc10a8d20800700246018b0d0042004c04783df1f3e28b46928d171a7a1bc46ab80291a42000c6f08c370716110c05e81471b5e0192014c08f025603b2010c021011d0056601801d1801004e014806d00262ba41d989e313be00245538215161602b40234013805200545848031160e01040098069157d00c67fe803115d20a24036803115d20ed44f189df00122a9c1ed803300c22bcc1ee805b022900ce0418e71028e1864558403180120412014c03100522824018807f014100c600a802900623b24054820d025631fa018c03500b20f6c00480a717fe37240814029805200540188033007a08341088c9904ca32da01ecd1307b60784619403380520d4402c8015006600f46d68c30806700c40148015006600f61ed85430162397a019c20d0422325c1328cb4806300c410a809901a900c610a8042805300c400a80c500122ffc1ed807d013202f40a38619005100c6018814702aa054c01980e30c32026406d40338012040c0534031802a0f6c05e402d81ca01ca010c09918c9005600a802100b234741ec80351b92319404c80a28043008404c808880430074021801f9e22005a00ac06b16162c3400a805f002e2c1c01f8031004100560358b0b02ba2c32009c079005a1baa004c05700120f640a980bd001202ac02b8b0d1bc61bac37b80c68013004c7fe80130156015c6f186eb0dee1bcc3718b0d07b62c244f189df002a03041db82210a8608341088087010a2b4456e814702920024558820913920afc09885b50a123d62009c0ab00260054060801f08a612a4019809519ba047468b4033803e03040958a2d08b1007e06080150156015c0758013015e020407c83dd01860fdc1da8421003e0e2c1ed8cdd1a42345c205873f125e155c2c4401f818200546f180c3015e004c1ee83f7076a108402b80eb010203e403b801f0c82051448d821d0345007e055805701d6016401e86ef0dd201bc0f586eb0dee1f3c10f80c1002a0f741fb8399076a00cc07a823b028e3b3c19f8343003e0c942528d111a3d007e06083b507321bdc0558057002a0f7400f8e5f0171007e271811b1a96007c1258d7280670304055805701d6016401e86ef0dd201bc0f586f11aae1c7c37586f7002600ca061c0c10156015c0758059007a378c37786e900de07ac3788d570e3e1bac37b8013095200ce0198111031d00ce1c583db1a3a33745168dc51a2d004e060801300660e9422c4033818601646a280568027030451680c1002a0f74064839d09fa004c0198378819301fc06040c39ffa033402340ab802a005c7888017003a299c0554057810213e404080f10256030200ac015010213e402b8015018202041d28c550702311a02bc081157e005600a83ad00ae01645794057807a01e437586f7002a0f6c397402d8ed21bdc1ed80c2802b005401e80d1005a0f5403080571b92347202bc03d003a3c4406e402d81a200b404080c900ae050401f40d1805a00540688cf7003a33d467880e902a2308a068c0d101823c4403fc3a500fd034601e80b900f21bac37786e90e0e))) (q (q (ReplayFast.packedGroup 4 0x1f40388e9500a61fb40904009800e025c0018b7f0002000c03e801b17023a6c00b400780e6000c04b8b4e8003001c04b8000800f00240068001000627d45bf8b8113f214e40058b4100262df45428529004a001c0078b2f16c62cd45ac831d00a1004e001800100262d8c1d28003169e000c004820f16fd004e001800916fe009c0018009003e2e0c0098b2f16fe005400c401f8006004c597801f080a0d440058b41001200345c083db16fe14e40118b3511460082011c44b1db23f8a010c003001200645bf401f8006004c597800b168200240068b8116fe14e400f8b830b3218d477687910f52044c2af8b4f09ca07ec1c68018803f000c0048b7f004e0004263800300262cbc1b0835107be00240068b8107b62dfc29c89f913ea013c00a8b590c7a39dc2258b3500ea0294542801f0eae02ec27280e103f614d4155860d1e86045a00fc6f7000600240068e5f1701005600084c707be000c0058b4113f200240068b8116fe27d403e8347002a001c59a401588b634640928a730ed6294c0b381d7046608ea009c351000600240068b8107b62dfc29c840b00261d043ab87890ffe1574237401380060d440058b41001200345c08b7f0a720f6c0b18b3506c211840578421081600041ef89f913ea004c2cc8b83098e2a1407c80eb1236) (ReplayFast.packedGroup 2 0xe5e480018002001c001809700a5000e03e80010006002400380110fd6190410980048013001c002801d012e028a003c005003a0004001807d00362e02002c005012e0014000800300fa006c5bd8b81013228b402f4005800a000402980890146000403e81bb00060042002c009000e035400280890002)) (q (ReplayFast.packedGroup 1 0xe04880018006001400580008007000c005821500110006004812b041a0002005c097000900060008ba28013000459240078002018a002c00100cd) (ReplayFast.packedGroup 0 0x6085400080910009000e001804b011a0002002c02b000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23764 : (runProg 6 (evenMask 217) (s23764,get4 s23764 0) p23764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [19] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h14 h21 h22 h24 h36 h38 h44 h68 h72 h85 h88 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4115,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z6100,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u121 Z2106 121),(R (R Z7275 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4428,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1382 91),(R Z6722 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2379,Z7525,Z2379,Z2379⟩,Z3245⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4710 u120 120),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R Z1550 u86 86),(R Z6858 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u116 Z2581 116),(R (R Z7798 u44 44) u108 108),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3390⟩,⟨⟨Z783,(R Z5568 u120 120),Z783,Z783⟩,⟨(R u36 Z1822 36),(R (R Z7020 u44 44) u108 108),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2821,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4166 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1164 21),Z6282,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2165 u108 108),Z7360,(R Z2165 u108 108),(R Z2165 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),Z4504,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u27 Z1400 27),(R Z6753 u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2429,Z7554,Z2429,Z2429⟩,Z3270⟩,⟨⟨Z701,Z4929,Z701,Z701⟩,⟨(R u91 Z1590 91),Z6891,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,(R (R Z7830 u44 44) u108 108),Z2639,Z2639⟩,Z3475⟩,⟨⟨Z815,(R Z5747 u120 120),Z815,Z815⟩,⟨(R u101 Z1895 101),Z7087,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2884 u24 24) u52 52),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6540,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2222,Z7434,Z2222,Z2222⟩,Z3182⟩,⟨⟨Z504,Z4548,Z504,Z504⟩,⟨(R u21 Z1455 21),(R Z6787 u68 68),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2463,(R (R Z7734 u44 44) u108 108),Z2463,Z2463⟩,Z3293⟩,⟨⟨Z721,(R (R Z5069 u14 14) u120 120),Z721,Z721⟩,⟨(R u88 Z1641 88),(R (R Z6939 u44 44) u108 108),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u37 Z2714 37),Z3575⟩,⟨⟨(R u22 Z896 22),(R Z5869 u120 120),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u101 Z1939 101),Z7147,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u121 Z2941 121),Z3860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4300 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1354,(R (R Z6630 u44 44) u108 108),Z1354,Z1354⟩,⟨Z2329,(R (R Z7469 u44 44) u108 108),Z2329,Z2329⟩,Z3203⟩,⟨⟨(R u91 Z555 91),(R Z4658 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u22 Z1511 22),(R Z6834 u68 68),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u121 Z2532 121),Z7754,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3321⟩,⟨⟨Z759,(R (R Z5161 u14 14) u120 120),Z759,Z759⟩,⟨Z1712,Z6993,Z1712,Z1712⟩,Z2784,Z3641⟩,⟨⟨(R u91 Z971 91),(R (R (R Z6003 u44 44) u68 68) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1987 101),Z7248,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2975 121),(R Z3903 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4134 u14 14),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z6190,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2134,(R (R Z7300 u44 44) u108 108),Z2134,Z2134⟩,(R u116 Z3089 116)⟩,⟨⟨(R u72 Z334 72),Z4452,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1387 91),(R Z6726 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2383,(R (R Z7532 u44 44) u108 108),Z2383,Z2383⟩,Z3252⟩,⟨⟨(R (R Z639 u5 5) u14 14),(R Z4718 u120 120),(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u27 Z1554 27),(R (R (R Z6864 u44 44) u68 68) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2585,Z7803,Z2585,Z2585⟩,Z3417⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z5601,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u37 Z1878 37),Z7029,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2830,Z3742⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4175 u14 14) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1182 88),Z6364,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R Z2169 u108 108),Z7371,(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z443 65),Z4520,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1421 91),(R Z6761 u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2435,Z7694,Z2435,Z2435⟩,Z3274⟩,⟨⟨Z705,(R Z5008 u120 120),Z705,Z705⟩,⟨(R u91 Z1597 91),Z6899,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2682 116),Z3512⟩,⟨⟨Z819,Z5751,Z819,Z819⟩,⟨(R u101 Z1899 101),Z7126,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2923 57),Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4246,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6550,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2284 37),Z7447,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3188⟩,⟨⟨Z509,Z4604,Z509,Z509⟩,⟨Z1483,(R Z6792 u68 68),Z1483,Z1483⟩,⟨Z2471,Z7739,Z2471,Z2471⟩,Z3300⟩,⟨⟨Z726,(R Z5116 u14 14),Z726,Z726⟩,⟨(R u88 Z1650 88),Z6948,(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u101 Z2734 101),Z3613⟩,⟨⟨Z924,(R Z5962 u68 68),Z924,Z924⟩,⟨(R u37 Z1959 37),(R (R Z7155 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2945 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4372,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1358,(R (R Z6643 u44 44) u108 108),Z1358,Z1358⟩,⟨(R Z2350 u38 38),Z7474,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3207⟩,⟨⟨Z570,Z4664,Z570,Z570⟩,⟨Z1527,(R (R (R Z6841 u44 44) u68 68) u108 108),Z1527,Z1527⟩,⟨Z2558,Z7766,Z2558,Z2558⟩,Z3353⟩,⟨⟨Z764,(R (R Z5187 u14 14) u120 120),Z764,Z764⟩,⟨(R Z1760 u100 100),Z6998,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2802 u86 86) u120 120),Z3663⟩,⟨⟨Z985,(R Z6018 u68 68),Z985,Z985⟩,⟨(R u101 Z1998 101),Z7252,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2979 121),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4144 u14 14),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z6214,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨Z2148,Z7318,Z2148,Z2148⟩,Z3105⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z4468,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u91 Z1392 91),(R Z6734 u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,Z7541,Z2404,Z2404⟩,Z3262⟩,⟨⟨Z647,Z4726,Z647,Z647⟩,⟨(R u27 Z1566 27),(R Z6869 u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,Z7811,Z2594,Z2594⟩,Z3436⟩,⟨⟨(R u72 Z805 72),(R Z5676 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u37 Z1885 37),Z7051,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2854 u120 120),Z3747⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u14 14),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1194,Z6494,Z1194,Z1194⟩,⟨(R Z2195 u44 44),(R (R Z7377 u44 44) u108 108),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z3158⟩,⟨⟨Z475,Z4528,Z475,Z475⟩,⟨(R u91 Z1425 91),(R (R (R Z6772 u44 44) u68 68) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2443,Z7699,Z2443,Z2443⟩,Z3278⟩,⟨⟨Z711,Z5027,Z711,Z711⟩,⟨Z1622,Z6915,Z1622,Z1622⟩,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3525⟩,⟨⟨Z826,(R Z5819 u120 120),Z826,Z826⟩,⟨(R u101 Z1904 101),Z7132,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2931 121),Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4264,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1329,Z6570,Z1329,Z1329⟩,⟨(R u101 Z2307 101),Z7452,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3195⟩,⟨⟨(R u27 Z522 27),Z4620,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1499 u85 85),(R (R (R Z6799 u44 44) u68 68) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2482 u108 108),Z7743,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3309⟩,⟨⟨Z732,(R Z5131 u14 14),Z732,Z732⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6953,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2753,Z3618⟩,⟨⟨(R Z932 u86 86),(R Z5986 u68 68),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u37 Z1969 37),Z7178,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57),Z3876⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4396,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1368 27),Z6654,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R (R Z2355 u14 14) u38 38),Z7512,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3211⟩,⟨⟨(R Z590 u44 44),Z4672,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1536,(R Z6847 u68 68),Z1536,Z1536⟩,⟨(R u116 Z2570 116),(R (R Z7776 u44 44) u108 108),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3376⟩,⟨⟨Z770,Z5257,Z770,Z770⟩,⟨Z1765,Z7003,Z1765,Z1765⟩,Z2806,Z3690⟩,⟨⟨(R (R Z1015 u24 24) u52 52),Z6064,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨(R u36 Z2028 36),(R (R Z7258 u44 44) u108 108),(R u36 Z2028 36),(R u36 Z2028 36)⟩,(R u57 (R u27 Z3003 27) 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4156 u14 14),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1113 22),Z6257,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2161,Z7354,Z2161,Z2161⟩,(R u57 Z3118 57)⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z4488,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u27 Z1396 27),(R Z6743 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,(R (R Z7547 u44 44) u108 108),Z2415,Z2415⟩,Z3266⟩,⟨⟨Z669,(R Z4908 u14 14),Z669,Z669⟩,⟨(R u91 Z1580 91),(R Z6875 u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2626 116),(R (R Z7822 u44 44) u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3449⟩,⟨⟨Z810,(R Z5734 u120 120),Z810,Z810⟩,⟨(R u101 Z1891 101),Z7072,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2861,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4206,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z6510,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2217 u108 108),(R (R Z7382 u44 44) u108 108),(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3174⟩,⟨⟨(R Z484 u14 14),(R Z4540 u120 120),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u91 Z1429 91),(R Z6777 u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2450,(R (R Z7715 u44 44) u108 108),Z2450,Z2450⟩,Z3282⟩,⟨⟨Z716,Z5041,Z716,Z716⟩,⟨(R Z1630 u24 24),Z6930,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u37 Z2703 37),Z3569⟩,⟨⟨(R Z878 u85 85),(R Z5849 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 Z1935 101),(R (R Z7138 u44 44) u108 108),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2935 121),Z3839⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4286,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1347,Z6596,Z1347,Z1347⟩,⟨(R u101 Z2316 101),Z7462,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3199⟩,⟨⟨(R u91 Z546 91),Z4644,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1504,(R Z6829 u68 68),Z1504,Z1504⟩,⟨(R Z2486 u108 108),(R (R Z7749 u44 44) u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R Z3315 u120 120)⟩,⟨⟨Z751,(R (R Z5144 u14 14) u120 120),Z751,Z751⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6985 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u22 Z2766 22),Z3633⟩,⟨⟨Z936,(R Z5996 u68 68),Z936,Z936⟩,⟨(R u37 Z1973 37),Z7204,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2955 57),Z3883⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z4412,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u91 Z1378 91),(R Z6715 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,Z7520,Z2374,Z2374⟩,Z3234⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4692,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1545,(R Z6853 u68 68),Z1545,Z1545⟩,⟨Z2577,(R (R Z7781 u44 44) u108 108),Z2577,Z2577⟩,Z3384⟩,⟨⟨Z774,Z5312,Z774,Z774⟩,⟨(R Z1813 u100 100),Z7014,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2811,Z3696⟩,⟨⟨(R u88 Z1026 88),(R (R Z6076 u44 44) u108 108),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u57 Z2067 57),Z7267,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4107 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4116,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u22 (R u21 Z1046 21) 22),Z6130,(R u22 (R u21 Z1046 21) 22),(R u22 (R u21 Z1046 21) 22)⟩,⟨Z2112,(R (R Z7276 u44 44) u108 108),Z2112,Z2112⟩,(R Z3074 u52 52)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4436,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1383 91),(R Z6723 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2380,Z7528,Z2380,Z2380⟩,Z3246⟩,⟨⟨Z618,(R Z4712 u120 120),Z618,Z618⟩,⟨(R Z1551 u86 86),(R Z6860 u68 68),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u116 Z2582 116),(R (R Z7800 u44 44) u108 108),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3412⟩,⟨⟨Z784,Z5571,Z784,Z784⟩,⟨(R u36 Z1825 36),(R (R Z7021 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2824,Z3718⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4168 u14 14),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z6322 u44 44) u108 108),Z1167,Z1167⟩,⟨(R Z2166 u108 108),(R (R Z7363 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z424 1),Z4506,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1401 27),(R Z6754 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2430,Z7688,Z2430,Z2430⟩,Z3271⟩,⟨⟨Z702,(R Z4933 u120 120),Z702,Z702⟩,⟨(R u91 Z1591 91),Z6893,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2646,(R (R Z7831 u44 44) u108 108),Z2646,Z2646⟩,Z3508⟩,⟨⟨Z816,(R Z5748 u120 120),Z816,Z816⟩,⟨(R u101 Z1896 101),(R (R Z7088 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2885 u24 24) u52 52),Z3776⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4238 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6542 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2276,(R (R Z7437 u44 44) u108 108),Z2276,Z2276⟩,Z3184⟩,⟨⟨Z506,Z4552,Z506,Z506⟩,⟨Z1470,(R Z6788 u68 68),Z1470,Z1470⟩,⟨Z2464,Z7735,Z2464,Z2464⟩,Z3294⟩,⟨⟨Z722,(R Z5072 u14 14),Z722,Z722⟩,⟨(R u88 Z1643 88),Z6941,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u37 (R u21 Z2716 21) 37),Z3578⟩,⟨⟨Z898,(R Z5870 u120 120),Z898,Z898⟩,⟨(R u101 Z1940 101),Z7150,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2942 121),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4304,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1355,(R (R Z6634 u44 44) u108 108),Z1355,Z1355⟩,⟨Z2332,(R (R Z7471 u44 44) u108 108),Z2332,Z2332⟩,Z3204⟩,⟨⟨(R u91 Z557 91),(R Z4659 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1513,(R Z6837 u68 68),Z1513,Z1513⟩,⟨Z2537,Z7756,Z2537,Z2537⟩,Z3326⟩,⟨⟨Z760,(R (R Z5174 u14 14) u120 120),Z760,Z760⟩,⟨(R u36 Z1726 36),(R (R Z6994 u44 44) u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2796,Z3645⟩,⟨⟨(R u91 Z973 91),(R (R (R Z6004 u44 44) u68 68) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1995 101),Z7249,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4138 u14 14),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z6194,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨Z2135,Z7310,Z2135,Z2135⟩,(R u116 Z3093 116)⟩,⟨⟨Z352,(R Z4456 u120 120),Z352,Z352⟩,⟨(R u91 Z1388 91),(R Z6728 u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,Z7533,Z2388,Z2388⟩,Z3258⟩,⟨⟨(R (R Z640 u5 5) u14 14),(R Z4720 u120 120),(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u27 Z1558 27),(R (R (R Z6866 u44 44) u68 68) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2586,Z7806,Z2586,Z2586⟩,Z3420⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z5606,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u37 Z1879 37),Z7043,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2831,Z3743⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4176 u14 14) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1183 88),Z6369,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2170,Z7372,Z2170,Z2170⟩,(R u121 Z3149 121)⟩,⟨⟨(R u65 Z450 65),Z4524,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),(R Z6762 u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2437,Z7695,Z2437,Z2437⟩,Z3275⟩,⟨⟨Z706,Z5022,Z706,Z706⟩,⟨(R u91 Z1598 91),Z6903,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2688 116),Z3515⟩,⟨⟨(R u72 Z820 72),Z5752,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u101 Z1901 101),Z7128,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2924 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6552,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2285 37),Z7448,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3192⟩,⟨⟨Z510,(R Z4608 u120 120),Z510,Z510⟩,⟨(R Z1494 u85 85),(R Z6795 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2475,Z7740,Z2475,Z2475⟩,Z3302⟩,⟨⟨Z728,(R Z5120 u14 14),Z728,Z728⟩,⟨(R u88 Z1652 88),Z6949,(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R u101 Z2738 101),Z3614⟩,⟨⟨Z929,(R Z5966 u68 68),Z929,Z929⟩,⟨(R u37 Z1960 37),(R (R Z7156 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2947 57),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4376,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1362 27),(R (R Z6644 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R (R Z2351 u14 14) u38 38),Z7478,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,Z3208⟩,⟨⟨Z576,Z4668,Z576,Z576⟩,⟨Z1529,(R Z6843 u68 68),Z1529,Z1529⟩,⟨Z2560,(R (R Z7769 u44 44) u108 108),Z2560,Z2560⟩,Z3372⟩,⟨⟨Z765,(R (R Z5188 u14 14) u120 120),Z765,Z765⟩,⟨(R Z1761 u100 100),Z6999,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2803 u86 86) u120 120),Z3666⟩,⟨⟨Z989,(R Z6021 u68 68),Z989,Z989⟩,⟨(R u101 Z1999 101),Z7254,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z6222,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨Z2150,Z7343,Z2150,Z2150⟩,(R u57 Z3106 57)⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z4470,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u91 Z1393 91),(R Z6737 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2406,Z7543,Z2406,Z2406⟩,Z3263⟩,⟨⟨Z665,Z4728,Z665,Z665⟩,⟨(R u27 Z1570 27),(R Z6871 u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2618 u52 52),(R (R Z7818 u44 44) u108 108),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3441⟩,⟨⟨Z806,(R Z5689 u120 120),Z806,Z806⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7058,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2855 u120 120),Z3749⟩⟩,⟨⟨⟨Z35,(R Z4184 u14 14),Z35,Z35⟩,⟨(R Z1200 u85 85),Z6496,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2207,(R (R Z7378 u44 44) u108 108),Z2207,Z2207⟩,Z3166⟩,⟨⟨(R Z480 u14 14),Z4532,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u91 Z1426 91),(R Z6773 u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2444,(R (R Z7705 u44 44) u108 108),Z2444,Z2444⟩,Z3279⟩,⟨⟨Z713,(R Z5032 u120 120),Z713,Z713⟩,⟨Z1625,Z6924,Z1625,Z1625⟩,(R (R u116 (R Z2698 u100 100) 116) u120 120),Z3564⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5843 u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u101 Z1932 101),Z7134,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2932 121),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4268,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1330,Z6572,Z1330,Z1330⟩,⟨(R u101 Z2310 101),Z7453,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3196⟩,⟨⟨(R u27 Z531 27),Z4632,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1500,(R Z6800 u68 68),Z1500,Z1500⟩,⟨(R Z2483 u108 108),Z7745,(R Z2483 u108 108),(R Z2483 u108 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z733,(R (R Z5134 u14 14) u120 120),Z733,Z733⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6957,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2755,Z3619⟩,⟨⟨Z933,(R Z5990 u68 68),Z933,Z933⟩,⟨(R u37 Z1970 37),(R (R Z7181 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57),Z3879⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4400,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1371 27),Z6678,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2367,Z7513,Z2367,Z2367⟩,Z3219⟩,⟨⟨Z592,(R Z4680 u120 120),Z592,Z592⟩,⟨Z1538,(R (R (R Z6849 u44 44) u68 68) u108 108),Z1538,Z1538⟩,⟨(R u116 Z2571 116),(R (R Z7777 u44 44) u108 108),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3378⟩,⟨⟨Z771,Z5261,Z771,Z771⟩,⟨(R u36 Z1773 36),(R (R Z7009 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2807,Z3691⟩,⟨⟨(R u88 Z1016 88),(R (R Z6073 u44 44) u108 108),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z2035 u8 8) u38 38),Z7260,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 (R u27 Z3012 27) 57),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1114 22),(R (R Z6266 u44 44) u108 108),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2162,(R (R Z7355 u44 44) u108 108),Z2162,Z2162⟩,(R u57 Z3123 57)⟩,⟨⟨(R u72 (R Z401 u68 68) 72),Z4492,(R u72 (R Z401 u68 68) 72),(R u72 (R Z401 u68 68) 72)⟩,⟨(R u27 Z1397 27),(R Z6745 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,(R (R Z7549 u44 44) u108 108),Z2418,Z2418⟩,Z3267⟩,⟨⟨Z670,(R Z4912 u14 14),Z670,Z670⟩,⟨(R u91 Z1584 91),(R Z6876 u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2627 116),(R (R Z7824 u44 44) u108 108),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3469⟩,⟨⟨(R u72 Z811 72),Z5735,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u101 Z1892 101),Z7074,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2862,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4210,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z6514,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,⟨(R Z2219 u108 108),Z7401,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3175⟩,⟨⟨(R Z485 u14 14),Z4542,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u91 Z1430 91),(R Z6782 u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2451,(R (R Z7716 u44 44) u108 108),Z2451,Z2451⟩,Z3283⟩,⟨⟨Z717,(R Z5053 u120 120),Z717,Z717⟩,⟨(R Z1631 u24 24),Z6932,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u37 Z2708 37),Z3570⟩,⟨⟨Z883,Z5850,Z883,Z883⟩,⟨(R u101 Z1936 101),Z7140,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u121 Z2937 121),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4288,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1348,(R (R Z6602 u44 44) u108 108),Z1348,Z1348⟩,⟨(R u101 Z2317 101),Z7463,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3200⟩,⟨⟨(R u91 Z548 91),Z4646,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u22 Z1505 22),(R Z6830 u68 68),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R Z2487 u108 108),(R (R Z7751 u44 44) u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,(R Z3316 u120 120)⟩,⟨⟨Z753,(R Z5146 u14 14),Z753,Z753⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6986,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u22 Z2768 22),Z3635⟩,⟨⟨(R u27 Z941 27),(R Z6000 u68 68),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1974 37),Z7205,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2956 57),Z3884⟩⟩,⟨⟨⟨(R Z298 u86 86),Z4414,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u91 Z1379 91),(R Z6716 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,Z7522,Z2376,Z2376⟩,Z3239⟩,⟨⟨(R Z614 u108 108),(R Z4696 u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1547 u86 86),(R Z6854 u68 68),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u116 Z2578 116),Z7784,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3385⟩,⟨⟨Z775,Z5366,Z775,Z775⟩,⟨(R Z1814 u100 100),(R (R Z7016 u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2813,Z3707⟩,⟨⟨(R u116 (R u88 Z1028 88) 116),Z6081,(R u116 (R u88 Z1028 88) 116),(R u116 (R u88 Z1028 88) 116)⟩,⟨(R u121 Z2093 121),Z7270,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4108 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4122 u14 14),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 (R u21 Z1047 21) 22),(R (R Z6141 u44 44) u108 108),(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨Z2117,(R (R Z7277 u44 44) u108 108),Z2117,Z2117⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4444,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1384 91),(R (R (R Z6724 u44 44) u68 68) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2381,Z7529,Z2381,Z2381⟩,Z3247⟩,⟨⟨Z631,(R Z4714 u120 120),Z631,Z631⟩,⟨(R Z1552 u86 86),(R Z6861 u68 68),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u116 Z2583 116),(R (R Z7801 u44 44) u108 108),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3413⟩,⟨⟨Z787,Z5587,Z787,Z787⟩,⟨(R u36 Z1831 36),Z7022,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2827,Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4172 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1180 88),(R (R Z6324 u44 44) u108 108),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2167 u108 108),Z7365,(R Z2167 u108 108),(R Z2167 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u65 Z437 65),Z4508,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1402 27),(R Z6755 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,(R (R Z7690 u44 44) u108 108),Z2432,Z2432⟩,Z3272⟩,⟨⟨Z703,Z4936,Z703,Z703⟩,⟨(R u91 Z1592 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2675 116),(R (R Z7832 u44 44) u108 108),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3509⟩,⟨⟨(R u72 Z817 72),(R Z5749 u120 120),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u101 Z1897 101),Z7118,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2915 57),Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4240 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6544 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2278 37),Z7445,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3186⟩,⟨⟨Z507,Z4596,Z507,Z507⟩,⟨Z1476,(R Z6790 u68 68),Z1476,Z1476⟩,⟨Z2465,Z7736,Z2465,Z2465⟩,Z3296⟩,⟨⟨Z723,(R Z5076 u14 14),Z723,Z723⟩,⟨(R u88 Z1646 88),Z6943,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u101 Z2729 101),Z3591⟩,⟨⟨(R u22 Z901 22),(R Z5871 u120 120),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u101 Z1941 101),(R (R Z7152 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2943 121),Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4308,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1356,(R (R Z6641 u44 44) u108 108),Z1356,Z1356⟩,⟨Z2335,(R (R Z7472 u44 44) u108 108),Z2335,Z2335⟩,Z3205⟩,⟨⟨Z560,(R Z4660 u120 120),Z560,Z560⟩,⟨(R u22 Z1515 22),(R Z6839 u68 68),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2541,Z7757,Z2541,Z2541⟩,Z3339⟩,⟨⟨Z761,(R Z5175 u14 14),Z761,Z761⟩,⟨(R Z1737 u38 38),Z6995,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2800 u120 120),Z3656⟩,⟨⟨(R u91 Z979 91),(R Z6006 u68 68),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1996 101),(R (R Z7250 u44 44) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2977 121),(R Z4050 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4140 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u22 (R u21 Z1101 21) 22),(R (R Z6206 u44 44) u108 108),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R Z2138 u44 44),Z7312,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z4460,(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1389 91),(R Z6729 u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R (R Z7539 u44 44) u108 108),Z2401,Z2401⟩,Z3259⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4722,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨(R u27 Z1559 27),(R (R (R Z6867 u44 44) u68 68) u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2587,Z7807,Z2587,Z2587⟩,Z3432⟩,⟨⟨(R (R Z801 u8 8) u14 14),(R Z5634 u120 120),(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u37 Z1880 37),Z7045,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2850,Z3745⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4178 u14 14),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1184 88),(R (R Z6374 u44 44) u108 108),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2193 u44 44),Z7374,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z455,Z4526,Z455,Z455⟩,⟨(R u91 Z1423 91),(R Z6768 u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2438,Z7696,Z2438,Z2438⟩,Z3276⟩,⟨⟨Z707,Z5024,Z707,Z707⟩,⟨Z1606,Z6909,Z1606,Z1606⟩,(R (R u116 (R Z2694 u100 100) 116) u120 120),Z3519⟩,⟨⟨(R u72 Z821 72),(R Z5798 u120 120),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u101 Z1902 101),Z7129,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2929 57),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4250,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z6558,Z1307,Z1307⟩,⟨(R u37 Z2291 37),Z7450,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3193⟩,⟨⟨Z511,Z4612,Z511,Z511⟩,⟨(R Z1495 u85 85),(R Z6796 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2477,(R (R Z7741 u44 44) u108 108),Z2477,Z2477⟩,Z3303⟩,⟨⟨Z729,(R (R Z5123 u14 14) u120 120),Z729,Z729⟩,⟨Z1655,Z6950,Z1655,Z1655⟩,(R u101 Z2740 101),Z3615⟩,⟨⟨(R Z930 u86 86),(R Z5974 u68 68),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u37 Z1961 37),(R (R Z7157 u44 44) u108 108),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2948 57),Z3874⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4380,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u27 Z1363 27),(R (R Z6646 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2353 u14 14) u38 38),Z7481,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3209⟩,⟨⟨Z582,Z4670,Z582,Z582⟩,⟨Z1532,(R Z6845 u68 68),Z1532,Z1532⟩,⟨(R Z2563 u52 52),Z7770,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3373⟩,⟨⟨Z766,(R (R Z5189 u14 14) u120 120),Z766,Z766⟩,⟨(R Z1762 u100 100),Z7001,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2804 u86 86),Z3670⟩,⟨⟨(R (R Z1011 u24 24) u52 52),(R Z6023 u68 68),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨(R u101 Z2000 101),Z7255,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2981 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4148 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z6224,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨Z2152,(R (R Z7346 u44 44) u108 108),Z2152,Z2152⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z394 72),Z4472,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨Z1394,(R (R (R Z6741 u44 44) u68 68) u108 108),Z1394,Z1394⟩,⟨Z2407,Z7544,Z2407,Z2407⟩,Z3264⟩,⟨⟨Z666,Z4730,Z666,Z666⟩,⟨(R u27 Z1571 27),(R Z6872 u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2621 116),(R (R Z7820 u44 44) u108 108),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3443⟩,⟨⟨(R u72 Z808 72),(R Z5721 u120 120),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u101 Z1889 101),Z7060,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2856 u120 120),Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4186 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R (R Z6506 u44 44) u108 108),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2211,(R (R Z7380 u44 44) u108 108),Z2211,Z2211⟩,Z3172⟩,⟨⟨(R Z481 u14 14),Z4536,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u91 Z1427 91),(R Z6774 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2445,(R (R Z7712 u44 44) u108 108),Z2445,Z2445⟩,Z3280⟩,⟨⟨Z714,Z5035,Z714,Z714⟩,⟨(R Z1627 u24 24),(R (R Z6925 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R u116 (R Z2699 u100 100) 116) u120 120),Z3566⟩,⟨⟨(R u65 Z859 65),(R Z5847 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1933 101),Z7135,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2933 121),Z3835⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4272,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1331,(R (R Z6574 u44 44) u108 108),Z1331,Z1331⟩,⟨(R u101 Z2311 101),(R (R Z7454 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3197⟩,⟨⟨(R u91 Z541 91),(R Z4636 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1501,(R Z6801 u68 68),Z1501,Z1501⟩,⟨(R Z2484 u108 108),Z7746,(R Z2484 u108 108),(R Z2484 u108 108)⟩,(R Z3312 u120 120)⟩,⟨⟨Z739,(R Z5137 u14 14),Z739,Z739⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6982,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u22 Z2762 22),Z3620⟩,⟨⟨(R Z934 u86 86),(R Z5994 u68 68),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1971 37),Z7192,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57),Z3880⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4404,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1372 27),(R Z6713 u68 68),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2368,(R (R Z7515 u44 44) u108 108),Z2368,Z2368⟩,Z3220⟩,⟨⟨Z603,Z4684,Z603,Z603⟩,⟨Z1539,(R Z6850 u68 68),Z1539,Z1539⟩,⟨Z2573,(R (R Z7779 u44 44) u108 108),Z2573,Z2573⟩,Z3380⟩,⟨⟨Z772,(R Z5294 u120 120),Z772,Z772⟩,⟨Z1791,Z7010,Z1791,Z1791⟩,Z2808,Z3692⟩,⟨⟨(R u116 Z1019 116),(R (R Z6074 u44 44) u108 108),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u72 Z2052 72),(R (R Z7265 u44 44) u108 108),(R u72 Z2052 72),(R u72 Z2052 72)⟩,(R u57 (R u27 Z3014 27) 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4163 u14 14),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1115 22),(R (R Z6268 u44 44) u108 108),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2163,Z7357,Z2163,Z2163⟩,(R u121 Z3132 121)⟩,⟨⟨Z406,(R Z4498 u120 120),Z406,Z406⟩,⟨(R u27 Z1398 27),(R Z6746 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,(R (R Z7550 u44 44) u108 108),Z2420,Z2420⟩,Z3268⟩,⟨⟨Z698,(R Z4914 u14 14),Z698,Z698⟩,⟨(R u91 Z1585 91),(R Z6877 u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2630 116),(R (R Z7825 u44 44) u108 108),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3470⟩,⟨⟨(R u72 Z812 72),Z5736,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u101 Z1893 101),(R (R Z7075 u44 44) u108 108),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2867,Z3757⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4226,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6536,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2220 u108 108),(R (R Z7404 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3178⟩,⟨⟨Z497,Z4544,Z497,Z497⟩,⟨Z1446,(R Z6783 u68 68),Z1446,Z1446⟩,⟨Z2455,(R (R Z7717 u44 44) u108 108),Z2455,Z2455⟩,Z3284⟩,⟨⟨Z718,(R Z5061 u14 14),Z718,Z718⟩,⟨(R Z1632 u24 24),Z6936,(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u37 (R u21 Z2710 21) 37),Z3572⟩,⟨⟨Z885,Z5851,Z885,Z885⟩,⟨(R u101 Z1937 101),(R (R Z7145 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2939 121),Z3858⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4292,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1350,(R (R Z6604 u44 44) u108 108),Z1350,Z1350⟩,⟨(R u101 Z2320 101),Z7467,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3201⟩,⟨⟨(R u91 Z550 91),Z4648,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1507,(R (R (R Z6832 u44 44) u68 68) u108 108),Z1507,Z1507⟩,⟨(R u57 Z2490 57),(R (R Z7752 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3317⟩,⟨⟨Z754,(R Z5147 u14 14),Z754,Z754⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6990,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u22 Z2771 22),Z3637⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6001 u44 44) u68 68) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1985 101),Z7238,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2973 121),Z3885⟩⟩,⟨⟨⟨Z300,Z4416,Z300,Z300⟩,⟨(R u91 Z1380 91),(R Z6720 u68 68),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2377,Z7523,Z2377,Z2377⟩,Z3240⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4704,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R Z1548 u86 86),(R (R (R Z6856 u44 44) u68 68) u108 108),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u116 Z2579 116),Z7789,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3386⟩,⟨⟨Z776,(R Z5399 u120 120),Z776,Z776⟩,⟨Z1817,(R (R Z7017 u44 44) u108 108),Z1817,Z1817⟩,Z2814,Z3713⟩,⟨⟨(R u116 Z1030 116),Z6084,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u121 Z2096 121),(R (R Z7272 u44 44) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3040 91) 121),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4126 u14 14),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 (R u21 Z1051 21) 22),(R (R Z6142 u44 44) u108 108),(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨Z2122,Z7278,Z2122,Z2122⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4448,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1385 91),(R Z6725 u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z7530,Z2382,Z2382⟩,Z3251⟩,⟨⟨Z634,(R Z4716 u120 120),Z634,Z634⟩,⟨Z1553,(R (R (R Z6863 u44 44) u68 68) u108 108),Z1553,Z1553⟩,⟨Z2584,(R (R Z7802 u44 44) u108 108),Z2584,Z2584⟩,Z3415⟩,⟨⟨Z796,Z5596,Z796,Z796⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z7024,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2829,Z3722⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4174 u14 14) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1181 88),Z6362,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2168,(R (R Z7370 u44 44) u108 108),Z2168,Z2168⟩,(R u121 Z3143 121)⟩,⟨⟨(R u65 Z441 65),Z4512,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1403 27),(R (R (R Z6757 u44 44) u68 68) u108 108),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,Z7691,Z2434,Z2434⟩,Z3273⟩,⟨⟨Z704,(R Z4987 u120 120),Z704,Z704⟩,⟨(R u91 Z1596 91),Z6896,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2677 116),Z7836,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3510⟩,⟨⟨(R u72 Z818 72),Z5750,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 Z1898 101),(R (R Z7121 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2917 57),Z3811⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4244,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6546,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2281 37),(R (R Z7446 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3187⟩,⟨⟨Z508,Z4600,Z508,Z508⟩,⟨Z1477,(R Z6791 u68 68),Z1477,Z1477⟩,⟨Z2469,Z7738,Z2469,Z2469⟩,Z3297⟩,⟨⟨Z724,(R Z5108 u14 14),Z724,Z724⟩,⟨(R u88 Z1647 88),Z6944,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u101 Z2732 101),Z3593⟩,⟨⟨Z918,Z5872,Z918,Z918⟩,⟨Z1957,(R (R Z7153 u44 44) u108 108),Z1957,Z1957⟩,(R u121 Z2944 121),Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4312,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1357,(R (R Z6642 u44 44) u108 108),Z1357,Z1357⟩,⟨Z2341,(R (R Z7473 u44 44) u108 108),Z2341,Z2341⟩,Z3206⟩,⟨⟨Z565,Z4662,Z565,Z565⟩,⟨(R u22 Z1518 22),(R Z6840 u68 68),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2547,Z7761,Z2547,Z2547⟩,Z3341⟩,⟨⟨Z763,(R Z5177 u14 14),Z763,Z763⟩,⟨(R Z1759 u100 100),Z6996,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2801 u86 86) u120 120),Z3661⟩,⟨⟨(R u91 Z980 91),(R Z6010 u68 68),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1997 101),Z7251,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2978 121),(R Z4052 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4142 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z6210,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R Z2141 u44 44),(R (R Z7313 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z4464,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u91 Z1390 91),(R Z6733 u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2403,Z7540,Z2403,Z2403⟩,Z3260⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4724,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u27 Z1560 27),(R (R (R Z6868 u44 44) u68 68) u108 108),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2592,Z7810,Z2592,Z2592⟩,Z3434⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z5661,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u37 Z1882 37),(R (R Z7046 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2853 u120 120),Z3746⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4180 u14 14),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1193,Z6378,Z1193,Z1193⟩,⟨(R Z2194 u44 44),Z7375,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3155⟩,⟨⟨Z459,Z4527,Z459,Z459⟩,⟨(R u91 Z1424 91),(R Z6769 u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2439,(R (R Z7698 u44 44) u108 108),Z2439,Z2439⟩,Z3277⟩,⟨⟨Z709,(R Z5025 u120 120),Z709,Z709⟩,⟨Z1618,(R (R Z6910 u44 44) u108 108),Z1618,Z1618⟩,(R (R u116 Z2695 116) u120 120),Z3524⟩,⟨⟨(R u72 Z823 72),(R Z5812 u120 120),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u101 Z1903 101),(R (R Z7130 u44 44) u108 108),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2930 121),Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4260,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1324,Z6564,Z1324,Z1324⟩,⟨(R u101 Z2304 101),Z7451,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3194⟩,⟨⟨(R u27 Z518 27),Z4616,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),(R Z6798 u68 68),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2481,Z7742,Z2481,Z2481⟩,Z3306⟩,⟨⟨Z731,(R Z5127 u14 14),Z731,Z731⟩,⟨Z1659,(R (R Z6952 u44 44) u108 108),Z1659,Z1659⟩,(R Z2748 u85 85),Z3616⟩,⟨⟨(R Z931 u86 86),(R Z5985 u68 68),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u37 Z1962 37),Z7165,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2949 57),Z3875⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4388,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1367 27),(R (R Z6650 u44 44) u108 108),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R (R Z2354 u14 14) u38 38),Z7482,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,Z3210⟩,⟨⟨(R Z589 u44 44),Z4671,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1533,(R Z6846 u68 68),Z1533,Z1533⟩,⟨(R u116 Z2568 116),Z7773,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3375⟩,⟨⟨Z768,(R Z5191 u14 14),Z768,Z768⟩,⟨Z1763,(R (R Z7002 u44 44) u108 108),Z1763,Z1763⟩,(R (R Z2805 u86 86) u120 120),Z3689⟩,⟨⟨(R (R Z1014 u24 24) u52 52),Z6062,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z2011,Z7256,Z2011,Z2011⟩,(R u121 Z2982 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4154 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1112 22),Z6254,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2160,Z7353,Z2160,Z2160⟩,(R u57 Z3117 57)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z4480,(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1395 27),(R Z6742 u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,(R (R Z7546 u44 44) u108 108),Z2414,Z2414⟩,Z3265⟩,⟨⟨Z668,Z4732,Z668,Z668⟩,⟨(R u27 Z1572 27),(R Z6873 u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2623 116),(R (R Z7821 u44 44) u108 108),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3446⟩,⟨⟨Z809,Z5732,Z809,Z809⟩,⟨(R u101 Z1890 101),(R (R Z7061 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2857 u120 120),Z3752⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4188 u14 14),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R (R Z6508 u44 44) u108 108),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2214,(R (R Z7381 u44 44) u108 108),Z2214,Z2214⟩,Z3173⟩,⟨⟨(R Z482 u14 14),(R Z4538 u120 120),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u91 Z1428 91),(R Z6776 u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2449,(R (R Z7713 u44 44) u108 108),Z2449,Z2449⟩,Z3281⟩,⟨⟨Z715,(R Z5038 u120 120),Z715,Z715⟩,⟨(R Z1628 u24 24),Z6927,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2700,Z3568⟩,⟨⟨(R u65 Z866 65),(R Z5848 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 Z1934 101),Z7136,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2934 121),Z3837⟩⟩,⟨⟨⟨Z88,Z4280,Z88,Z88⟩,⟨Z1344,Z6584,Z1344,Z1344⟩,⟨(R u101 Z2313 101),(R (R Z7461 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3198⟩,⟨⟨(R u91 Z544 91),Z4642,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u22 Z1502 22),(R Z6803 u68 68),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2485,(R (R Z7748 u44 44) u108 108),Z2485,Z2485⟩,(R Z3314 u120 120)⟩,⟨⟨Z742,(R Z5141 u14 14),Z742,Z742⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6983,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2764,Z3632⟩,⟨⟨(R Z935 u86 86),(R Z5995 u68 68),(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1972 37),(R (R Z7195 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57),Z3881⟩⟩,⟨⟨⟨Z247,(R Z4408 u120 120),Z247,Z247⟩,⟨(R u27 Z1377 27),(R Z6714 u68 68),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,Z7519,Z2371,Z2371⟩,Z3233⟩,⟨⟨(R Z612 u68 68),Z4688,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1542,(R Z6851 u68 68),Z1542,Z1542⟩,⟨Z2574,(R (R Z7780 u44 44) u108 108),Z2574,Z2574⟩,Z3382⟩,⟨⟨Z773,Z5297,Z773,Z773⟩,⟨(R Z1812 u100 100),Z7011,(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2810,Z3694⟩,⟨⟨(R u116 (R u88 Z1022 88) 116),(R (R Z6075 u44 44) u108 108),(R u116 (R u88 Z1022 88) 116),(R u116 (R u88 Z1022 88) 116)⟩,⟨(R (R Z2058 u100 100) u120 120),Z7266,(R (R Z2058 u100 100) u120 120),(R (R Z2058 u100 100) u120 120)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4106 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4164 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z6270,Z1148,Z1148⟩,⟨(R Z2164 u108 108),Z7359,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z411 1),(R Z4500 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1399 27),(R Z6750 u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,(R (R Z7551 u44 44) u108 108),Z2427,Z2427⟩,Z3269⟩,⟨⟨Z700,(R (R Z4917 u14 14) u120 120),Z700,Z700⟩,⟨(R u91 Z1586 91),(R Z6881 u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R (R Z7826 u44 44) u108 108),Z2632,Z2632⟩,Z3472⟩,⟨⟨(R u72 Z814 72),Z5737,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R u101 Z1894 101),Z7085,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2873,Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4228,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6538,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2221 u108 108),Z7408,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3180⟩,⟨⟨Z501,Z4546,Z501,Z501⟩,⟨Z1447,(R (R (R Z6786 u44 44) u68 68) u108 108),Z1447,Z1447⟩,⟨(R Z2460 u44 44),Z7733,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3291⟩,⟨⟨Z719,(R Z5067 u14 14),Z719,Z719⟩,⟨(R u88 Z1634 88),Z6937,(R u88 Z1634 88),(R u88 Z1634 88)⟩,(R u37 Z2712 37),Z3574⟩,⟨⟨(R u22 Z894 22),Z5852,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u101 Z1938 101),Z7146,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2940 121),Z3859⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4298 u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1351,Z6624,Z1351,Z1351⟩,⟨(R u101 Z2322 101),(R (R Z7468 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3202⟩,⟨⟨(R u91 Z554 91),Z4652,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u22 Z1509 22),(R Z6833 u68 68),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u121 Z2516 121),(R (R Z7753 u44 44) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3319⟩,⟨⟨Z757,(R Z5158 u14 14),Z757,Z757⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6992,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2774 u38 38),Z3639⟩,⟨⟨(R u27 Z954 27),(R (R (R Z6002 u44 44) u68 68) u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1986 101),(R (R Z7241 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2974 121),Z3886⟩⟩,⟨⟨⟨Z318,Z4424,Z318,Z318⟩,⟨(R u91 Z1381 91),(R Z6721 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2378,(R (R Z7524 u44 44) u108 108),Z2378,Z2378⟩,Z3241⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4708,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1549,(R Z6857 u68 68),Z1549,Z1549⟩,⟨(R u116 Z2580 116),(R (R Z7797 u44 44) u108 108),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3388⟩,⟨⟨Z777,Z5402,Z777,Z777⟩,⟨(R u36 Z1819 36),(R (R Z7019 u44 44) u108 108),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2815,Z3715⟩,⟨⟨(R u116 (R u88 Z1033 88) 116),Z6096,(R u116 (R u88 Z1033 88) 116),(R u116 (R u88 Z1033 88) 116)⟩,⟨(R u121 Z2102 121),(R (R Z7273 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 (R u91 Z3041 91) 121),Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23764 ok23764)
