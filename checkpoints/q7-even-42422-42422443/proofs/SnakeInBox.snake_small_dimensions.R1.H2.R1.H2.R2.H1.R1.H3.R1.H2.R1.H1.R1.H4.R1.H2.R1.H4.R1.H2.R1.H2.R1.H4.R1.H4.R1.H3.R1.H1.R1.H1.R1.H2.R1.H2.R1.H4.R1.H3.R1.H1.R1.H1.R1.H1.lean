import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s36696 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490073) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 1409144) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138605) (lf 130853897502752) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 87971265249306) (lf 15772442787) (lf 15772442787))) (node (node (lf 900812294652502148) (lf 3227975) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 26940786647049) (lf 1080958479038808092) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 1112518864292118608) (lf 1614019) (lf 1614019)) (node (lf 62129722712165) (lf 15973253156) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1677910035) (lf 3441021) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715618958) (lf 135799081689100) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679499) (lf 8707800026287440527368) (lf 1679499) (lf 1679499)) (lf 2007219)) (node (node (lf 33537319477275) (lf 900815592314437678) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 16577036300) (lf 1466535) (lf 1466535)) (node (lf 16443416773) (lf 6936696425724523053070) (lf 16443416773) (lf 16443416773)) (lf 16980484285))) (node (node (node (lf 1335443) (lf 3326245) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 123157785346106) (lf 11208532131) (lf 11208532131)) (node (lf 4362592303) (lf 882803945067020336) (lf 4362592303) (lf 4362592303)) (node (lf 130307497681061) (lf 129752707727386) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1171471) (lf 3162451) (lf 1171471) (lf 1171471)) (node (lf 12416524453) (lf 963856090218020892) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 7305541231908302716936) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298240007368015970476) (lf 107764756545596) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13745439023113) (lf 12080734260) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766697) (lf 720650715156185096) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 5903651734897633214476) (lf 1695823) (lf 1695823)) (lf 8389566549)) (node (node (lf 103914654638221) (lf 102264782405656) (lf 103914654638221) (lf 103914654638221)) (node (lf 8120705081) (lf 9529876494) (lf 8120705081) (lf 8120705081)) (node (lf 15101255881) (lf 103363622961166) (lf 15101255881) (lf 15101255881)) (lf 16980517089))) (node (node (node (lf 1543577607) (lf 3211569) (lf 1543577607) (lf 1543577607)) (node (lf 95119098552453) (lf 131954818023496) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (node (lf 16040911015) (lf 7305793446681575456800) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (node (lf 130304812916909) (lf 810742502201393192) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453701) (lf 7674539163777948139528) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723697200) (lf 8707800060372300988486) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 101715631349909) (lf 15436636262) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482805) (lf 1112518859460280328) (lf 1482805) (lf 1482805)) (node (lf 1513262256791076936) (lf 7305649320498383061004) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2089207)) (node (node (lf 2080595983) (lf 123155772080156) (lf 2080595983) (lf 2080595983)) (node (lf 8254873627) (lf 9933086740) (lf 8254873627) (lf 8254873627)) (node (lf 745499) (lf 7674539170375017906196) (lf 745499) (lf 745499)) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3195197) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912548903) (lf 774706007795548188) (lf 6912548903) (lf 6912548903)) (node (lf 12953575585) (lf 936857582130823238) (lf 12953575585) (lf 12953575585)) (node (lf 126459139653800) (lf 96768029491236) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 10182981046451145187346) (lf 3424627) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 26941189316623) (lf 102266125090874) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455598217) (lf 7305703361494888349704) (lf 114912455598217) (lf 114912455598217)) (lf 132507057660081)) (node (node (lf 10404368998033204142098) (lf 954870333855924252) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9002857885867424759956) (lf 1112479277309526028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102157552558725185994768402) (lf 7674737324360576057356) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971)) (node (node (lf 1318945) (lf 11544100904) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 130853897453594) (lf 68723839311925) (lf 68723839311925)) (node (lf 12913153246644708950046) (lf 7674728321559367811092) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3162383)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 123708011454617) (lf 102266258800686) (lf 123708011454617) (lf 123708011454617)) (node (lf 139101174472861) (lf 891811143516471332) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520101) (lf 1071953478672580634) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 10920724715757726105608) (lf 7895990175650529263644) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1613893) (lf 15839158380) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517284) (lf 107763951239216) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 114361222750288) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695883) (lf 1071986462813945864) (lf 1695883) (lf 1695883)) (lf 2056419)) (node (node (lf 18143888187405) (lf 878307492936286266) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023615) (lf 130853897338892) (lf 2023615) (lf 2023615)) (node (lf 1098995421161226388) (lf 87970459942926) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884832141374))) (node (node (node (lf 9463472261) (lf 3457321) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 12483231802) (lf 1351717) (lf 1351717)) (node (lf 4228341791) (lf 11811577904) (lf 4228341791) (lf 4228341791)) (node (lf 15906676901) (lf 7231862355198526914592) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105864873598982) (lf 3359063) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879653513) (lf 9371954881531346681884) (lf 11879653513) (lf 11879653513)) (node (lf 98531217785703672605851654) (lf 1071933686255026184) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452495) (lf 114361826410556) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759285257) (lf 13087752250) (lf 31337759285257) (lf 31337759285257)) (node (lf 1080969475564880044) (lf 792708309194244104) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 647239) (lf 84671790792716) (lf 647239) (lf 647239)) (lf 16980549861)) (node (node (lf 846764701413228692) (lf 123155503644696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526453) (lf 1062947927880466446) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 8707745986390446866446) (lf 15101239449) (lf 15101239449)) (lf 139654890127584))) (node (node (node (lf 4764852231) (lf 3506485) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 131955757547606) (lf 99517413499013) (lf 99517413499013)) (node (lf 35737953509409) (lf 891820490371940420) (lf 35737953509409) (lf 35737953509409)) (node (lf 9076870067985174806694) (lf 1071964474191675424) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403111059) (lf 3539303) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 1135001675372658728) (lf 130303739076749) (lf 130303739076749)) (node (lf 1477220814650114056) (lf 7231844327605877866504) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507192107217) (lf 1071986466974695494) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416393365) (lf 1597560) (lf 12416393365) (lf 12416393365)) (node (lf 64324987297813) (lf 806225706555179020) (lf 64324987297813) (lf 64324987297813)) (node (lf 8855446076609906966728) (lf 1071946880663191564) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1693419988264583224)) (node (node (lf 88521357615255) (lf 139648446742556) (lf 88521357615255) (lf 88521357615255)) (node (lf 855787295844221082) (lf 130853897404436) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16846119067) (lf 7674566191972782178324) (lf 16846119067) (lf 16846119067)) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3375425) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766215) (lf 7895918118056491204636) (lf 11342766215) (lf 11342766215)) (node (lf 106115557105825) (lf 13288529990) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315742819) (lf 7674728330355460833316) (lf 7315742819) (lf 7315742819))) (node (node (lf 99516071190675) (lf 3375481) (lf 99516071190675) (lf 99516071190675)) (node (lf 11142112670088899641358) (lf 1080980470345105492) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1712329) (lf 7231970428395444469768) (lf 1712329) (lf 1712329)) (lf 1007733)) (node (node (lf 87421711769747) (lf 107212853674012) (lf 87421711769747) (lf 87421711769747)) (node (lf 466983) (lf 1112485874379390988) (lf 466983) (lf 466983)) (node (lf 14698602707) (lf 114358605185036) (lf 14698602707) (lf 14698602707)) (lf 16846250171)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900736126696767516) (lf 891811143248035872) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6510223393) (lf 108861583835156) (lf 6510223393) (lf 6510223393)) (lf 3293455)))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079196) (lf 11677925422) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 139100905906333) (lf 936838890433151012) (lf 139100905906333) (lf 139100905906333)) (node (lf 59930162274341) (lf 7674728324857902694426) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 17985404941) (lf 3293515) (lf 17985404941) (lf 17985404941)) (node (lf 11342766245) (lf 8264979100320919928860) (lf 11342766245) (lf 11342766245)) (node (lf 1459221260487139394) (lf 1949875) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104396091565) (lf 108863462883376) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546515) (lf 13087506460) (lf 10671546515) (lf 10671546515)) (node (lf 1369155862660497448) (lf 1112466082901360648) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 8634058124478226382986) (lf 8707502790911056789516) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 1728691)) (node (node (lf 88521223397525) (lf 1135023667417153620) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361316282518) (lf 806232303759261710) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104419007622332438) (lf 7674584203072756809742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 140204578824383))) (node (node (node (lf 10000375941) (lf 3195179) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069458231330) (lf 125357211287616) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12953575611) (lf 1062947930162167856) (lf 12953575611) (lf 12953575611)) (node (lf 130307497435301) (lf 8707601881097975398432) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 927837190347636870) (lf 3318163) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 163831125229602) (lf 1134992876326813724) (lf 163831125229602) (lf 163831125229602)) (node (lf 127007083520135) (lf 7674485120582419595272) (lf 127007083520135) (lf 127007083520135)) (node (lf 9372026984762366017710) (lf 108864805060676) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428900450345598984) (lf 13422911560) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 434227) (lf 1112497968739041288) (lf 434227) (lf 434227)) (node (lf 16040730831) (lf 7231844329804901122060) (lf 16040730831) (lf 16040730831)) (lf 16443547829)) (node (node (lf 1302559) (lf 11544002588) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 806241100255068180) (lf 12953526425) (lf 12953526425)) (node (lf 1008923978503880856) (lf 8707754993589701623822) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 139654084690112))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 131956697071716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806208975238779502624) (lf 13153894451) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16175128745) (lf 1071965573703319584) (lf 16175128745) (lf 16175128745))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 1062946280693858444) (lf 7822257249148155150376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 110514274869385) (lf 8707583853505326350344) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194289) (lf 15973843052) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416393353) (lf 783709907374686232) (lf 12416393353) (lf 12416393353)) (node (lf 103916265447589) (lf 693631316415168524) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080987069898670280) (lf 7231970430594467725324) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8389615707)) (node (node (lf 105014166282383) (lf 98966650126366) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 882803943590625306) (lf 1548349) (lf 1548349)) (node (lf 8523620439) (lf 90169885884436) (lf 8523620439) (lf 8523620439)) (lf 3293449))) (node (node (node (lf 1188989886728962057) (lf 3547567) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745419399) (lf 9371657643955939688476) (lf 11745419399) (lf 11745419399)) (node (lf 12953526449) (lf 130855172726854) (lf 12953526449) (lf 12953526449)) (node (lf 1007723) (lf 7674737337554715590692) (lf 1007723) (lf 1007723))) (node (node (lf 99516071190661) (lf 3473785) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458762415) (lf 131952939040880) (lf 131404458762415) (lf 131404458762415)) (node (lf 745551) (lf 107761266884616) (lf 745551) (lf 745551)) (lf 1007715)) (node (node (lf 6862900449933387776138) (lf 95669055479854) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 974871) (lf 1112496869495832588) (lf 974871) (lf 974871)) (node (lf 1744981) (lf 15973056524) (lf 1744981) (lf 1744981)) (lf 1711436586065756268)) (node (node (lf 53330676293657) (lf 12081004596) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 936836691409895456) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843361) (lf 1071971070456234004) (lf 1843361) (lf 1843361)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 131953475846196) (lf 303139) (lf 303139)) (node (lf 9298023808194401632412) (lf 16577232932) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418382180388) (lf 1071965573300666394) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 918820095354028164) (lf 3244369) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716705222821) (lf 8265096193911231774748) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 5903588682303826657288) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127393965) (lf 129754184122416) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14429642887) (lf 1409163) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 666607519627640840) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 7305577262904345001996) (lf 15906480325) (lf 15906480325)) (lf 8121131109)) (node (node (lf 103914386186389) (lf 92369177608216) (lf 103914386186389) (lf 103914386186389)) (node (lf 3825639449) (lf 882803942785318926) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 7674638246268285353998) (lf 118211661586583) (lf 118211661586583)) (lf 17114833089))) (node (node (node (lf 13221666949) (lf 3326251) (lf 13221666949) (lf 13221666949)) (node (lf 99517145063587) (lf 139650862661696) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325103) (lf 891816092325429308) (lf 12819325103) (lf 12819325103)) (node (lf 1612353544697692198) (lf 96767761055776) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1543675923) (lf 3375461) (lf 1543675923) (lf 1543675923)) (node (lf 103915728511141) (lf 783720903766032414) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 7674512142180183867400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372022478413690945710) (lf 129755526299716) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 88520954929289) (lf 15033524320) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 12013600776) (lf 1482931) (lf 1482931)) (node (lf 16040714383) (lf 8707583855704349605900) (lf 16040714383) (lf 16040714383)) (lf 991351)) (node (node (lf 2214846487) (lf 105563585773596) (lf 2214846487) (lf 2214846487)) (node (lf 4228358203) (lf 936847138716516372) (lf 4228358203) (lf 4228358203)) (node (lf 123159531028632) (lf 1071971070053580814) (lf 123159531028632) (lf 123159531028632)) (lf 3227907))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 138554572243056) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115691421857) (lf 1062957276212330564) (lf 106115691421857) (lf 106115691421857)) (node (lf 16174882985) (lf 129753110380576) (lf 16174882985) (lf 16174882985))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 1144009974407479342) (lf 1433647) (lf 1433647)) (node (lf 13490512009) (lf 7674584199774221926408) (lf 13490512009) (lf 13490512009)) (lf 1974509)) (node (node (lf 50029859659795) (lf 783712106397941788) (lf 50029859659795) (lf 50029859659795)) (node (lf 103915996881045) (lf 1112477078286237708) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 7674728317161321299980) (lf 6107603027) (lf 6107603027)) (lf 8255135803)) (node (node (lf 720663361889681550) (lf 125354929586206) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064504349) (lf 12013748250) (lf 33539064504349) (lf 33539064504349)) (node (lf 8523571287) (lf 1071953478269927444) (lf 8523571287) (lf 8523571287)) (lf 3244301))) (node (node (node (lf 900803497552822404) (lf 3293509) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1384489) (lf 837764099160358940) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 13960110160) (lf 565315) (lf 565315)) (node (lf 16040943843) (lf 114360215797796) (lf 16040943843) (lf 16040943843))) (node (node (lf 7822230220957885309074) (lf 3219847) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855780697969049742) (lf 8412553066105004310580) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695949) (lf 108860778528776) (lf 1695949) (lf 1695949)) (lf 2023669)) (node (node (lf 8043618172539877081226) (lf 131954482970736) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515687) (lf 1112503466565697548) (lf 1515687) (lf 1515687)) (node (lf 1531287650685304852) (lf 8707529813608332689422) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16980599021)) (node (node (lf 10625756967207516225564) (lf 14228488276) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100906021045) (lf 10738393120) (lf 139100906021045) (lf 139100906021045)) (node (lf 106993846205060452603936802) (lf 6936696432321592819738) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3375385))))) (node (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 106113677910169) (lf 16912842876) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 806241101328810020) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 7674584209669826576410) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3342663) (lf 1155211) (lf 1155211)) (node (lf 31338833158153) (lf 94568469954588) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 130855843815504) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 1071986464692994084) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2080579607) (lf 3539325) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176664227982) (lf 98416223772692) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695939) (lf 1071971069650927624) (lf 1695939) (lf 1695939)) (lf 2056439)) (node (node (lf 15944730714125) (lf 878304193998700596) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466519) (lf 1062947927746248716) (lf 1466519) (lf 1466519)) (node (lf 14295802005) (lf 7231844330904412749838) (lf 14295802005) (lf 14295802005)) (lf 139104664527037))) (node (node (node (lf 1597587) (lf 3375401) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 125356808634426) (lf 15235063971) (lf 15235063971)) (node (lf 4362592287) (lf 891811144321777712) (lf 4362592287) (lf 4362592287)) (node (lf 125909316706469) (lf 15973171226) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1216014782356905990) (lf 3375445) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 11342749833) (lf 9371909845535072895004) (lf 11342749833) (lf 11342749833)) (node (lf 47833655336967) (lf 7674476113383164837896) (lf 47833655336967) (lf 47833655336967)) (node (lf 9298240007367613317292) (lf 1071964476070723644) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619768329) (lf 12080144436) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 806234502379896840) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465223) (lf 6493947545257412608012) (lf 5436465223) (lf 5436465223)) (lf 8389566517)) (node (node (lf 103914386137229) (lf 109961363914776) (lf 103914386137229) (lf 103914386137229)) (node (lf 3825541145) (lf 12013649934) (lf 3825541145) (lf 3825541145)) (node (lf 15101255833) (lf 7305793436785970806798) (lf 15101255833) (lf 15101255833)) (lf 16980517057))) (node (node (node (lf 4764803079) (lf 3244337) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 13422755912) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 7674728328156437577760) (lf 15503777959) (lf 15503777959))) (node (node (lf 10134659219) (lf 3424615) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577741) (lf 837764099965665320) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 84671522357256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792527724592) (lf 1071971073811677254) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 10805780629) (lf 16107266160) (lf 10805780629) (lf 10805780629)) (node (lf 33538930286629) (lf 130853897306120) (lf 33538930286629) (lf 33538930286629)) (node (lf 1513271052884099144) (lf 7674584201973245181964) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2023655)) (node (node (lf 4228112411) (lf 131951865233436) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 16577101844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107586587) (lf 84672327663636) (lf 6107586587) (lf 6107586587)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 6420178592157042720796) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 1112503470458011718) (lf 106115557171377) (lf 106115557171377)) (node (lf 131956832010408) (lf 1071953479343669284) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 10182981059645284720658) (lf 3506547) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 34637904994319) (lf 1144016571477246010) (lf 34637904994319) (lf 34637904994319)) (node (lf 1646789) (lf 7674638242969750470664) (lf 1646789) (lf 1646789)) (lf 1974481)) (node (node (lf 10404369013426501156891) (lf 1026927927893983260) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9002839869819446395028) (lf 792710503654096908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 108861046964236) (lf 14430150867) (lf 14430150867)) (lf 17114816747)) (node (node (lf 35736342749213) (lf 95668786282536) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311901) (lf 806234503990509600) (lf 68723839311901) (lf 68723839311901)) (node (lf 12913288357932333383710) (lf 107762072190996) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3211535)))) (node (node (node (node (lf 548899) (lf 3293467) (lf 548899) (lf 548899)) (node (lf 864779649745649816) (lf 105564793733166) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 103915996946589) (lf 1112497970618089508) (lf 103915996946589) (lf 103915996946589)) (node (lf 55531981545509) (lf 7231970438291049119770) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 17985404941) (lf 3195211) (lf 17985404941) (lf 17985404941)) (node (lf 10920724719606218145800) (lf 8264925057125391384604) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 55531042054213) (lf 15838666860) (lf 55531042054213) (lf 55531042054213)) (node (lf 1639378441600868452) (lf 8707746005082144538672) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446959) (lf 630578718045208584) (lf 62126769446959) (lf 62126769446959)) (node (lf 1794243) (lf 5903597691702104670220) (lf 1794243) (lf 1794243)) (lf 2056371)) (node (node (lf 33537319477269) (lf 1144021520219095098) (lf 33537319477269) (lf 33537319477269)) (node (lf 1368215) (lf 130851279921164) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 8707583856803861233678) (lf 1761367) (lf 1761367)) (lf 17114816751))) (node (node (node (lf 10000343173) (lf 3506473) (lf 10000343173) (lf 10000343173)) (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (node (lf 8523341883) (lf 12013928496) (lf 8523341883) (lf 8523341883)) (node (lf 16443547845) (lf 7305649331493499338784) (lf 16443547845) (lf 16443547845))) (node (node (lf 96217938911367) (lf 3424599) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416524425) (lf 1026906485001322524) (lf 12416524425) (lf 12416524425)) (node (lf 98531217821732469624815622) (lf 5903597689503081414664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 129754989428796) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 31338296188937) (lf 12886040640) (lf 31338296188937) (lf 31338296188937)) (node (lf 1080969475564880040) (lf 846775145363636232) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5302181903) (lf 8707556834106585333772) (lf 5302181903) (lf 5302181903)) (lf 16980549845)) (node (node (lf 846764701413228684) (lf 10201530392) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416622761) (lf 130853897355278) (lf 12416622761) (lf 12416622761)) (node (lf 14295834777) (lf 1071964472983715854) (lf 14295834777) (lf 14295834777)) (lf 139654890127552))) (node (node (node (lf 4764917767) (lf 3522869) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 139652339056726) (lf 125906229502117) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 1112497972765573188) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16175128805) (lf 7674737335355692335136) (lf 16175128805) (lf 16175128805))) (node (node (lf 14161207443) (lf 3178861) (lf 14161207443) (lf 14161207443)) (node (lf 130304812884109) (lf 1144008874627416104) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477224663142137864) (lf 7305631303900850290696) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507192107185) (lf 129756331606096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349897) (lf 16913031292) (lf 101715631349897) (lf 101715631349897)) (node (lf 93091568025198314593337380) (lf 666609718650896396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229322191048) (lf 7305703363693911605260) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 206716307161144)) (node (node (lf 88521357615247) (lf 92369580261406) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004373065261234) (lf 806232304564568090) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 137453652033690) (lf 87970862596116) (lf 137453652033690) (lf 137453652033690)) (lf 3211529))) (node (node (node (lf 1188972293469052934) (lf 3408193) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15503532199) (lf 8264852999531353325596) (lf 15503532199) (lf 15503532199)) (node (lf 12953559217) (lf 16577511494) (lf 12953559217) (lf 12953559217)) (node (lf 8255283307) (lf 107763145932836) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318524477583) (lf 116559776251988) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399305) (lf 103363220307976) (lf 14027399305) (lf 14027399305)) (lf 958563)) (node (node (lf 102815008792731) (lf 878297596123529256) (lf 102815008792731) (lf 102815008792731)) (node (lf 516147) (lf 846775145632071692) (lf 516147) (lf 516147)) (node (lf 14430134419) (lf 8707800028486463782924) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026)) (node (node (lf 53330676293663) (lf 109962437656616) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900734477227950108) (lf 1112497970349654048) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 193520556703776) (lf 1071965572898013204) (lf 193520556703776) (lf 193520556703776)) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079192) (lf 102266661453876) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7084401006900703232156) (lf 1112503468176310308) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 64328208785445) (lf 107762474844186) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824393) (lf 9297996768450533867548) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377182341) (lf 1949815) (lf 125908377182341) (lf 125908377182341)) (node (lf 139104127590605) (lf 1071965574777061424) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14429642899) (lf 13087522846) (lf 14429642899) (lf 14429642899)) (node (lf 1369155863667154990) (lf 806222407751811080) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14027432133) (lf 1071934786035105804) (lf 14027432133) (lf 14027432133)) (lf 9224480056518695862450)) (node (node (lf 88521223397517) (lf 125357412778084) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515577) (lf 806234502782550030) (lf 1515577) (lf 1515577)) (node (lf 14430134471) (lf 90169483231246) (lf 14430134471) (lf 14430134471)) (lf 1148555360443678910))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (node (lf 1315106070263537698) (lf 131954281152576) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12953575599) (lf 130853897633840) (lf 12953575599) (lf 12953575599)) (node (lf 134705543946405) (lf 1071946882005368864) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 927837191354310794) (lf 3490145) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 163834346455074) (lf 1144000075715772444) (lf 163834346455074) (lf 163834346455074)) (node (lf 127008023044231) (lf 78074452492296) (lf 127008023044231) (lf 127008023044231)) (node (lf 8855513644349823500462) (lf 1071965576119238724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 88520954929301) (lf 13423370312) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 936847137911209992) (lf 483379) (lf 483379)) (node (lf 14027448463) (lf 7305631306099873546252) (lf 14027448463) (lf 14027448463)) (lf 16443416757)) (node (node (lf 18144022454287) (lf 95667980976156) (lf 18144022454287) (lf 18144022454287)) (node (lf 12416524441) (lf 882803943187972116) (lf 12416524441) (lf 12416524441)) (node (lf 123159665344664) (lf 1071965572495360014) (lf 123159665344664) (lf 123159665344664)) (lf 138554573062336))) (node (node (node (lf 11208302727) (lf 3473719) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 138553766936676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238511067168) (lf 13154803780) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15503794345) (lf 114359947362336) (lf 15503794345) (lf 15503794345))) (node (node (lf 29138736029715) (lf 3342701) (lf 29138736029715) (lf 29138736029715)) (node (lf 1062952877965025420) (lf 954858790057574446) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027399367) (lf 1071944681371467784) (lf 14027399367) (lf 14027399367)) (lf 16175194321)) (node (node (lf 6789122479188201341064) (lf 878297595049787416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 720652909616037900) (lf 103916265447573) (lf 103916265447573)) (node (lf 1080987069898653896) (lf 7305757406889440149516) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8389615675)) (node (node (lf 87421577519247) (lf 102265185058846) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 891811142845382682) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510272543) (lf 7231916391796985692180) (lf 6510272543) (lf 6510272543)) (lf 3326217))) (node (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503581351) (lf 774711505353768988) (lf 15503581351) (lf 15503581351)) (node (lf 12953526433) (lf 130855172235334) (lf 12953526433) (lf 12953526433)) (node (lf 16040960235) (lf 108862657576996) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403519221903) (lf 1135039059036438640) (lf 131403519221903) (lf 131403519221903)) (node (lf 876623) (lf 8707745983091911983112) (lf 876623) (lf 876623)) (lf 1007699)) (node (node (lf 8043492070650799079562) (lf 109964250415176) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93696104730989123072213014) (lf 891811141905858572) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 46734814781461) (lf 1071986463082381324) (lf 46734814781461) (lf 46734814781461)) (lf 14020088513050675347516)) (node (node (lf 10625612834976808796184) (lf 12483657786) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187741) (lf 1112503467907874848) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101206689) (lf 129752305074196) (lf 15101206689) (lf 15101206689)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 6644080675) (lf 138550545711156) (lf 6644080675) (lf 6644080675)) (node (lf 9298010295745849426076) (lf 1062947929356861476) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676963) (lf 114359544709146) (lf 15906676963) (lf 15906676963))) (node (node (lf 918828891447050372) (lf 3260753) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318121808009) (lf 8412670146501176623132) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 6051162634893771505672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368016167116) (lf 15973351472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7895918115861830975622) (lf 1409091) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 806229004821676040) (lf 132503030849709) (lf 132503030849709)) (node (lf 13758931085) (lf 81373255860236) (lf 13758931085) (lf 13758931085)) (lf 8121131093)) (node (node (lf 103914386186381) (lf 11543969816) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120639541) (lf 1112496869630050318) (lf 8120639541) (lf 8120639541)) (node (lf 1108003719927611542) (lf 96766553096206) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114734817))) (node (node (node (lf 13221798021) (lf 3408175) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499043) (lf 123158724870216) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325087) (lf 1112497972228702268) (lf 12819325087) (lf 12819325087)) (node (lf 16040911075) (lf 1071953479075233824) (lf 16040911075) (lf 16040911075))) (node (node (lf 1812111379) (lf 3391845) (lf 1812111379) (lf 1812111379)) (node (lf 97318390243469) (lf 837764099294576670) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466154191170060422) (lf 81372987424776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 15973515332) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 15033983072) (lf 10805780631) (lf 10805780631)) (node (lf 1532083) (lf 9127780360) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 1071944681639903244) (lf 1712209) (lf 1712209)) (lf 1040503)) (node (node (lf 2214846479) (lf 109961632350236) (lf 2214846479) (lf 2214846479)) (node (lf 4094124059) (lf 936830094340128788) (lf 4094124059) (lf 4094124059)) (node (lf 1794139) (lf 129751902421006) (lf 1794139) (lf 1794139)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 16912449656) (lf 1368103) (lf 1368103)) (node (lf 12953575613) (lf 130855038509124) (lf 12953575613) (lf 12953575613)) (node (lf 131956832239816) (lf 15973220384) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 1026919682630516788) (lf 3288719399) (lf 3288719399)) (node (lf 13490512009) (lf 90169080578056) (lf 13490512009) (lf 13490512009)) (lf 16175177937)) (node (node (lf 50031738740763) (lf 878297595318222876) (lf 50031738740763) (lf 50031738740763)) (node (lf 134702322458773) (lf 738667308125552652) (lf 134702322458773) (lf 134702322458773)) (node (lf 5704933395) (lf 107761535320076) (lf 5704933395) (lf 5704933395)) (lf 17114833147)) (node (node (lf 855771900802187414) (lf 10604183582) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860085) (lf 16577151002) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107619359) (lf 7231970434992514236436) (lf 6107619359) (lf 6107619359)) (lf 3260685))) (node (node (node (lf 900812293645844612) (lf 3342661) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 22542605918217) (lf 954857689472204828) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 13959618640) (lf 581699) (lf 581699)) (node (lf 16846282987) (lf 8707800041680603316260) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 3375485) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1071961176731410598) (lf 954865383637680186) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679555) (lf 8707754990291166740488) (lf 1679555) (lf 1679555)) (lf 2056437)) (node (node (lf 1286173) (lf 13087637624) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 9395658764) (lf 1515671) (lf 1515671)) (node (lf 14295916741) (lf 84671925010446) (lf 14295916741) (lf 14295916741)) (lf 16980598973)) (node (node (lf 10625756967207516225560) (lf 15033794656) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399599773) (lf 16577200160) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 7231844337501482516506) (lf 15504023779) (lf 15504023779)) (lf 3408153))))) (node (node (node (node (node (lf 548871) (lf 3195163) (lf 548871) (lf 548871)) (node (lf 123708011454623) (lf 17047060606) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472885) (lf 846775147242684452) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 90170288537626) (lf 1876069) (lf 1876069))) (node (node (lf 1171595) (lf 3490121) (lf 1171595) (lf 1171595)) (node (lf 31339370061833) (lf 1135001674567352348) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728707) (lf 130855843323984) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750628) (lf 103365904662576) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 98417297514532) (lf 1450033) (lf 1450033)) (node (lf 1794255) (lf 129751499767816) (lf 1794255) (lf 1794255)) (lf 2023651)) (node (node (lf 33537051025429) (lf 878307492533633076) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564839) (lf 1112518859728715788) (lf 1564839) (lf 1564839)) (node (lf 16443416725) (lf 7305631307199385174030) (lf 16443416725) (lf 16443416725)) (lf 1139548161054703804))) (node (node (node (lf 1597603) (lf 3408169) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (node (lf 8523358271) (lf 1112497971423395888) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1071986464021905434) (lf 16443613413) (lf 16443613413))) (node (node (lf 1216014783430647814) (lf 3391829) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 101716705222793) (lf 8412724189696705167388) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217821735768226848834) (lf 76974940848136) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140203907735727) (lf 108864268189756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143619751945) (lf 13087703092) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320616) (lf 792708304630841352) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 663631) (lf 7305604284502109274124) (lf 663631) (lf 663631)) (lf 7852564565)) (node (node (lf 6936696433977169445004) (lf 116558433779736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8120639529) (lf 9530433550) (lf 8120639529) (lf 8120639529)) (node (lf 14430052505) (lf 7674728318260832927758) (lf 14430052505) (lf 14430052505)) (lf 16980385985))) (node (node (node (lf 1543626759) (lf 3309873) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 138552693194836) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581121) (lf 1062952878165819452) (lf 1581121) (lf 1581121)) (node (lf 131407143526599) (lf 107762877497376) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403094675) (lf 3457383) (lf 10403094675) (lf 10403094675)) (node (lf 103915460010125) (lf 954857690277511208) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535120453641) (lf 6051252706886319079432) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194349) (lf 129755660517446) (lf 16175194349) (lf 16175194349))) (node (node (lf 101715094446217) (lf 16107724912) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661720085) (lf 806222408020246540) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513271053890756686) (lf 90169349013516) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023639)) (node (node (lf 2080563215) (lf 10469965852) (lf 2080563215) (lf 2080563215)) (node (lf 105016045559963) (lf 1062947928283119636) (lf 105016045559963) (lf 105016045559963)) (node (lf 8255135771) (lf 7231844334202947633172) (lf 8255135771) (lf 8255135771)) (lf 3547567))) (node (node (node (lf 22541666164743) (lf 3309885) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766243) (lf 7379409283991684235292) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 13288128563) (lf 106115557171361) (lf 106115557171361)) (node (lf 131956697792680) (lf 103365099356196) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 10182981059645553156114) (lf 3539315) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3154436111) (lf 1026930677746794568) (lf 3154436111) (lf 3154436111)) (node (lf 13490495625) (lf 96766150443016) (lf 13490495625) (lf 13490495625)) (lf 1974449)) (node (node (lf 10404369013426366930962) (lf 1035935127148740636) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9002857884217955877012) (lf 806241099718197260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698586323) (lf 8707754992490189996044) (lf 14698586323) (lf 14698586323)) (lf 17114816731)) (node (node (lf 53328528793629) (lf 98967321215016) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723570810909) (lf 1112479278651703328) (lf 68723570810909) (lf 68723570810909)) (node (lf 12913288357932064948254) (lf 1071964473386369044) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3244303)))) (node (node (node (node (lf 1161964990027153414) (lf 3326235) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 1008894837821505688) (lf 109962840309806) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905971885) (lf 936838887815667748) (lf 139100905971885) (lf 139100905971885)) (node (lf 64328745918533) (lf 103364428267546) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 2195469) (lf 3244363) (lf 2195469) (lf 2195469)) (node (lf 97318121824421) (lf 9371729701549977747484) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463588810818) (lf 16577822828) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 139104127639781) (lf 1071964475265417264) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10268893319) (lf 13087473688) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446953) (lf 806221308240166920) (lf 62126769446953) (lf 62126769446953)) (node (lf 1925315) (lf 7305550241306580729868) (lf 1925315) (lf 1925315)) (lf 1859795)) (node (node (lf 33537319477261) (lf 1135014321366990912) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 806225706689396750) (lf 2023591) (lf 2023591)) (node (lf 5839151175) (lf 1071944681774120974) (lf 5839151175) (lf 5839151175)) (lf 17114816703))) (node (node (node (lf 11074084997) (lf 3522857) (lf 11074084997) (lf 11074084997)) (node (lf 55528894308389) (lf 139650460008506) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 11812134960) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 7674584212968361459744) (lf 16443547813) (lf 16443547813))) (node (node (lf 783713206178758790) (lf 3162463) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6789194545579406164104) (lf 9298185919634883772444) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 98531217821735768159698950) (lf 6493893499862860808200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773255855) (lf 15973449788) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330428900450345598996) (lf 12885450816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1080969475564863656) (lf 882803942382665736) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 647183) (lf 6493974566855176880140) (lf 647183) (lf 647183)) (lf 16980549813)) (node (node (lf 846763051944411276) (lf 86871887822876) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416622745) (lf 806232304161914900) (lf 12416622745) (lf 12416622745)) (node (lf 15101141145) (lf 7674737325460087685134) (lf 15101141145) (lf 15101141145)) (lf 139654889996480))) (node (node (node (lf 4765048839) (lf 3359031) (lf 4765048839) (lf 4765048839)) (node (lf 125906229436549) (lf 125359358771296) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 936856486645727300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15504023753) (lf 108862389141536) (lf 15504023753) (lf 15504023753))) (node (node (lf 14161240211) (lf 3195245) (lf 14161240211) (lf 14161240211)) (node (lf 846773498580074636) (lf 7379508369780556333096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13490512069) (lf 7674566185375712411656) (lf 13490512069) (lf 13490512069)) (node (lf 1974511) (lf 15973613648) (lf 1974511) (lf 1974511))) (node (node (lf 10805780617) (lf 17047249022) (lf 10805780617) (lf 10805780617)) (node (lf 93091568025198314593337364) (lf 1112470481216372748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360118984) (lf 96766418878476) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2056315)) (node (node (lf 105014166282395) (lf 11544018974) (lf 105014166282395) (lf 105014166282395)) (node (lf 9224227824150620029082) (lf 806234503587856410) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510305367) (lf 8707583860102396117012) (lf 6510305367) (lf 6510305367)) (lf 3227913))) (node (node (node (lf 1188989885655097350) (lf 3440961) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745419427) (lf 8412426952121298173980) (lf 11745419427) (lf 11745419427)) (node (lf 12953559201) (lf 1062958375723958342) (lf 12953559201) (lf 12953559201)) (node (lf 893035) (lf 8707745998485074772004) (lf 893035) (lf 893035))) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (node (lf 131403519221927) (lf 1144030865128407124) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399305) (lf 1071960074534486024) (lf 14027399305) (lf 14027399305)) (lf 958515)) (node (node (lf 120407194837147) (lf 1135014319756378152) (lf 120407194837147) (lf 120407194837147)) (node (lf 417831) (lf 1112492471449255948) (lf 417831) (lf 417831)) (node (lf 14698569875) (lf 1071971069919363084) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 35736342732825) (lf 138549740404776) (lf 35736342732825) (lf 35736342732825)) (node (lf 11658900736126696718364) (lf 936836688792412192) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1843409) (lf 114359142055956) (lf 1843409) (lf 1843409)) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 1335429) (lf 1335429)) (node (lf 1008911880453062808) (lf 105565196386356) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697964) (lf 11006271524) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13134604257418382426148) (lf 7674737332057157451802) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112711552966797) (lf 3178833) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879653543) (lf 8265042150715703230492) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 130857722863724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 139104127590573) (lf 114361021104176) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 11275427880) (lf 10671546503) (lf 10671546503)) (node (lf 1369155863667154984) (lf 666607515064238088) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 15906513101) (lf 6493920523659648335884) (lf 15906513101) (lf 15906513101)) (lf 2007157)) (node (node (lf 103914654638235) (lf 138551552344184) (lf 103914654638235) (lf 103914654638235)) (node (lf 4362543157) (lf 806241099852414990) (lf 4362543157) (lf 4362543157)) (node (lf 14430134423) (lf 8707601871202370748430) (lf 14430134423) (lf 14430134423)) (lf 17114833137))) (node (node (node (lf 13221601413) (lf 3260715) (lf 13221601413) (lf 13221601413)) (node (lf 1315106070263562277) (lf 12885884992) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 12953575583) (lf 135805659381808) (lf 12953575583) (lf 12953575583)) (node (lf 9003074083391570215076) (lf 7231916398394055458848) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 163834346553390) (lf 9372080982320913285148) (lf 163834346553390) (lf 163834346553390)) (node (lf 8486466157489772093634) (lf 8707502788712033533960) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9372026984762365821102) (lf 114362363281476) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 84122774184073) (lf 14228676692) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 1112503466297262088) (lf 417827) (lf 417827)) (node (lf 16040714439) (lf 7674566187574735667212) (lf 16040714439) (lf 16040714439)) (lf 1135041811574325428)) (node (node (lf 2214846491) (lf 98966515908636) (lf 2214846491) (lf 2214846491)) (node (lf 864792845361676440) (lf 1112496870032703508) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 117661972889752) (lf 114358739402766) (lf 117661972889752) (lf 117661972889752)) (lf 3162371))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 131956831289446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11806208974138999439392) (lf 13154312260) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16175112361) (lf 8707800039481580060704) (lf 16175112361) (lf 16175112361))) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 1062952877763625100) (lf 963865989312331822) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399367) (lf 7231862342004387381256) (lf 14027399367) (lf 14027399367)) (lf 16175194289)) (node (node (lf 1269787) (lf 756690508633669660) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 806232303625043980) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728595) (lf 103363488743436) (lf 1728595) (lf 1728595)) (lf 8523833403)) (node (node (lf 105014032031887) (lf 117658348077086) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026781) (lf 936847139119169562) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510207007) (lf 7674638249566820237332) (lf 6510207007) (lf 6510207007)) (lf 3178765))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 15503515783) (lf 8264898035527627112476) (lf 15503515783) (lf 15503515783)) (node (lf 12953460897) (lf 135805659562054) (lf 12953460897) (lf 12953460897)) (node (lf 15906726115) (lf 8707755005684329529380) (lf 15906726115) (lf 15906726115))) (node (node (lf 6641530511650192507012) (lf 3539321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131403384938639) (lf 1144046258291196016) (lf 131403384938639) (lf 131403384938639)) (node (lf 876635) (lf 1071964472581062664) (lf 876635) (lf 876635)) (lf 1007667)) (node (node (lf 8043618172539944263818) (lf 125357413204068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515699) (lf 1112497969007476748) (lf 1515699) (lf 1515699)) (node (lf 64327135043605) (lf 7231790287708884205582) (lf 64327135043605) (lf 64327135043605)) (lf 1711436586065756220)) (node (node (lf 10625756950164884652056) (lf 12886310976) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472891) (lf 10737836064) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 15973122068) (lf 6913040483) (lf 6913040483)) (lf 3293461)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 105565599039546) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 130853897535524) (lf 1564735) (lf 1564735)) (node (lf 15369789637) (lf 8707800036183045177370) (lf 15369789637) (lf 15369789637))) (node (node (lf 918828892453707914) (lf 3293521) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879653541) (lf 9371900838335818137628) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 6493884492663606050824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007368016167084) (lf 1071986465498300464) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1253401) (lf 1597612) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 720650710592782344) (lf 106114751783081) (lf 106114751783081)) (node (lf 15906480269) (lf 8707529812508821061644) (lf 15906480269) (lf 15906480269)) (lf 8121131061)) (node (node (lf 88521223348365) (lf 95667712540696) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543145) (lf 891811142040076302) (lf 4362543145) (lf 4362543145)) (node (lf 15101255893) (lf 8707655914397899292686) (lf 15101255893) (lf 15101255893)) (lf 17114734785))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 125906229436579) (lf 125357748158536) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (node (lf 15504007367) (lf 7231970441589584003104) (lf 15504007367) (lf 15504007367))) (node (node (lf 5570207763) (lf 3457381) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577765) (lf 1080958479173025822) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466157489704943750) (lf 1071938084301602824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722499121) (lf 1071986466840477764) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893321) (lf 15301959780) (lf 10268893321) (lf 10268893321)) (node (lf 1466531) (lf 16577003528) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 6493992581253686394892) (lf 62128917192777) (lf 62128917192777)) (lf 974951)) (node (node (lf 4228128799) (lf 116558702215196) (lf 4228128799) (lf 4228128799)) (node (lf 8254890043) (lf 9932529684) (lf 8254890043) (lf 8254890043)) (node (lf 745555) (lf 15973072910) (lf 745555) (lf 745555)) (lf 3293443))) (node (node (node (lf 13355901063) (lf 3522875) (lf 13355901063) (lf 13355901063)) (node (lf 2751782947) (lf 774711505085333528) (lf 2751782947) (lf 2751782947)) (node (lf 106115691323553) (lf 135805659545668) (lf 106115691323553) (lf 106115691323553)) (node (lf 131956832239784) (lf 1071986464424558624) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 46732801187861) (lf 3359091) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 954865387127341114) (lf 4228259887) (lf 4228259887)) (node (lf 14027399365) (lf 1071946880394756104) (lf 14027399365) (lf 14027399365)) (lf 16175177905)) (node (node (lf 50031738707987) (lf 878300893853155356) (lf 50031738707987) (lf 50031738707987)) (node (lf 6936804533563976614036) (lf 806234502648332300) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107619411) (lf 8707745985290935238668) (lf 6107619411) (lf 6107619411)) (lf 16980599019)) (node (node (lf 855771900802187406) (lf 138549069316126) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570860061) (lf 1062947928685772826) (lf 68723570860061) (lf 68723570860061)) (node (lf 8523538463) (lf 7305757411287486660628) (lf 8523538463) (lf 8523538463)) (lf 3293453))) (node (node (node (lf 7379454317793297612932) (lf 3162439) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26940786663433) (lf 1008900885000749084) (lf 26940786663433) (lf 26940786663433)) (node (lf 680003) (lf 16577593424) (lf 680003) (lf 680003)) (node (lf 1126030764565946594) (lf 1071971071529975844) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7822230220957683957892) (lf 3391869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1071953480082833550) (lf 8265042170506912530496) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1794253) (lf 1071965572092706824) (lf 1794253) (lf 1794253)) (lf 2007267)) (node (node (lf 18143888236565) (lf 138551552737404) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023609) (lf 12013633548) (lf 2023609) (lf 2023609)) (node (lf 14295916693) (lf 6051252710184853962766) (lf 14295916693) (lf 14295916693)) (lf 16980549869)) (node (node (lf 10625756967207516209176) (lf 15302230116) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021037) (lf 1062947929088426016) (lf 139100906021037) (lf 139100906021037)) (node (lf 15369789603) (lf 7305631313796454940698) (lf 15369789603) (lf 15369789603)) (lf 3424537))))) (node (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 106113677893785) (lf 98967723868206) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557073053) (lf 882803944261713956) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 96767358402586) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1269899) (lf 3539273) (lf 1269899) (lf 1269899)) (node (lf 10920724719606218145828) (lf 1144008873822109724) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1859779) (lf 135805659643984) (lf 1859779) (lf 1859779)) (node (lf 1639378441600868458) (lf 7305793455477668479024) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35737416622121) (lf 108863664611398) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925327) (lf 15973023752) (lf 1925327) (lf 1925327)) (lf 2023635)) (node (node (lf 33537051025421) (lf 107214464286772) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 130851279364108) (lf 1564823) (lf 1564823)) (node (lf 134704470204565) (lf 7674566188674247294990) (lf 134704470204565) (lf 134704470204565)) (lf 2089087))) (node (node (node (lf 7158066364012550996100) (lf 3424553) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1017911383462019235) (lf 131953878499386) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4228341807) (lf 1112503468981616688) (lf 4228341807) (lf 4228341807)) (node (lf 15906676933) (lf 6493992592248802672672) (lf 15906676933) (lf 15906676933))) (node (node (lf 1216014783430770703) (lf 3490133) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416589993) (lf 1008892086491807772) (lf 12416589993) (lf 12416589993)) (node (lf 98530627489893313900199942) (lf 8707493781512778776584) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485231) (lf 1071965575582367804) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 31338296188949) (lf 12483387450) (lf 31338296188949) (lf 31338296188949)) (node (lf 1080961229026328744) (lf 806241099449761800) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5436465167) (lf 7674539165976971395084) (lf 5436465167) (lf 5436465167)) (lf 7852433461)) (node (node (lf 720662262378037388) (lf 117657945423896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120639513) (lf 16577052686) (lf 8120639513) (lf 8120639513)) (node (lf 15101239497) (lf 107761669537806) (lf 15101239497) (lf 15101239497)) (lf 16175079617))) (node (node (node (lf 2617368583) (lf 3391797) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 123159664394326) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 130854501638204) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407143297191) (lf 8707745996286051516448) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161191059) (lf 3506535) (lf 14161191059) (lf 14161191059)) (node (lf 130304812884133) (lf 963864889532268584) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 6493974564656153624584) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194349) (lf 15973531718) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268876937) (lf 1138808) (lf 10268876937) (lf 10268876937)) (node (lf 64325524299813) (lf 666609714087493644) (lf 64325524299813) (lf 64325524299813)) (node (lf 1513271053890756680) (lf 8707601870102859120652) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 206716307161204)) (node (node (lf 4228112399) (lf 138548935098396) (lf 4228112399) (lf 4228112399)) (node (lf 138001394393243) (lf 1112518860265586708) (lf 138001394393243) (lf 138001394393243)) (node (lf 14698569883) (lf 7305631310497920057364) (lf 14698569883) (lf 14698569883)) (lf 3383707))) (node (node (node (lf 40134925950983) (lf 3350935) (lf 40134925950983) (lf 40134925950983)) (node (lf 11745435815) (lf 7822131141761518780444) (lf 11745435815) (lf 11745435815)) (node (lf 12953559225) (lf 13289021510) (lf 12953559225) (lf 12953559225)) (node (lf 1925227) (lf 7305793448880598712356) (lf 1925227) (lf 1925227))) (node (node (lf 10182981059645553180693) (lf 3252619) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 4228243471) (lf 1080973873275338824) (lf 4228243471) (lf 4228243471)) (node (lf 13490495625) (lf 1071953477464621064) (lf 13490495625) (lf 13490495625)) (lf 16174948529)) (node (node (lf 10404369013426501148690) (lf 85771236081692) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 516153) (lf 792710508217499660) (lf 516153) (lf 516153)) (node (lf 14295916691) (lf 1071965572361142284) (lf 14295916691) (lf 14295916691)) (lf 17114816699)) (node (node (lf 35736342749209) (lf 102265856147496) (lf 35736342749209) (lf 35736342749209)) (node (lf 11658630518499585720348) (lf 882803943993278496) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843297) (lf 7674737328758622568468) (lf 1843297) (lf 1843297)) (lf 3260687)))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624773784) (lf 125356003328046) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 936847139790258212) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918501) (lf 7305793443383040573466) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 17985404941) (lf 3260747) (lf 17985404941) (lf 17985404941)) (node (lf 92919941079177) (lf 7379508363183486566428) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459221259681833026) (lf 1949747) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 139104127639725) (lf 7674737344151785357360) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429659287) (lf 10470121500) (lf 14429659287) (lf 14429659287)) (node (lf 1369129474381430824) (lf 630578722608611336) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1925339) (lf 78074720927756) (lf 1925339) (lf 1925339)) (lf 1859763)) (node (node (lf 33537050976269) (lf 1026930679290298440) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023575) (lf 806229005224329230) (lf 2023575) (lf 2023575)) (node (lf 5839052823) (lf 7305649321597894688782) (lf 5839052823) (lf 5839052823)) (lf 17114718399))) (node (node (node (lf 13221568645) (lf 3162411) (lf 13221568645) (lf 13221568645)) (node (lf 1315079681179164706) (lf 109964048269376) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 8523341871) (lf 16577331248) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 90170691190816) (lf 15369543845) (lf 15369543845))) (node (node (lf 927828394254614662) (lf 3277151) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3959808035) (lf 9371972895929856196636) (lf 3959808035) (lf 3959808035)) (node (lf 127008023060679) (lf 7231763262812585050120) (lf 127008023060679) (lf 127008023060679)) (node (lf 9372026984762366017742) (lf 7674737355146901635140) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330428896601853558792) (lf 13087801408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 891811141637423112) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 6936696424625011425292) (lf 14027448519) (lf 14027448519)) (lf 16443547861)) (node (node (lf 846764701413179532) (lf 92369446043676) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953526441) (lf 806234503185203220) (lf 12953526441) (lf 12953526441)) (node (lf 123159665344712) (lf 108861181181966) (lf 123159665344712) (lf 123159665344712)) (lf 1144052859925168320))) (node (node (node (lf 9597689991) (lf 3408183) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 139653010145376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806208975238779568160) (lf 1112503470323793988) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15504023721) (lf 8707755003485306273824) (lf 15504023721) (lf 15504023721))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1062952877965025444) (lf 8855247895680004816936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 13490512069) (lf 87970057289736) (lf 13490512069) (lf 13490512069)) (node (lf 16175194321) (lf 1071986467645784144) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416458905) (lf 878287699444989976) (lf 12416458905) (lf 12416458905)) (node (lf 93091568007182266614972436) (lf 693631311851765772) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1080987069898670284) (lf 1071953477733056524) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8523849851)) (node (node (lf 88521357582479) (lf 95668115193886) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126003273486450842) (lf 806241100657721370) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510305311) (lf 7674584206371291693076) (lf 6510305311) (lf 6510305311)) (lf 3260681))) (node (node (node (lf 1188989886728839174) (lf 3522881) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 15503515811) (lf 711654511084814364) (lf 15503515811) (lf 15503515811)) (node (lf 106115288670369) (lf 1112518863621029958) (lf 106115288670369) (lf 106115288670369)) (node (lf 876643) (lf 1071964474460110884) (lf 876643) (lf 876643))) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015240155279) (lf 1080981569856733270) (lf 105015240155279) (lf 105015240155279)) (node (lf 1646729) (lf 7674728314962298044424) (lf 1646729) (lf 1646729)) (lf 974931)) (node (node (lf 102815008776339) (lf 1144021519011135528) (lf 102815008776339) (lf 102815008776339)) (node (lf 516135) (lf 882803942651101196) (lf 516135) (lf 516135)) (node (lf 8043744303020015894674) (lf 129751768203276) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727329366077)) (node (node (lf 53330676293661) (lf 11678351406) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187765) (lf 936847139521822752) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101206689) (lf 8707800032884510294036) (lf 15101206689) (lf 15101206689)) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 109963242962996) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697948) (lf 12013830180) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134568224772871192612) (lf 108861986488346) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 774704907278172292) (lf 3211601) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11342766217) (lf 9371846795140289593372) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 135805659873388) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497500845) (lf 1071971072335282224) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429708439) (lf 13087604776) (lf 14429708439) (lf 14429708439)) (node (lf 97318524526761) (lf 806225706286743560) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027432077) (lf 7231790286609372577804) (lf 14027432077) (lf 14027432077)) (lf 8389599349)) (node (node (lf 86322065875085) (lf 85772107743256) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639465) (lf 846775145766289422) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 7231916388498450808846) (lf 14430036119) (lf 14430036119)) (lf 17114833121))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552483) (lf 138551351017536) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 882808893070671932) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 7305703374689027883040) (lf 1892455) (lf 1892455))) (node (node (lf 1204243) (lf 3309923) (lf 1204243) (lf 1204243)) (node (lf 163834346553378) (lf 7822176178857304195102) (lf 163834346553378) (lf 163834346553378)) (node (lf 7896134315035445444742) (lf 5903624711100845686792) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9372026984762097385646) (lf 1071971073677459524) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 14362894422) (lf 10268893333) (lf 10268893333)) (node (lf 417811) (lf 9127223304) (lf 417811) (lf 417811)) (node (lf 13893165199) (lf 87970325725196) (lf 13893165199) (lf 13893165199)) (lf 2023543)) (node (node (lf 18144022421519) (lf 102265050841116) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 891811142442729492) (lf 1531963) (lf 1531963)) (node (lf 123159665246360) (lf 8707800029585975410702) (lf 123159665246360) (lf 123159665246360)) (lf 3195139))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 16107110512) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421873) (lf 16577495108) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369576617) (lf 1071971071261540384) (lf 15369576617) (lf 15369576617))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488437388) (lf 1135002775152721966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1646791) (lf 7305649318299359805448) (lf 1646791) (lf 1646791)) (lf 132507191877809)) (node (node (lf 32437673631771) (lf 878294296783290396) (lf 32437673631771) (lf 32437673631771)) (node (lf 134702591025317) (lf 720652914179440652) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 7305793435686459179020) (lf 5839167571) (lf 5839167571)) (lf 8255266875)) (node (node (lf 7010483411371519295630) (lf 123155906297886) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311931) (lf 10335182874) (lf 68723839311931) (lf 68723839311931)) (node (lf 8523620383) (lf 96766955749396) (lf 8523620383) (lf 8523620383)) (lf 3195149))) (node (node (node (lf 756688309476966532) (lf 3227973) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8486285992611741450374) (lf 783720903631814684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7121298999747529801888) (lf 13959299123) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 1071965573971755044) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822122132367603810436) (lf 3187075) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458745999) (lf 139649520484472) (lf 131404458745999) (lf 131404458745999)) (node (lf 1486246157188972610) (lf 7674737322161552801800) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 111830139851395718072385586)) (node (node (lf 8043618171440365453450) (lf 131952939196528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 936847138179645452) (lf 1564857) (lf 1564857)) (node (lf 1531287650685304900) (lf 81373390077966) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1711436585663037500)) (node (node (lf 87046201075363972919820312) (lf 13423181896) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399665325) (lf 12013797408) (lf 103916399665325) (lf 103916399665325)) (node (lf 7181492323) (lf 1071986463619252244) (lf 7181492323) (lf 7181492323)) (lf 3227927)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 811043) (lf 116560715481146) (lf 811043) (lf 811043)) (node (lf 4362592315) (lf 846775148047990832) (lf 4362592315) (lf 4362592315)) (node (lf 15369789605) (lf 1071971070858887194) (lf 15369789605) (lf 15369789605))) (node (node (lf 7527046286980775231620) (lf 3342673) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716168319113) (lf 8265105201110486532124) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 7305793462074738245692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 18143619768341) (lf 13087653934) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 806232303356608520) (lf 132504104607919) (lf 132504104607919)) (node (lf 1062963875027648652) (lf 1071938084570038284) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8389566565)) (node (node (lf 103914654638229) (lf 98966247473176) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362543129) (lf 1112497969141694478) (lf 4362543129) (lf 4362543129)) (node (lf 14430150809) (lf 1071953477867274254) (lf 14430150809) (lf 14430150809)) (lf 17114603713))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 16040911047) (lf 103364830920736) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 103915728511117) (lf 954849990474891294) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 7231817306008113594376) (lf 1646665) (lf 1646665)) (node (lf 202317723697232) (lf 114362497499206) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 88520954912905) (lf 15302418532) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 1062947927477813256) (lf 1466515) (lf 1466515)) (node (lf 12396716473473078771784) (lf 7231862344203410636812) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 974935)) (node (node (lf 2080595991) (lf 117658213859356) (lf 2080595991) (lf 2080595991)) (node (lf 4228341787) (lf 12013699092) (lf 4228341787) (lf 4228341787)) (node (lf 1007707) (lf 1071986463216599054) (lf 1007707) (lf 1007707)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 1135001674298916888) (lf 3154452519) (lf 3154452519)) (node (lf 12953575601) (lf 936857586157355078) (lf 12953575601) (lf 12953575601)) (node (lf 1080990369708572840) (lf 7305703376888051138596) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 10182836931263069331474) (lf 3391859) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 3288719375) (lf 1080966176693944378) (lf 3288719375) (lf 3288719375)) (node (lf 14027399365) (lf 7231916385199915925512) (lf 14027399365) (lf 14027399365)) (lf 16175177905)) (node (node (lf 10404224882845128286226) (lf 954848892238331932) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 9002857885867424759972) (lf 738667312688955404) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107586579) (lf 1071964472849498124) (lf 6107586579) (lf 6107586579)) (lf 16980599003)) (node (node (lf 855771900802154638) (lf 139648580960286) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221977629) (lf 130852218888218) (lf 35738221977629) (lf 35738221977629)) (node (lf 12913288357932333449294) (lf 103364025614356) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3326221))) (node (node (node (lf 900812294652502150) (lf 3211591) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31339370061861) (lf 1026915283510263836) (lf 31339370061861) (lf 31339370061861)) (node (lf 811075) (lf 1062963873282097232) (lf 811075) (lf 811075)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309060) (lf 3416479) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1071961176731410574) (lf 98415418466312) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1925325) (lf 114358336749576) (lf 1925325) (lf 1925325)) (lf 2007251)) (node (node (lf 18143888236557) (lf 837765197531136046) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 9396215820) (lf 1564851) (lf 1564851)) (node (lf 117112149942421) (lf 6493974567954688507918) (lf 117112149942421) (lf 117112149942421)) (lf 16980549821)) (node (node (lf 106113677910173) (lf 16107536496) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021021) (lf 1112518861070893088) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 7674566195271317061658) (lf 15504007331) (lf 15504007331)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p36696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41763669028a0b7158c38948df91be1bda82cc031032e031407e50578c0a18dc32e5055803a094a829c01d049d41461a080fc95031e9c540504f8302349a1f4c18107d1233646688f9112d413681785ed20991fbe47c87eea09b40bc763904b8da641262748550a08f03943f8c8e70fe1411605d8164a087200c820c8f710e522ae47788aaa07f099c17d43cb86760f2a81ec80311ee203a81dc6cd0f5140e60278f3aa06f013c014807aa06b07f444f881590ce2052819c511206319ec33c8712a05f149475f40b3810a02ca816c44703f140ae41a880902c540a67f487b2a04f0b4c1295025890200bc2728498a0471b344ff50218a4a3b0a80cc5252031407e08e80f6a03b1bf43848784a0370b7c4f750198a5a36b280bc76107954056243871290c323e44305013876211da808c0fb068208d2807c35501f5403679988ca89e313c47d6500b827e01e2431c8d510c50fa61dd83e88fbf219c3ef50098d9a1e2c35a481391aa204a803c1811c2d40060419000a00b120428d80350c5e1262801c0852003013c0574fff831a023a7fec4ff09f218fc7fdc6d10d65202646a88089ff300bc03e4ff78ef61dfc3894ff580aa134425c4ff384e60bea7f8cfe301193fbe2c180f69fdb1db47f5c6cd0f653fa6230847307213f9e27d85011fcb0cfc19e80269fc73bc43434fe1850208ba7efc63f099e12e27eec7b30d4a1eb27edc3bb13e5211645888449fb30aac0a2807c9faf06240454fd5839e07441c84fd384c23b52468c8b111a13f4628d809e9f9f00ec24d4fcd805e139424d4fcb8e9e1e2639d87889f930ce407683ad06c10f2619d83c89f8f17c43d94fc584323bba7e1c7e111ee1f227e0c64104ed3efe362869a9127224c27b4fbd90ea225a7ddc08d0a823ee63ef8867113d0f2621d83c88a9713a42a54f83811a1f6403787cd91ce1f32482cf8312093ede3f18fb591f22332435c86b06993ece151824e87870ccc0ab83c29f630ccc1e14907920e24127d7c5c1038205827d6c0bb02c13eae7cf808c9f531f8c43ac8f910e93e9e36785489f4b1f540454fa382c23bdc3ea4fa1811612347cfc7df10ce21ea7cec88111ce1f927cdc08f1f333bec0514f97828e01e27cac0db0699215e483885692ff107c210897e8e971ce43a54f93887e0be27c8c08707f30fe41e74f8d88663e327c7c61b0e2507760ee834c9f1b099c18e82f89f17053403c4f7786621c747bb4f89829a083a7bbc73907363dda7b1c14301e93c4622086b290970a1c1b98f1110451ff63fe8f628f8b1f14425434d86620d32452c8ff11493e1e6998d31098234d23fec0d10ffa021c041818902fa34a27c2c339080a0ea439683609f07241c4744f7f874a1ce47bf484d9efa0a2a414c8db10511f1e1b9884d0f8e23a43a44f8190da23b647788ec86cb0ce41b248dd810e0cec46e4f7f85161d247bec82911b623c27bdc33907520d827bcc69105a53dde3a4834b03bb211c47541d983b20e1c0ee4f7583ea3dce3eb88f9102121be3e2886e9ec7021c0418f631b851ff604380831a6e372c0c18e0082631ff409848dd88620f223ffc1030ffd231646d88c491531f1c46e86f68ff322a43fc486b90d6211e47f88469ee31f1c4268372904f23bc41348bf920e22fa7b7c12d06e63c443fc47fd8ffa23bc43648d991b623627b6c70b07211ffe1d1828b026220a446d87fe9ed71d6c3894f59803200447ac4f698e620d8a7b3c14d00f93d962608b2e9ec7346c400c17f1b951f0e3e188009ec333642608cd49ebf0cec3a087670e250d7e19c835e86c70ce41b14f5d828e01f27adc4ef00f53d66277807c9eaf22fc48387f89eab22fc4838822993f19b434348a9920e22a217fcca3193e130465042fd85fa0e1417f4f53844209da3f9c8d50fe53d4619d83cb0e060e421aec33906b90f3e19d8761079d3d3e19d83c89e9b1cac3c2486988a60dcc78888689e9706747a34f4981de3d1e041803101313d16238845f07213d0e04182c90a3a00cc04d48cf919e21de47388769dc700d4771483d85d20dcc41e88ef10a112e624184b89e83020c01a851b01353cfe15d809a9e7b0cfc0888ee89e7702140584f39811a0c4479bc7d711f2210279ac085015e02c403d8079022e10fc1d98ee89e6723dc41747bb811a1f643dd8877091d20de23c8611091d09b6137826d0d651efe3df88369e6319cc2884f2f827e03d2796c479091e08cc795c879103f22c440f483191f220c2794cef9102d3c9e0528ef39de620c2792c5330a993bbe777808c9e4714c4367854c9e430a0478fc4c31e3b010c0374f1b803a005478cc2a900f53c5e47f88de90fb23dc43e4f15903223e43e54f138cda1a12788c90710993c3e16c86bb064d3c3614d807a9e1704940fa4f09905e23dc3ea4f0780920292782c2a300f53c0e28a86c91e0314c42a64eff814a3bf627982b29df71f5477cc8f70fc104e609c83909def23dc4014ef5900a3bce47c87e29de3234445887dc9ddf08c4776c7d91037239c40d45538a6602c22a8c55109f2154a775c7210ee922ce45a88b29dd31d0c13583909dcf10f43b383cc9dcb14e405a4ee38a361262770c42303d6114a76fc7410d563b761398648821f166c08785b89db717d430a4ed9854e0a541c84ed7872a0f4c2264ed58bea18e2769c2370482009a3a3c7390e8d) (ReplayFast.packedGroup 6 0x455e77e90c2918b13e4283869e86e723141b951518072189c8a851559e120aca8a9c0af00ae0e428a8c5830939453e2718498a29b19cc8a5c6cb0d3d452633986c50d3d451e89b91458cee19d48a1c57b0b021c4a09cc14b0271450643d87df011544fe246887d10e544f636e86290d3d44ee0178583221944e643e87c8a26f146436e86270d3d44d601a851b099e18bc24c5133806203f2898c0330576025a897c2a300ed44b630882190d124034159512b8ace033a894c4d100aa01e2893c5f10b71449630880bb08f219b410c84f711262224404882110ee058411980dd0921448e1c8912182220454013511f9df2028a88ec63f0cb5446e3f180a2a23302a477982b2a22f006c03c511584320aca889c70d0c69444631f84b4a0bf0e442f88fe920bd443e3b28712a21b139424b510b80aa009a884c59f096d441e16f91050fc60292882c8310cda0b7c429800b0565440e33682190f82224a880c66d10a541b685c848e9e4f0b7c793906ca1ff13e404c50fba1f60aca87ec5f1042143ee41c8892a1f311d437282bb21ef0a7419650f58a3600d404c50cb8446432a879c5f10b6d43c627785b8a1df22b446050ed8322435a875c2a9065543a631b858b0959439e16c80b4a1cb088401350e38afe1c4a870c4750daa0caa86fc6410d6542560c890948c47188c3198712a1bb071442a50db8c6e196a85dc03721754366273807ea1af03140b950d585e63cea869ced906554346336884ea19f14d4866c63f0d65050601f80a2826704cc0a08390a197187c31d8602a1930bcc863c5390165431601f90b2a18700fc05250ab8a6e016c05a5095818a03da836c66d05be0ad280bc767087a0f2a804c1c11f5e00040514fdf89ae12e27ecc63f09713f4e02d88709e7f000c0544f358a6e016c0574ed7814a000c1594ed59df223fe16f8f0691fb06c447cc5c11f4523de01f88ef85be0292473c04f1e69043e3a2810e91cb148c84a48e388f242aa470c53920d9152e2f6854a91bf19ec80448db80563f6245ec73d1fa520060c188009177020c79f48b78e7a3b5231cc73d0c71123623c848c892311e4248448f88f2123a3a4c7390e91164639f8590895b11ec25644a588f61292255c47b095512a623d84a886970cc41a5434f86620d3a253c47b094d22d620f8ed691170cec80b48718a6a3f7a42ec87110b920b6438882c90cf23bc44547f791de1fda3e0c8670f8120e643388389043219c410480d90ce20323f5c8670fd5214e47c8852801b23e4006481991f22062453c8b5114d221645a88849163236c45e48ad91fe237a450c8ff11f9224647f88ba90b323fc42c45f9916217e2432c8b110c9041e47381068f73239c3dc488191ce22022b0c8f70ac1213e47b884e8f6b23dc3da488f91ee22b237bc8e50ded223647186f69117238437b45f9916e17e22b0c8a10ac113de44784f69113223427b4853911613da428c89109ed213e44484f686e7214c1b947f790a20dca3dbc84f06e5041e3fb8106801b1edc00647c18f8200323dec7bd00191ee63dc800c8f6b1ed400650c18326026427e81729e0f14ac78350bf805e12627e6c4811f993f460418fd09f9f10bc7e54ee589023f3a0bac08702e905c6043817082ef021c0bb4179810e05e225ec483097912d624184b4815b02140564ee3810a3b9205ac08501691e4e3a0879282e7021c0b9456f890a15ba04ec0830139027e041809e812f020c04b44978902125a067c33f019d0d8619c83609dbb1d0c76e46498e86192225dc483097512de24184b68c07121c30144958902125224ec4810939126e240849a8933120424c4227867a089a057c085015d154e04285528137020c04d4099810602622cdc7450b3502c629c80b091ab120477148af91aa22ba7d1c18301763e8c04850bd80aa04fc01584d900f142ee1c8814106aa03d285cc8750f9542de37287b0a16b14d428847e1807e02343ea88f70fc242ce0e080a2a1630bac1c850af8c3a18ac38947d791f21f5a849c4ef212542b6024847b0f961f8c43f806d00de028c05284a7020a10b412f90a0a15718443dd47d78fae0232106c7cb0fc601b4051811d03620832851c051214542a622e90a785e20caa852c60504f218dc32f50a380a60e42850c06f00da212e1d1884aa13f1db4302868a9eab3d54143509d919e1a1284dc4c1213342642a147d390ce1f4a84cc897212f41d40455095898a150a849c14d01030aa403fc07f001e020278bc3730dee3c5c427425985420e42128c259002a0942058c08500b20bd4058502f8a5240ba848c7290f09423e1d580f4a11b074c1c8508b800e0592810c529204142262778078a09f0aac1c84d359a6a06348274d359a6a061c6ff50878f7e202a42ac37310e22152402c8f91009421672981811c35420e485908191da1d1a83fc6650cc617ec324507d84f20c3a83dc4810a26125a83ccd551c7e05fc70650778f9641d647c87d6a0e730fc6218390a0e315c42dc504b890200ec24c4ee786763b9a820c5f320953cde79b8314905f4104417506f809e00ac03b506d8f1e0bdc35a5067886a419c0ef43cd867610ec1e6506ba0d606340c08d28a0d734dc0c38e00a0d30cec1e6506786f611da832c34101f5200e40180e111ee1fb2831c44706254136294904ca0c318bc12a505f829e084a461c8ef1185)) (q (ReplayFast.packedGroup 6 0x3ee42a252e986a603d2973c7dd01194b9633682b6a5c7010c25344f19f7a1232070c12502fa02ec07087ed1df23bdc27850ff805243fc81c52e18a723cea919c51d24654b7e29c90388d471c643a3469d8d3a13fc35152dd80d23dfa3aec75d0ebe14428f9c039099a47ca96dc2f703a202ca96cc4c10a811eee23c84c70f754b5e38e8748a5ab1d547d852d380b614dc79d4f958e420e7c1f08f94a5a31cac7a685190b11113e211844e881f103c7e443cd82d60f32967c3a10e923e0422752cd8be216ca965c4f31132150a964c6bd11c94b1e293854325160292962c6730d414b0e28a8548a4df07042e0926f01454ace3ec907510ee20dc959848ea5831b2c29c86b2a57f4a0c4725241a482240295ec4430f254aee02480a2a57311d419548bb806622ea159c21d04c60aca95bc00d256b086410f821d10494a5694a8252a567010c3e5887f00da01bc25483a323f94ac687788bca55b1f5c9565239a472435a412c287104a1852957c5a10add4ab644b929aa557173c051518f8da2463a7abc12d1eae22f2954c50f0d3d4a9e30292a58c6e09e432e482591222092951c0571e894a863a48f8108994a7e2c390e2a53b065c86b529b8bd2150294cd2890a814a5e0a7813b0721447e88f87c8a52b085c00651ad8d461a7c3ae91aca2db08648b652938c4e4522948c5d3094d4a3e23a8214a51b11d4196528b8fd6227a88dc0bb2235234e94288219042234a944c7d3113d4a1e0219180a50b0864118528391022262940c89d0a853bc6778808ca4ff3ee4046483f9df220fa93cc52d24f149f60019246a067120c819527b8c860e42417c82f106d49e60dd80a6a4ef006c03e527586f60ddc0ef5273822a0182938c6730d6949be3f58892a4db14ac26181411f52123a927c731249d49ae0618390a4d3123c43c887b103e1f4c1189267800601ba92dc4c324b54996294884ea113051c84450698ec241a2931c11d01f5498630288d4a4bf3cac118483d884e20f292ec6052291496e790861120d929761408a5ca4b300c428d91f0a4af18442485255809214ac05152538b2e12da80fc48d00da15c480f525189de01fa927c24b06bd45be273916ea3e3138c8f8522d8b0648b2926d001087e40e2819c5352065492e16f82b0a4930b7c923c66d0565452e0bb914b02e54916151825491cf136429b80550972239c25b522780aa489a921c39b0e914906413828aa47f0e2c17d523d8432003291dc4d7238948e621d8176a46f1f8c4028faea46b22843b952338586026a278c03f09e148c601f91c70f961f244028ef909e148be0d98140a45b133424b511b88f601240d9800d223548ae013922984de17fc113522789b64712912c391028a41ba827c297209d488e0a8813d072148863368688a16302bc8588f3aa43f0eb41b0521d8176482290dc2f505ee0e42858c43f21613c36016804f1e19486606281768ed314440bb87690795404608e80692021485e24b8499242b18748a15213868208ca908c23d004d483e3178ee4a41b09e4332520b86ee076a904c1b5240f17040b052058bce16e28c0c1892302471a807c149201d480e17b80b2a403192432e508d8a7202ba318c5190c6117160ea908c8b87170c2e291ff8af22236453888ca3fb09847aa88bca3f7146489d51f98faa47de77c91d0a3eb00e48f9c51923e3160c24b503da07a07d28f7c03f239547b60a290a2a3d7007412a51e9843208ca8f3cf7110460a2a8f2c6b50c961ae28f1c149026e0e428f0c66d056e3c2404751dfa3aa022a85ac483216947768e581f523b7204c3f34f5d80563d728ecc02d00f1475e02f8390a3ab1f548e9cef9239714b48e544f1836613c405151d1809214ac8e551cf8b1612b48e6c6370cc1452e21d888a8c6318c48a551cb8376028a8e4c03f00d93e7e7cf808aa38f049403651c58a6a3f628e1c62711a93bfe16f82191dfd47060148098a37f1efc3de43bf877e0f0478b40d3843208bc06987b8a37b18fc32f51bb8a3a0b24019809ea16b19cc85a51b98a3a0b0c04e4fa383823e8a8b7c51922dd44be016912ea36f14b40e080a6a36b03d439980f6a36714e40588fd52005435629c90d4a36302347cfcf9f091d46be33b91ad8cea1c4a8d5c0f501ee1ccc1af51a98e620d928d3c0bb03063eba8d2c4a905b2468e31b86b2a2f345e404651a18c0a123a8cfc4810a3214427f7c0391fdd465e28c9196a19b19cc29a86c52199467631e865aa16714b4859519b844618f430151998042094a8cbc631209545f6140917d1e39465614e866481ff12a47ce8f0681f303fc00980f8a3271f5c3f151918b8e1c4a8c7d0c905e602c40e881cf1faa3b64237832aa31b010c3ea87d910fa1f3443b84a91e3a123c246918b8bea098431c87251182224430a50ed839643b28c4c0c30b3616ca8c3c637095146161408f82a30710e4445517ba2f6022a8c0d0770115452e33982bd229545fe790917da0ee02328bdc7d90f9a01b28bcced50fa945de29c9000a25300bc894517589ca01e28b9c04f09ce3e2a8b8c77d0e253b5e3ee87d50f7e3be476b516f8c4e42fa84bc8ff212e1f8a8b6c7b51f4945ae31384e311a945a62678498a2cf18dc8b2c5290951458e01d8631093945862f8915f8f661ec43ad8792a2bb1d7c389515b887a1d9c3c94f8f8c4a3e3a8acc52d2185) (q (ReplayFast.packedGroup 6 0x402e015900aa903488c03e4f8b809e3e2aa3fc1d1209d51f693f8544a8f700bc2738f18a8f31a04427538b809e00a404c90ff09f24e2aa3bd45b1137226c90e5475859e3d02a39c8ed10b53b5676a8894a8e3130441b546f912a3be444b883105be49f4477546d82e61414057546b903620caa34d101112d519e83b8070a8cb00fc1065463885a097c08190a0a8c303a4013545f9db20cb2a2ec05b2475516e292929aa8b322a447d8774a02b121480a5457836202ba90ec17d2439515645488faa8a7138c802545185024f02a27c59d09693c0636b8f00a89b146426684958c4e12528b1c51922c5512e01784d1092d5126439887b10ee3be43e98899014a01bc18485429e2b3c54117525fa4be123aa20c281007e5102a23c897000620c492352f389864bcaa22c52d0145510e018809ea88301bc77fc7c91df21f2c4188efea3bb17bc2a85183809e435235bc1bb23b90ff61fe91828d631adc28386b0a87f147404f543d818a05c2872c48300be4392356c18f19d51a9e35386ad0a2137e60e08df8a877060c6b75439810e020c83cd06b20f150de39980f3243d502e076940aa86b098c45b54338e3250c61d28748a85f0e943a5542d87421d2a840d081120150ae3a987748263040c1cf8131089d50a61ce94278e3a4a82a12c0690515508e38b8748a8431c8c1a6541f87525076396835ea83703b40d2508b88721ad27cccf9901153cce7998ef7056a0ac427a908aa8331d243ba88a111d53bb67768232a59f1c5c967541787561cc41238362a82b13548e24045808a011c3fb51578faa3be43ee87bf22ad469629591a490c7218c3ed5413843208baa08c2d90655503e7a287aaa81b1f34035540b810e020c0d64fe38cda3f8aa04c93b1272009a860c1cb0326430404c801b09f202ba97bc43f25ed501e03d92f9209d3e5e0158f96a80b0ecc1c85403814e20fc1895401805a0d4414f824ea7ff0c441ce8312a7fb158c2cd465980f2196403b53fb85020c529fcc4bf275d4fde02d8026a7eb065c7a353f3824a0a0403553f191de4cce77c9332a7df02ec91b50c58a5a43129f6c2df27d723bc41f8310a7c700cc9f153e98a2e02629f3c5171e954f9601982c501354f8e162809ea7c31f3444c85478bd2151a9efc3b305594f761c582aca7b741d444b93a8a7b30eb41ae53d7855601fa9eac05500f54f4e17992d2836f01140db80a2a7a3051c03f53cf842a084401f811d0362447e88f806ca79b06c408e820ea0ab003c82a53cb80aa12e29e4c1d11db14f1e08e8070a78b06c408e85e704254f0e293803f0a864a2403753c1898a23949448f1ca77f013c2a953bd90164eee3df82b6a773068415f8096a76f03240e48172a76b0eac1ae53b38342025a9d8c359049d4ebe02d91c4851f0a3c110824ea75b1814128420184023cd29d5c5250a894ea62928542a55313f495453a7805e126a9d2c39b069d4e8e199842910a94e860dd93469ff714e41798ffaa73f14e402d864509711b6e36d85150a994e76314851d059245228d2c0491df221f48d280a4a73719b41dd84f710a220243df8165000e4b929ccc83710f21efc4688611043219b479692e50d120d041db876d08354e5e28e82cb01394e562238314a21b00a428d910ca7271af43368545119b23343425391898e12329c7c04f271b40e49c5d24d25ed0ace15988b6a713010c25453878bda15429c2c6290d394e0e2f685b88adf03342b753818f021a729bfc46305320cb241ec83d056d412e267904aa3af01748eb537d8a36125a9bdd0090fa94de62c5811d0b654dde0fe8f731fad4dd6263803f0a4e1f543ec8ef90f9a0294051806f2676040c216825f07463dba24ec03509394dce01f852725334a640365371828e16e29b7c10f0b5d4db602184c300d94dae14e8250a6d3008400a80faa6cf0a1c7be8748a5af0d3c42392d6a6cb155c2bc52d791d64b5a3e3c27d0f8d3f0e01f852702823f0c99d536380b614dc25b51118a6a44429b0c22d07d94d7e2638540a6bb003c8f5535b89ae19929acc03701f64d5e0108254a6ab17a496c53538a564bca9a8c997136a036c4de534f8a4e15029a6c18f01154d2e38d8748a69327ec29e89f6a68f00fc88f806ea68b02ec9938164a68718fc35982f92683016c7ef533f97620d14601533da0da4cea084c10d0212009a99dc4c700d94ce629380a4a66f2e4c01f8b22a66b1b34332513386720cfc8995333912a150a804cef71df214b4804489b9012226a998c6c725893cae7958234a65f00fc0248ca0a65b21dc247532b8226009a994c50f0a0a1b3431d86b2a64f20243ed8090a64b1d3c7e5877511422422991c527014d02a6024852b01514c8629385429f7f143c27e8fbea4871c74921531f8f8a240a98ec8ed11ad4c6e42b88faa63313bc2db53179f56123298ac5230a854c4e287850526231d0c3a086aea61f00fc037530d80ba12e2985c03701e94a0635e92c69f533ea4783504d862641344229280a4d700dc07c80f7067249aa984d0a300f94c1e2cd84af895e16e27d3c5311f4d4c1635e85449f3300fc7cc5303805201e2980c52510a54bfe02484a8a5fb10fc17d523182fa48c297dc17f011d4be608a810b00f14bde03c807b04ce488a97ac02924653f8e7f18090a5e7012425352f18a72400a977c46d04294bb628e8f46a5d7) (ReplayFast.packedGroup 6 0x1712a85ce19097e542c014903727164e3413c82a309f214e404d804f211253fc7658e7d043218441188e571c3e37c440b8ef72439544617b950f85ea488aa74c66d29d1543691185b8aa0f17043368219182a541aa85ce191ad1542614b86410cc5541e40b90fb06124a127c3c5391f0d54161a283ecaa070b149d8425985220962a7cc0c902f153a6a7c94e89f0f0a8ca7e4e198982131ca758e1919f13b263368c149c3353ac7c38029097e4e3427c809b0a724e2c81b82a3009e130484494ff1d26130476484c10d7a37ac7288e1911364eaaa7fc19b059d3e1e26094eb097e122423c8f871aca352c35e93ab112a53fc69295018cda30f2a7fcd4b0d7a4eaca7f8896a9fb013c01694fd00f953fe7da8d4b0d7a013c33694e91a8200b4151807d1ace14e4a7ec2a3009e480ca7dc2f51ea719047a9520382a2488c2e29202a9f3403488a4803824a48740be80bb100553de0da85c10bc153d67da8840a9e706049cd54f18b82386aa77c0c5032e03daa76c0c503324c2aa60c2c5298153ae29b84bf00b612e432193af25f953a63088684a5fb3cd497e92d2a72717a49c954e783b605a4013416f887605bc0ed538d809e00a49c654e5832e50f2466c8cd27554b0633992c0a9c706340c78dc8a9c30214027802d1fc9537e7298e1b243a37b2a6ec2ef016610d41944801900253740c48e00a9bb20046e15211849a4842a6dc2511f0a0cb28ccc013233153660c68e52a97f06bca5f81aaa9af006c0bc54d5831a5322a69c4fd0a1e1a82a68c0592161533e02d8f35039e42c2a66c7430e8a016c25e54cb839605d29e4c2bd0dba18a414e94b904a20ce49e454c99c7e063c6e554c785de074405653c9918a4f2417582ef22a652de23782a706594f2679d80b3064e015c9e4506f827e41baa47c2f30d9611d4194548da4fe150a7f0c4c70982332a7dec74309793c667de945a987b149460ac5c1109d2f7e08e827900e12f5e1a083591bda218e09291c71077000406f46f58dba4e12376c29929811b6e2e081b502c5154e027802b1e310db619f833b02ed0dae85c9390866313042a14115822a531a174c4c12629045608a833706660cd423c808d0fba1f543df87b5007a52dc2a94115822a11e419a8337011a1f543da803d1dee1f743df83331e120ac427a8c8f05b23b8c0d881cb02ce2f5a08ac2e9022a0c144314115822a0ba4163808d20ea225c3ee87bf103e0ccc19a8c77182a3c241588fe1291e13cc6478b370612489c2a184c118c90ba617494c9185211e419a8337011a1f543da803d1dee1f743df833321aa0cc4a46904709ea2f7a198c479066a0cdc04687d50f6a00f43ee87bf0666072ca5b80ac85d302343ee86db299221943df86f506da0dac3768333066a0cc433f8c3d17ea06341f582b105d21dc4450883aa99304541608c28a98f1b6c5d041158db604545d0549b853e01daa46cc3d030e2f5a8c8c5c92321520e027900a822b0454302949b29054eae2f493aa9e130ccc19a8f08822b1b6408a52eb8bd214949754115822a4aa434e876d2702218c1998331187a02343ee886507d6063c0c38bbd21da2f5a431cc3d18522fd4a4688630119045636d81151741531641c889ea9874bac04541158dba0452a60c35104a152fe0628178a97b1cc41af51539faa454aa5dc745022e0e42a5cc7430cb952de16c82b0822b0cbc64782f30a7219cc98890d50d6a0c9c059811508863b62a5ac6b529671e6419252c18c7e4b029d6d3ad091d52c6231832ca95f04d483754ad821642c2a41c629182950a61ac8250a4df14b4937511b8a56446a90bc4e3242d507e18694288263079c09853a18a5a4e8299ec4c726793e8e2e08fa2a68b060c9a252f38a564bca38cc7190e914b0617992c0a27b0af489e45f988fe17e22b0c47d0ac14e9628e9482851f00b414752ff8a564bfa9bec71d274947c601c91f0a5ab10ac96a52db8a724b6a916c0392459427684e848ea4971014a0f50cb806a4df224ec51b0939103e396840e8cf319e486546db8db6492aa55c2c10dba4e02a54cfbd0a85524e3da87c900dd3c260468f09056d3ef67de848e8db71b6c23c8337066a2cdc01f9492a94f0aa436e8629293b13bc33246dba93a0aa4632805509b63d7436d549d88f20cdc19a804929271ed49a6c7d50119411e1998335056d1b6e5de86db2926527402a8337066a0cc461e8bf5269a063c3ee87d920ea411c40f87f1112e037ca2d811d091647641198c14a93b149c5fa81891fae1f543ed90750bd206ec77c8813112e151405381f90d760b64222830b18520b04a4e5493a126492e9258c288db71b6c63b5047866e0cc4823808aa497524c92546db8a5e1b6a95dc89728b54a4695d9291269d52963df92e4a93702343ee881f2935528e151807ea9431ee43f2508980564222974c14925d1527e0c881cd287a10c41074f119e221abaa4ec2a906494ec601b93b0a9370cd41988232a08f411c3ec549988f23e825efc16517bd1f062938479066e0cd401f84c70a861f0444f54978a3622ea7e8c0351fa1525626890bea9271efc97354918a3640927f0c33506623f82a47c335066208baa46c3330662063422383e6a4970ccc19a924aa917010c99d54898a4613149c454879f7a14faa42c195078a07340b854838596026a370c1a32381145628a86e10a99)))) (q (q (ReplayFast.packedGroup 6 0x30bc64684f30e0a0e341c4838f17ca00a4027808505f6089c87f9039015a140ca734be585f600a4027808521fe40e405684f90a06026c0ed81691da634aa279c6bd25be0b6427994e91f5a2f92279d2df05b21af463780631876348427985231806302a690c6bd0a86225c44e88951f6a20c443a884510fa20dc9ff8c0a98774b7c16c802918de018c81786bd0a86225c44e8895108a21f4831884510623ed41148f13248e0c44a9a8605042e09e461d82c504a5290e3c287aa931f041c6128b8516d231bc5ba85230d7a0cc444b8875106e2d847da87431e26181415184ef0cc1041e0838e95020e30945218d21131e3eb46b58e7ca8ef17049cd538d809e4222896c7bf24f520be417927a931f14e47d684ef0052013c2448085271a1c043878fe5131e303a6b5c8372a5221e2690c1071ad1290e0838d6b1d9e31fc454c5391a41041e6128107148622a48968e38a47f0e1c91f538f8cda4272896c6bd11523eb4896538b8c22497a896c66d180638ba821c435080e11da7d6c4ef054640da731c66d225938261f08f769bb3085c9234d738192009a601c611213928fe19c833d04a922a6014804f010a13bc8449037054622a451f938f271613e429c809b29fe398c6ec8e09106e410c90e4a3f89121c043878fe51806263e31a8611131d22a681b86bd1152148451f4d39847e0eac205835c9487041c5218bfd09de4e3429c8e5c9a5713bc81b4a43984a041c014804f09de422481b88a9054613e429c91c1013653fc71294771bed28fe13c85431482227432a8651108a28f45218a3f06221a8c2fa826311d222fc31c4d2189de4e3268ec1a3012d22a6014804f010a4e344998fe4853f2264a2d4135805604d406180f6820f041c61282d109de27da08fc58b0b69041e4548d73005a22a45c1804f020e0bd417b82a32901041e29c88a91a720a7c6b28b83009e309477181b105463d4c08384f528b6225c40284ef204e53f468e8fad1a55041e151802d0a462e0c027847928b6225460a8d2b03aa520205cc2db05ba1eda025c0b90096047c2c78106915330944548d2d1a4254e669e95378c223c62a96c2d924f5409e2778f5c9a472d942e28c151a45348614f88a91a96148c6968c251a9e516c44a82a309de2d9423c853929fa3b2469148a9984a54b445482d10a461af4198889710ea20dc6a484ef0d9a2b9a5aac25304aa0d6416948a9915254b429186bd08f20cc444a8d3b054613bc5aa853929fa540469048a9aa5a309481388a8aa6b21144188fb527fd4136223904ca7ff19b4789924706224ffc001821d051212a441188bf0565409e16c85230d7a0cc444a887d112e20c47da82a309de3c4c92386050006461c3304b5184aa2d3e3028f1291531af4a9685230662225c7da8f130c0e1834302866d0d0e11e442988a9113e205444a887d10ea20c440282a3184a13bc3308637094a2e2c5c385db091a17a442d4b4782160e42454c04f1dc61af4a9685230662225c7da8f130c0a06c4151802d184a22a4a9a8b4f204d22a6151804f09de3d7429186bd0662227c40a889510fa225c5a58b470bd222a25a7c2a3005a013c277807d023a148c35e8331112e3ed433686870eda3c4c30281b10a72227c40a889510fa54d412a825306721004a7e953303ea2d440be8b4eaa6b0a8c016804f09de01f408e85230d7a0cc444b8fb50cda1a1c3b681b10a72227c40a889510fa20c410b833d04424b94a7e9223066610d45a895338bce3faa5a8c8a903ea05f45a8552d8d7a0a7c612952d24063502a97c2f7290313bca40552d853e359c14f8d330d7a4eac336829f08f2225429c82a316e613bca7e8c3d1a4953ae61e889482df04440b752cb836a54c2454c875106220147da84790cda3c4c42986870c0e183442d848c9147157487782b290b71d442ac88ad10ce22a4460885b11460acc2bc84a90006491c97282dd243a3ec40c5902c853f013c0428483053e00a47f288e6a4f719b488a429f853e489c6b95203906e184443b92cb21390a7e913829f184a53ac41b8d48853f14dc24194e1053e13649c64ee989b6236c93d84b8853f0a7c9138d4e853f54b469c8537009e309426c84b70b1614942f4945b112a223ca7b8d2b1ae614dc02784d90972191c25b859709065384016920300fa0a7c77485c52a5d54c60c0902caa5f0bdc855552d8d7a3094a96889d275154b635e88d10906538401684d90a6e013c25c84b70cda1a1c3b682a30c8601f42d194cda446386670c90ab086a110c3d64e19888210cc3d64c259c3230946378b31166a130c6314b31898e13045984c6f8a6e5332612ce1918fa1d143a184bf009e12ec2608b7518de309481b86bd04f20a8c605861111a7234c7895523aa4639c2a95ccd92a531844a93c8d10cda5484789552589863afaa91c2810c224a127d6c17d1f5954863df881f250a0c2488a551f8d7a4eaaa75cd4f10ee226435e93ab1a75386670c8c79097e131c26094eb165e4ebc5a154eb8e1e1c042448085009e53ac5b98c6d005240dc7f282a3181218d4a85c611127d53ae027808509063f9401493af17113866a758e192a16545a410c66d250a2084344551d9d82130c680551b8186031c2cd5519800e0392a79cea9205e53ca94ec197006646d498580f706aa15f42e287130b924a72a8bcebf2a2b130c67f55138442) (ReplayFast.packedGroup 6 0x5545eb87cb100a537a5ebc2c502aa37b4a6f812502fa201c03887f110ee09e45eb93ac98074b2c4088805180520ee41d90b900de01b413c811d03460d64a818d4180424c2a699c8370c220a0443d925f0fa6499a696c0b720a120ee247848d0c0a15c441d4d238b8253ca690c06d00de047413c93589a3f1634418866d22020acc68cc5bf21dd34560208d68984f000c01e8f3b05b2491a189c01d16a901060838c25062601046138e9a995330547034c3b91324d7a613cc3b0082309ca2e8e390a4a3454a2d889710ea20dc6548e5e9a2b08a4a2d85251d2232a644b8875091e22643e6889510fa010c9c4948b00de328645e826102563d5264cc2d90d6130ee0208ce4984f010474c4c0b8302300e1dd86da9147010c2918897112a226443a887d0f9a4e442479389231601ba144c1852089010614480411146300ca2e8e5a98071af49d48e4d112e21d4247939111321f3444a887d0d7a148c2a3d3c125c64e24a4582850e7e041445e88c70f86151c0964b8b918222942bc854781aa010c44b8875091e226423c866d0f720cd42a348a39cb2010614480411716216c451945d1d01228e14480411716216c73986bd11452f96366865c9717516c44b889910ea1f349c88b8b00b639fc140807100de0474092800300022f9440288190ae2016c117834101f241640bd9209247638925f2d23b1bed2e2e44c87cd17163c847624b8b912e21d424793910e4a22643e6889510fa2d2a5c3c28128ba3a0a5bcc21916b70d141174b4b962a39d2020c28916962d6c0204b6d8d7a4e525b0c27927810106a2d86bd0cda427444b88752722183430380411f6a327c23c93010ab21d446478c9323fd010644b887527221af47da8c9f11321f34418866d213a181c3068125238e15cc038800300820a1492392e506661d4c64988ad01712d7e971937929152d6e5a5828928b6517435e88971f6a327c3368875091e181c9c8872508f240bc5ad88530ea215644518c6518d247fa5adc6bd112e3ed464f8875091e181c9c8872511321f344188125238e15cc4518c6500e2000c0208c69050a491c97280b90ea622b2451c52311452d2e5a58ed096af09e412a4b4b85122d2ca2d4b4d8ae24d625a5c229112a21f444c87cd112e21d424793910e4a2c5458cd45d1d892c562918043271201bc13e88b8962319c4588455d8aba43ba144cccf0512341442d8cda962317a4a7b888d8aae22349b242899a0e341435e82890a86148c585d45d19f10a266828525112e21d42478607091a1c947da86bd08f219b442986870ab21d4414480d116762cdc8ff483b80660b145854289a8ba225c23c866d10a621d424686bd1f6a1a1c3a88559091e181c3928289162a2c648ff4289912e11e4336885310ea123435e8fb50d0e1d442ac848f0c0e1c9444a887d113a21143f78229162233ac831939503160b6c67c8b3b166e1bdc456882d11820a2431c8127072e20ec2544b11912e11e4336885310ea123435e8fb50d0e1d442ac848f0c0e1c941e88b3b166e5162585c1a306b203f40108256960303543da4a35894e129402688b8885f065c90c41fb8bd207ea189c107184a0c4c1be83890e6e1d046378b1116b22e145b48b0116ea1af496485230086496c9e08897113a225444c8b6104f20a1443a884510fa1f349c8848f25c6522c8e385710e4a1814082811d169a4d641ac8b6d08ee111c8318a39146a10bc3e34313984a35bc1898d2d2a720c4c58585391a9d2c2e1898d4f020e02c41898c9d1a5a2d946b78c250cda2d2c007801d007a015c02d8d4b161602cc17b825928b6225c44c88750f9a123c8e3860516aa34525a5c0b1015e2c2c91d8d4a961708a42918b0b0d76516c23c8897112a21d443e8d23091e4e2415090569617148c23c93c111ca225c44a887510fa348c2479389072647f2189c3131ade309442d8d49020e309442d8c9b16b62d7c35e866d213a151ca2e8d4090b71af49014313862634ec1898d6f184a216c5a58b0a96a714dc9a04b4b8d7a2e2c5c3866d271e151c6b3805b161f14dc97e82731fbd2c2e6b78c2510b60c4c9698b0b2592359a585c897113221d43e6848f0c0a2c2c007801d007a471c037827916aa347a585d2d31e76148435e8d671147010c5bc485b8626041c65443139ade1af40838c2506262d4c64c8b570cda4e3c2a3945d1a65151e303860d0d7a11e496485232782225c44a8fb510ea214c43e8687272215643a892b127110c4e0838d6f184a2c2c16c88a328ba1af42a386bd112e227444c8831108a1f3492383130006471c99d81e710b600dc68d485b912e21d424786070c0a4e44392889f102a22643e6889510fa22744228831100a3ed435e84790cda491c34383110626000c10b833504f2471c99d8b0f16aa2d2c0f8852310b6214a451d45d0d7a32844518523288e0cc2585c1070a7235bc61292d31e76003c00e803d11461af4336909d0c0a2c2c9f08b0fa38e01bc68c827916a92c2e35e852316f1228e35e8479161e2c2c6508523066219b444b8895109e3ed4418887d1e261a1c25384a90c1a181c3a888a296f323949e08897112a226413e887510fa1f34246848f27124b8c8e38725116e4d9445388c6931f1c9445ccedb116e22fc45c44f383ea02dc9314107984a041c2798b791902309c7d68d6b182513ce0838c25131e)) (q (ReplayFast.packedGroup 6 0x135c2f88643096e165c7f487b30f621d6c3c992bd088242aa58aced119a201047d68ff30d762d04114808d262e1f543ec887d0f9a21dc2478725162a3b125a0cb3f168233ec291822908f2023498b8fbb0faa1f642b8887d10ee123c3928a350b161734966884f0276199c470929704b20164a7d4cd180823eb48288cd128ba023483a889728b63972668ccd1011a4c5c3ea87d920ea21f43e68877112e123c3928b4b22fe415a668ccfb19a2417e29192aca0a34144768505d87520e42828cfad00825174114808d262e1f543ec907510fa1f3443b8897091e1c948288b1520af516c7275051a8b63342383d04f29761be438385890b6940e60208ff3a7b602327efc2a326693eb6020804f011213bc78282d113ed3d56827807e9e0b00b47824f2b811a347e83a92ba97af18143324839a4fe4c522ecc0331f5907f6a2e8e14808307f42ec8041097e2f5c41c8cff1953130c6a74b8b805a3e2a406cb8b218117662ec81fd1d99176602085d90a7202bc02b80b125b607f463e8c7920bd176602081fd0bb2072c70d45d9901a07f474a8bd7006600a465481fd0bb233fa406c1fd1d9a32a40208bd703fa2032444c14310a3067407a480d8162074423c8e9518fa31ec63b8c791faa4a5c2e083931bee33fc40682d90cda353c02185292202213c42890fb10fe21cc3df821f043a129c246848f056a16342c78725077d203663c80b118fa3f541c98539039e07440d88f3b003620346f6819d01ee03d485d8571068239e4246861105023caa406c5391e7600f49698ebf18ee31ec05d85290b8211e43369101109e2224449887f10e61ee440684a7091a087c10e81670b1a163c2ba83be995307f47654bd783fa35a2352c58506b603ea29fc6a50d5619720fec04103fa14fc25f84c709822f5c654802919c251746734ca99f1633925ebcbd70982131c25f8d1f001e00a46548cfc9a3f2f5c26084c7097e3e2c67c805b195314dc79a92d3097207447f94bd7898e13045eb86bd0a7212fc654800f005200cc79d82d929d2517466b4ca99f162c2a5ebc4bf1d0620e60148f8a8a7f01040fe88390a7d228e2918e929073228c41c8e9a9147228c42d86bd107211e42928543112a2f5c0198b8b0cda30f47024bd78d7a14942a1889708f2430468f8e229717003c00981cb032651b2451ced1107314e44518b8b1072003c0198031015e06c40e585251c0e39846eb85c1224920e64518b8b1072016c05892db2182149423c8c2f1856381c74892970b8219b48808ca910fe21cc5eb4e758ae24b3241cc0b125b614e40578f3b039e0b6429290c108f230bc6158e0722a617043368c3d112621cc41c8837091e3984302825929823a141dd82b49717228c29c8e75001e02bc0e58b8a9ceb228c8608b8b8d7a11e42928543112a2e2ca2e95011c2d2e2e35e85250a86225c43a848f0c0e4e4439288990f9a225443e93c129124b8ca45827d0e7a18e42ab8b8a91473a6445186bb01624b6c29c8c8d19124a5c8a985f108e651741bd87b11fd608543c581a10f0a3d3437f8b198b364b32451c8a3163138961aa80f891474f044728281114514fe02081fd0a7e33940208df703f914fe712853f1bee33e4587c05b161e4b4a29fce251eaa37dc35e85391cea14fca2e902e9f5b0b149d9453f9c4a3d546fb853e9eab37dc741d45d19f538966fb8d070a7238946fb86bd0a4614fc73ac00f00663cec16c8e748a7f11e486080b125b614e435e8b39167a330c8a9866d06f630f44658895193e14fc3b685e720b939d6a748cda9c4b34146fbc02905ff13bc7c541fd80820bfc0fe4d6ba09e04e403f42ff898e130417f84bf1ac6151e29b805b0972190c97e42ff897e12249d784bf05fe2dd45b9814d0a8d07f60fe8d4c8a8f4f5c8d941fd8a4a07f40208d6f0a8e35c2691d2e32916162c08e92cc8a8f151ca2e8d628a8f1af42a1889710ea123c9c888990f9a225443e81e10a8d2d7e3e6887d16bd347e2e091009a2b14dc7ef4c259e421f2c3e4887510fa2f5e9c892e30ae22b9e2c592cc95cb03dca8d92cc83fb07f4652414b805a052ca4d41fd96fa2e040fe8041029a35bc35e8bd705ae13bc03f8ae70caa2b94601c6111a892f5e0fe8041029a35bc35e84ef00fe0aac14b8fd50a4a11b410985e70a7e225c43a88371a8928e614b84ef297616da0fec041009e0534897410788660bea020cc25020e010468a81fd1d29233e24788cf0d1107f60fe8e529077030c01347cf8302300a0feccff1d9634cc0fe8e788bb334cc73c45d5a8ba39c20feccff1d9611e40fe87cb0f9221d443e848f0c1a181c63b8c7b1a9e010c29492e31a3e12a20feccff1d9607f42ea883b023a1f3c75484470cda00c423c8c7d18f2386c062819701ee4c2c2b88355091a21cc2ec80c500620214241805b21ca009c111929c8bb321f40628ebf205e4b8c42785bb0bb2435c0bb81d5202e11dc51c483b9ad601b23e7c4791a92348a2eacd6b107507f667f8ecb17ae3aa42238df70f921f3c43e88131bda04940c581fd03e617540d885d325c63cd475f4bd79a6639e45eb8e1b1bee1f2c43a848f0c0a066c9f184fd06da31f47128291054217140b9817501920f141c84e5fa8ba379a712c19b27c613f41b682c500664664a6082532a2605ca6fbcded238e35ae0218d4f9d7e3526a2e8ecc97af) (q (ReplayFast.packedGroup 6 0x31f47ea47c791f23852189cb0100d9079e0208bd50e0e228c058831319ce03440f382ad07260ebc1d5808d0fba0224a9582d1140227d44f8871d0e9223ac423937d069a45fc2238e4a83cf339c02088a317aa0c4c04687d910ee1f343ee881f0f8e006c007803d1a922ca447181e71c592ca62618e710c220a0492b806b0ae240420f3c057007a003c00d8041011a1f6443b87cd0162022498b88e300de01b480f8571181e304c08e80fb1652303405582f7139a0e440f383a913e930364f7830920451f1e02088a30e0e2f54189808d0fb21f343ee87bf011214e479d952b05a20b644f08281050a38b47388c0d1822130c021866d056a46c403686050c1a048c500853f0f8e10ac5024ce7862601045ea88a30e0e02343ec88770fba1efc04480b10a72376479d8d152a560b4416c82ad19ce0ecc1d5899b13e2049406d92571c593766189804117aa228c04687d90f9a00f46a48dd90986392c6f393f31ce13766471806d1c5a04946e74d498082228c383808d2a561f7268ac041011a1f643e687dd0f7e022429c8f3b2a560b4416c89e119ce0a047168e711a1304949b64c27806e403a5f6c8a30e0e33fa189c31311461c1ca8b431391461c1c5ea8041011a1f643e687d50fba1efc044853908f246c43028bed062609e46848c2700dd342615080b10a72333459a8b3319ee345402b825905ee02cc2e28d09198134662948c149a2b2ccc59a80b10a7202bc79d85c505b2491c660800718010c4e01b8313006e14e479d8b5519070b646ec4bed8082228c38391b10c0a02343ec87cd0faa21f45f68cb91bce3c7413c8c8197ca2fce31b8bf18a524e225f6cbd50082228c38391b10c0e183498b84790ae62fcc67f803d011a1f643e691c717da1f543368bf097e74c5c2b991b10c0e183404687d90f9a1f543ee87bf0a7211e479d82d90cda3c24923800319fe2fc643e91c700de2fc472585292712213c68c88bc97ab1c1c45180412a3a3404760917f011a14a48c64707914612240278bf3029a2f5429b84d9096e42f479a807f0b2e0744a2e870697ab2fcc4518c8117aa3b32383cc830e0d2f560a684ef00fe013c8448f05091211e429c92db20063cec0e781cb05b23384308870718be2f54294950729d11c1e155829709de05343834c8197e605344518c7f190213bc03f82ab23663b3a5f9cbf311463522600c17f264e2c525f9c8a31a2a395c68a88a30082013c6008bf317de393ca888ee3011a1f740a38dc909de2fcc5f781b111f237fc7c395291c59393e020808d1a2a228c600804f225e38b430895270fb934564518d1525e23b32715c4ef164937f604687dd1c56549c73e4d15808230044518dfd1d9a02343ed8813028e1f6443b8d15092215c472781891bd9393e0d884ef0d9a542463e813d023a07d40f985e7088a16bc3d8859b0f1e1c449114d1589de18147ef8d149bfb228c6fe8ecc9c57184473c4dfd809e44bc0208c01114634546fe4e19867203ea6fec08d0fba549c027912f1cf13456277808d0faa013c23c8611181e175460985291a2a373c81388db052e17147648e029a2b1844277808d0faa3bdc90e8e03164a07540e98ce09a1314a47644ce7a4f6373a670cc0f1826413a668c5e7263130064518eca9653102c16b4b1582fe482251cc2792669228e51c8e9b28ba228c2608e911473228c26084c714721af45948b15114612fc51c86bd1da214dc0278fd8962b228c2608a390d7a3b12585c9050f1128e602088a30982131c25f8b1514722c2c9fc8d0697d71db464f4b299d063422585c041114612fc2608b151472131c67e80411146131c25f84c1162a2c2c51cc14d00fe09e451c92d305b23ce251cc279029a013c04687dd20ea211444b831105b23cec05685210a7207442a285e7055631c451c4b158082228c263808d20ea225c58a8b2928ba4eac6694b29962a01040469075112e228c9d58fe0962b010458a808d20ea225c3ec88770fba234445184bf009e2ca429b84b709722fac5a085250a8a179c321945d0b26165c6378e331802184492b868b0ae24c1c3b694cc97d72ca424194e1114612fc29b804f097212dc6378041162a02343ee88d10c8644bc2d19223193e1db470c4b2980822c5404687dd114613045948beb2a5238aa5f5cb4100812ca6020808d0faa228c26084bf08f22d047288be917d6013c8978f870d9a37f4a848c3d1652488a5a0d2eb01192ca633388e0964b181499a4b15962a01040469075112e4eac72e4b1591461304020808d20ea225ca2e93ab1c9d228e0208fad162a2d0474c90390d762c9459485f10f76023498b86050fb215c43e68bdf09ae228c5af8e9297bf16e45ef86649653149404692b328ba3a42592cce728ba14946708b29164a331e23c91b1011a4c5c7dd860d0c0e1a043ea884f10fa15642df85cd115a129c25288c1009a18e25afc08d262e1f543ec857116bd2e1e31b948896832c547d6804116823cac71d4b419d3251745a0808c9697148c9594b41a0ea225c2928b412566516c71b4b41a8b6331a58ac041162a1af47f94b1580823eb46688b151682016c29b945d1a122e1c68a84d70be2023425b87d9262e165c2c987cd0ae24f1c9834b419a0a02343ea87d910fa1f3443b848d091e1c945a5917f1d892c566688041162a016c29b8c6f28ba3fcc35d8c951a2a) (ReplayFast.packedGroup 6 0x462c25590ef231a11d4372832b04f20a5415390bd015a00f46088f8319b942f685e8fd4a31b238c60e518b853a11d488fc6e5065544762e58510a1ff16ec0bc50ef89560bbc860c4750dca458285ec5f11b2142ee37294b69fdb0a74372832c99fb06447f64b31898e130467e8b31165e463a376c2b90dd942e61d29366919f18444674c0f9826303c8c74ef19de21a2a84ec2b9064941c636884bf0c0a184466c84c3223a39c2831d1570119415e31a8660a0a3007400a8078a0931cc490f503980aa12ea817c03f223d408e3a086b09a830d646a050118bce4d3a807c4d523793fb606290ba9a8335049d84c118c2220dc43c881f0f7e49ec6089284810304fc0404fe189ae29027ecc32708d20b527d6c52b25653e1e046907723913a4e15c94289b6715c484a4d918e821ec2673c5272919335e4718d909603063c06d83d300da000c8f044aba126339c2558cd70dca2c0425f91dd1b66340a741c4430f6136ce37284750cfe122458084bf23ba336430885f11fd636cc3b68fd89c5b1b9429a863f1f0e4c347168ed896031b9474191dd16013a0e47184e919b1335e67384ab0dca11d47d684bf09823a4c66b8527097e02343ee87d50fb2234444788770be21ec43d987870eda337430892570d161a242b8853d09ea16bc2c585de9b6717c46d987b299af1b9423a808d0fb221dc7418295054e17c433f84891fd61ec43a0878f1fc2335c5979257252e41c27f0c63f238a196c8eb87290e1e18d2741c4751d053f6613c88209f5b339c25588e319b53b5e76b808c9f0f1b947274e83811a1f744688e829eaf164c2d74ce7a126339a784d19102f1339e67384ab1d2612fc3728f0923ba33fa784c475053a1b9419582d91bfd3a4e2558cb29d0719b499a86050d1217c47f64dff8a4e348604687dd0faa1efc77c8d2089e313c42a14d21a4fa0292673cce709561b942f990931a4136e626d93d49a43341c14e8cff0a4e52348d8860516762cdc5f2863f198e33e268accc71071339e2559093196512ae60684ab19ce345401f84bf0dca11d433f8489011a1f643e688771a4217c43d887b30eb636cc13c806b023a16e4879872b1e9a158c2c4819f1bfd36ce6ec87290cc9348626184c7097e1b9423a867f091217c47f587b10e821e3c690827900d604742dc90f30ae2495c7388c0f0b2e3b62690cdd90e524cd268ac475011a1f7446885f11b71339e25584c7181a36d2255cc0d0956339c471803f08f202348d893170faa1f6483a887d0f9a225c036811d1a2a15c42f885b9259a135c2c593531ce1345677c8db299cf12ac4718d92895730342558d15007e0a7437284750cfe022423c808d23624c5c3ea87d920ea18142b8887d0f9a225c036811d0be23fac99a8be5259a1ec467384d70c6e1d6c19292ff05721e1480b86ff0e5a4c1c6908113022e083c0d681790b763afc293947926413456255829d181a0c1404691b10c0a34545a593351a9f135c6d74d15a66a135c6a744ab9a2a00fc1148c0d0dca0c1404691b1262e1f6430285710f9a01b403785f109553946316872d04a1393e31f86629c5b0bc43c786b09bff4af41074dd98cca198c2fd86349b7312fc372829d0f6619943b68605244136ce2939321269e028c3408c738b9e213a257c1b1041d12ae13c811d007e1f5443e92cd0cba162c31b84ab095e00fc3ec87cd0faa3be476185270146430c6478c7328c5353e3e38dac9a9318fc32e4d15a3621814372829d0cca0a748d88605011a1f5443e8c0d0dca135c32e86371b7252246d94ce78a7e1ec2654c7b10f66084c3ad92bc99030eec0c38f331f49304613c9410981b1b942f9c5f32091153e28184fb0a9d2c5602d84b689e72c540da84f297db1b8c9c34bd58dc619922fcc35929d9087e10f85f896ab1b8c2f68bde86b70d6c2c28734969b31bc6354b29891e12343028b4c9603238c66c48a38502519c04647fb87763cca0a5c04f029646ca3e3c52925651ebe2778f048e0f051c89740419146010474a46078be21eba1fac5f10f6101060208b0f28ba01021dfc43107ea222a1dec557020a0abe09687fb114a15e2020c04111463b320f3d1811be101065ea81e70082228c6a4808d0fba207ca91925b1cf1079e5f681e7055e07844518d4f008202343ec87cd0faa21f401b80d1011211e426180431e3e46c40368279050a18145aa8217205e1ed425481011ead0abe0208707114602343ea87d910fa1f341de8cff055e379c2618f1d236209e43028c80855f2f540f388a31952016401e801d001e006c020808d0fb21f343ea88a3011211e48d8931700de01b4302860d0c0e15cc1898279050a09f4580812101b2415412a833505a60fdc2058171077e386c15785c126890ef60208bd5011a1f643e687dd0f7e211446881e70a721c1c45183bd04f233fc78f8de70f8e0b641878311088a1aec3369247000617c47f587b100de1db435584bf0d12181432d43bd91462fb4a9283bc8f8f02d40d881cb0f8d0ef6020808d17da1f5443e88a3236218141de8c811bcd0ef6970804117aa4c5c8d886070c1a2fb40f388a308f215cc75f82d9011a1f643e687d50fba1efc0218f1d00da0c4c142827d0242036419a8c7b077e19b415a83b71652065475483bd07723c5a594d4cb0b7649921dfce1b18f60efc7994b0184a60954169833906a2))))) (q (q (q (ReplayFast.packedGroup 6 0x33fc607cc850dba04547c3808d007e1f543ec8ef910fa1f349878c0f18c249f4295929da3963dba93ec03f2396392a932d1cb1ca5321636e8115011a499c3ec8877091e18141b88cf909ae27dc683867323790dc60fe83708ddf2f541de86ef190a4c5a8decd49062e433a642cc85028615c404687d510fa46f467b8ae726a546f60a191ad89ae449a642c1e10dba04540688f87011a1f543ec8ef910fa1f3443b930f091e18146428c612359321613c81e11a9232148d6c52d1edf0e8c01f90c30146097c7b74c618e7a4bfc63046ef83c22f541de811501a2499c1b886ee9ee703140c881768ddf4c5c2b88143224e135c67c4371a62e02343ec8877091e1c943e68f87261e49941d183710dde0aba1decbd5077a36c604687d910ee123c30282a90dba52723c1c2c10d3a1e0c8d643bd877a17562ea8cb299631b742f943bd877a36d40469075112e516c6c443bd97aa36d465881e1262e02343ec8877091e1c943e687d510fa03441de4b5f8a462d7a1deccb31b5e148c78e948b25c60e8c1de4cb1811a1f6443b848f0c0a1f3498b85710dba135c6d88cb10be22f7a6d8ccb3262e15c426b808d0fb221dc247860520ea225c3e686dd0a4a4d7c2f38bde973f2e745cf871297ab47fc6d882a917aa0aa40f3808d262e1f543ec90750ae221f443b8897091e18147b984ef204e01548de8ec0a4cf023483a88970faa21f477c918b269d47b6154905c9b6f3be443e918a9b6347fc1548bd503ce36dc93382a9011a1f543ec887d10ee123c8f6860509de409c32f803d00aa18dc2548db0a4cf148c6df92271b61499604681fd26e947fe8ff85d503ce34127b7c103085a3dba8ffd1ff03ce341404681e724ca499a257c527269e12bc05152678fb221dc24786050f9a4c3c13c87d510fa1974332863725fe135c762526583ce1aec3688ce71d9d40be296902ea4c74c448c052218c0a41b27b9cf73269d482626d84b6a40700f481351ff83ce36ea8fec7790e2512be2f384ae9e1f00fc98785272642029413c8f0e841f04cc10751ed8da236fa8f0c6dd118920ee10b883aa39b00ac03d91ed00fd46f68e692fea31b1814a4e4c998c6e32628c5d3530ba649528c0c39116420cac877c4370d69430627793d0a1431b945ebcbd7091d41c616a8326a0bb01548135047a9c63aa27d6cb931e0e3022590c2ed1641386619f8e189ee7179c277937083cf079c8d886051ee52fb615c8bec9ee70aa4372949c97e71f743df8bf3248d397e27793349b5b066486b4d8588ae428a6becf0717e70b645f94d1588d60cb2681c4ef1e19331e19c833d049d2fb62358fec97ab13ac9e84b558e86198a590c2f107212c26a5680ae9603062465d4a3f89d22f520f3c7bb03cd238e76c832690c7118c19547c79db219923ddc4e917d91cde26a852f0a99175604687d90f9a13a498b8571236218145aa4355867241720fec08d20ea225c3ea8ef90a4e3e1c0f4c14103d24d3a0f3c1e7160233fa0f3cb010f762c842ea8305011a079c0fe87c721563afa0fec08d060a0bcc3e38f351d85079e14e808d0fb6204c3ec87f10f9a4c5c2b891b10c0a0c140d881e706aa3aa476686d1198a52e443181fd0f8e397c01b80c5147e331a0fec18d011a1f5477b87dd0f7e30443e381fc86ab0a7415c8bf283cf06c404687d910ee1f343ee87bf23621814471830505b20bac17981e71d52340c3369047248e0ad4001821d077201b409190a10e6e2c242e2835523022eea681c18d011a1f5477b87dd0f7e304470f41e785e60b6404687dd0f7e3a4c923800303cd17564718b011cfa02344718b010f760c143e385d499af21f43ea4bf38dca224a5a5c1f51ee6022a594c6e50cb92c8658084ab1ca52c067958b0117e612ac66584ab0a462c765908b1d1a292c060469075112e516c5a54863831204944318b0103e50d561aa814916512d2e5f9808d060a2d2c2558e4c998f309c2e24cc580b23d4a655c6e50cc92fce0469075112e516c3dd8bf325a530461dd92e5000e057a5f9c4ab05e6396a449c46b06491eee25587bb112632c4666808d0faa3be45f991d119ed2fce3dd889311c633648d88605053a2fcc68148938f76224c01f808d0faa3be460891cb011a12ac1828fad1c9530463dd8c1097e71b446a44b3190ea4682449ccd7053a46c404686050faa21f45988dad0dca2fcc32e47bb89561eec44985271f7632ac2f4852719ce2c745908cc7199532ae8d8860519ce1aec25588e30a4e3eec655829d0bd235246694cab8bd23312449c4ab0f763cac65547bb88f235f4293803f0f7602346738fbb0faa1f7c3408ef92556224a6bec4ab060a023483a8b4b112e35f4a2d8d849afb023483a88970f7618142558d7d053a1b946a4945b1b1935f60469075112e238c255945b1af930463728b31181f00fc04691b10fb218143e6806f04f24d6a598c6e519ae0a748d8860526b5208608581528957424c60684ab2182304433f808908ea1b942f8832b0f6609e414e876d166243bc8388821181d43be23a87b10f661d6c19492bd0422104416a4b31982212ac86092d31661430625582ef05e64302875c61124f651ac9424c11a12630427eccfd921d5290e37c87030e82290a85ec1cb02f1304625590ef0da2435401e82f30162432423a90e104f20a7415390bd1f06304459150efa1de) (ReplayFast.packedGroup 6 0x65c82c80310b5203d29bec1f7167212fc2628c67275e3242885c33d067e120c885537989060cf419f802b22154dde0278d1690d70e541e9886b11694dd6391942aa6e30cec19c9367936e26d41e989b8a6b70b2ca1f53498c5219929a2c4c703cd481608e9204a6833d148af532d8c5219d4129822124014c8626081e6a60f03140d553018c5e4bce01c858309c6126a965c17f1c254ace25f91f4a2a314648a852a780623472663c29d198d4a964189114a4fb1aec838522583ee336a8f4c04311ca4a248e350738086131483947f5868a039c3fa881f23d148362b890caa3ff15c427190caa31b225c44c907510ea1f34045939101b2522a8c1c4e3195545ce14e91478dca447e31784e30cc941fe31b865ea0e70a7c8e350718982417ea2d90578086130444b8895113221d443e87cd091e5224953806ea093130482f429f8f9a0a7a823d1470929197e271865e9edb1b7478dc6270cc93c3605d916c9ddb23b43514e6983ee333a71ec62729551e0e28c86270dba12542bd8782892b146427184949c53086493d92e505b20edca6b80b49b6307dc6784d3f8c0a4832681d2a52711317631b82790cc51b9e27486e70a9909de1d2828683ef340c0fb918304ee34fc62e4d51805e45ca69fc04f28f514560cb90f483ef07dc042804f0a2a345e240802f1fc932f60e580af0a0a05e228ac27718a507de9c681f685df00bc272922300f107de65e81f681bf062c1a280de83ef424c02782a909de01fc03d801303ee1b940278151027a42c428282ef24460bac05683270656076c20383f102ed07de0fb86e5055213bc03f867f05de488c1758db083ef424c027947b04ee07dc75c41fb868a08ca0fbc2a90dba0bbc027947b0a2a09dc277807f023a488c17580ad064e0cac0d882c1088a52743028d1703ee38a404687db102607ea68bcd591cd237847768ea890230b04a5841f79a2e34fc6988d510bd208640c5834503ee08cc40c88109c5337147148e3d1ddb086476ec18f068a3bb40484d1d857e3472695c2a91eb52f1e5e38bc5072109de13b8cbd855234aa13bd18304ee35c2658c02d198d325e2778662903b06bc0b947f38fe620725ebc2a924a12c569ec807e85df013c17780ad086a0caa13bc48904ee14562768514947b325464b83908ddf377c0c38dc28aa752bc91241a582da0692299d4bd283a1a7213bc4ef04ed148635d948c84ef424c1548f0d0a66079c244827705d60bbc29086dd17ad148603f900f24460ce4380870f183618d451e89eb045a285a13bc2a90a6609dc36e86ee84ef14cc0f3804f1e7614842a982771bde4ab46e6427789123c34154900f0a66079c0278f3b0a424b4c03f811d1e3639640c4809120ea225c58a8cb104ee4d5473d4cb1809e3cec0c4809120ea225c6588521015a460c911843506561aeca468ece9963516c63f4277831202443ec8877091e1fc43ea887d04ee18dc254800101be08b44f54b15a8b63b02299c489097e32c428ad3bf05d614cc28a8f0d23060aa4373807f201e154483f85a3162932c665884bf055201fc7868489009e054409e8cbd18de14dc58a90b10b463db416086dd18f2353e9a489fe997b12fc1548cb12306353c16086dd16aa32f26a7c4bf055201fc78684892306353c17582ef201e488c380870f1dba18d4372865ea01f1d0c37c870520ad353e658846b0552447a658c4bf055201fc78684891962353c6378f3525a60bac21f82a924463db638086e51bb1371e3818f6c9b630aa48384d4f996212fc7868d4f0dca0aa404490709a9f12fc154918305d61b945aa907e996312fc154807f0aa6424c8c186dd196214dc79a92d3162a10fc08582eb02a2168c6a78089035e457c18c89b09a9f53548394cbd864e0bac83f4cb1897e154c0449093035e1b7402782a900f6004c03f811d2306054409e8cb11e7602b4193832b0a0a06c421a844503b652740bb8695202e1ea42f38ec70982411c04887db102607dc7294cb1897e2d5417582ef0722319c2608c78835b05e40d6415f82be058c0038c6189ea0ada607c3b705612f56824824e851b0a64146839097773aac0c68e58822b04546d88bd48ddf463404645d5857a47fa1b8c52325b104561b88bd50baa045493e81e7060a11e404693170fb21bbc99641158baa2f541b883bd022a32f427485310a29045604687d910ee123c30287cd0faa21f477c86dd022a00fc7c3930f18c209e46588df5201e472c6e345d58baa0dc61b88cff1a9e0dc404687d910ee123c3e687d51df24c5c5ea8115077a079c23c83051f0e4c3c3778bbb0a5a3dbc0f08c0e9a9f36d41b8cbd5022a079c1828d4f24ce0dc459c92ab967a33e426b8e2d1a0d0dc604687d910ee123c98b84790dde0dc26a7cbd50dba32cc6a785e70a4a3eea6a7c08d0fb221dc24786050f9a4c5c2b88b5f1a9e2f7a032c22f0002019406f46ef8e4a02343ec87cd0dde1f528ffc6dd053a18a4a6d86f497ab47fc1548bd50dce13b45ebc08d0fb221dc5eb529d83124dda8c6c7d910ee46342474bd583ce3b2c1de929d17aa079c72c8d1f1fad4a7684991fe97ab079c6f946ef9f0e00fc98783a3256a0c4a1dec3bd1b622f521decbd50dde0ef493ec4e91e06341a1dec6ef077a3e1c08e93170ae23216274938298c34c3c01f852b25e61cfc94e46ef97aa0ef406886ef190a)) (q (ReplayFast.packedGroup 6 0xe041c18083006626747f28005060a3d0c29d804100c200f41bf83750dc211dc33e84c7163e2cac5898447275919f600283050a7601041bf837508ee1c3c3858a5d139e0b7c33e8b91172e2ea422386bd0d9a28ca52ec33b0672281c5048a0b07a631149408b96939f0b7c5d586cd219d2676002830506fe0dd43708477077a0e042418503003e26a44ce82c9139e0be4241833b067224a4492892f123e0f4c183830b16564f0461c49cf800a0c1429d80411e762f9c62c8c3705b21af4826499d80663f9c04d46e180660ce419e82c5049e095c00286290caa0f4411483390dc21af464446e194ae3ddc50c43bd867a0ce401a9395077a0b143178256877b001418293950a36474c1c0837f0706267402782f927a2075c37083bd17c62e4c5e682df0366273a1ded39523a6267402793d123f629741659133077a0e041bf837507062f1c6368ba915762f729e8c19b20690ef600291d3009e47ec01e83bd173a149c16f88ef237f3bcc93d43bd800a474c027803d0a360ef429195270fd223bc5d15133a3a6267402791fb272a29741658005237e2ff45f48b9111fe549c3f4499d97ee474c0028305272a29741659133133a0dd41c082ad167200141c18375272a44cc0a98281133204945df53c7824a26624cec38306ea054c0028be3175e306c59181250d7a267402d8c0923d313148f4499d860a0e041bf8b9305f20b7c4ce5133834644ca9dfc6bd278129760028305272a0e041ba8fd1182e068c9df82ad07060dd40a98bf7177e2ce40928a5ca77f4e547e881a3033600148e9803d23f6013c10c93bf17b22efc633911b17454efe10c8be917222f2c5d6847b11fe02eca5053b3898a471a9cad395187d4eb616f8a0aa72b45ac0028bf7060a0dfc1ba84770e161c049c7c4470f0a4e0e19d8339146f285450e83db146d4df65a1828118394dee597828118114d3616f89e2a56727a41168a14a37f1814a4851338b0644ca57ccb1b162e0eec1a28af88aef46fc97243bd8c0a4092002cc2b0aee2fdc1de8004a3f7020c95951d38106120401a8fe4800b00145d140938b06432a002c00523f6024a68ec4c10229305601f89d1a3aa0232002c093269a3be48e58c89000a149c1bf838306760cfc5ec81df02f216ec86840938e1e1c045be808326f6024c014910b13a2474c01e80491a2e3f946368c090c6a542c62449d185763052049c9d116fa45ec9bd8083067a0cfc68e81970336474c01e8049007e2cbc58b8b3f1656120c01380350066024c5968adb164534764e88b7d1a3a4dee5be89d10f921fb49bd917b02f62f6459c8197033600fc5df8c3f238e049425f84c718a6432c8028571182e0d14073537b90e62df404189d10052442c5ec9035032e066c9bd833d067232246338c530982123c41b86050552095460b537b89ca525c40b88d50c0a2efc61f8c1726f308640fd522f857e06a268ec5271df206ec041925502822f4c9598b1a93a32df41bf838302aa075c64489d1010606cc2938d1d1df248bc92a8b3918ce4ace014910a9a3b05f40688083036605543e488731a3a2ce4014910b135a319c0d482bf1e8230546299471182d347601f81252462038499d84bf0ae2432c62949d183661c2c380833b06724de401489d313a22efc68e8785256630fa9bccbbf167206cc29381411df22254a2d92b7898e496462952b387b62772663c2bb0066331a55dc21922350ef65fb857715760ef45be8ba323f705fc8f6d37b01150ef655d8c2b17ee15dc1de440983762e8a1dec3bd081245ee5ec903586fe0e0c19d833f1ecb077c0b8440981a20e041bf833b067e069c0d78f6502f213f481a83030dbe0b04a698409065140d616086cb0f024b127b2c37f0706077a5c6c78108290ef61de8bbf171a4acc6294b8d898e2ce42608b8d23da2f4a5c6c4c1010e4de463343bd877a2e3459c8c5323f62efa5c6c11516f90ef65c683bd03fa2df25c6cba3007e2df462989ab177d0ef65c683bd16892aee2bb8bf718560b0c81a8abb25ea2ce433f8ba3007e3d948e54abba2f650fc55d8bbf032e2f6255dd17b287e0dfc1c1833b02aa075c5df81a3174630fc0d983bb157545ee0188bbea0c3131c59c5035a06a12fc8e18c52a06b314c97a9035167141668e98894a06b2e8c97a8035010612047f2803d0a3a472c1c08383006a020c2408fe500c200f43f287cd238e48b45df4f65898e11e401f87e30fca21d43e69391091e4cec987857501aa04a495b4adb8cfe1c3c380833904520d14308863515b53cae26b806099630cf419c906098bb131c08a4c15853632c22bbc57717ed28ee3ea87d910fa1f3427184a918ba01ba4d5c03906720cfc2c180fb01fa04740bd917a9353269c59684c51891269e2638f64934b0cec19c8b1b16462cac4d0c3450776284a2bbcc2b06fe0e0c2bb81db21923242455c5c1036a17a42928c0102fe002406080bf01161f543ed90751dee223c60a8813112e1b6ca7b85e30eae07e4a2d841f0f12131448588ab0b21267e17985390ce61b2c35945778bd230ac0fb937d1e562df451d8577177e065c7a384fd06d915de59c85e90a4a0dd41c1833b0672034409281531352267c4d085a70b4226944d589a701ba1c9c2ab924311d623d4452886f0aee22d481a935e94772ce41ba8383147641640a98bbf024a268a82cc339067e) (q (ReplayFast.packedGroup 6 0x1aec2f884e30cca124c2dc4075800a23941888c6d05b242ac0d881cb11f22f72002c53b07020dfc1ba8383000a0c140d28075010a01044c68bfd18b212044b98b3f077a3f9401d803918360ab45e3815305024f1a1dec1a5131a01d400283050a76010462c8973167e2ff41de803d00b631b4262928713562f124c6c005060a069429d807500820cf419c86bd131a26644b98c07005a282c3ee88d105462d42505c075133226340028305034a14ec0208973180e53842858be7077a023c97d817b06da2f424ccc3bd24fe266207ec58301f9266600286bd27520014182853b077a1af40d280750082021425f89990906016c9698fe505b202343ee884506224ebc9be803b18b5266600286bd141600149648b38931b001435e83bd011a41d444b8999131a4b249d58b1e931b263403a800525a60ef40469075112e1af4505d3ab17d1266600283bd011a41d444b86bd060a069429d8075008225cc9d58be6931b0ef404687dd0f7e54b24b9c08526ed01d603a800512e6263416f8b44931b26345c88999112e41d404792fb02f640d45c74999800a06944c68ba90d7a4eac5c8498d800a0b7c4b9c005060a069403a838106fe0be419c8a0713de0b4c1e882d104523ddc50841a592e606949758bf68d231e4c3d441a5992214940d287810ce625cc83a88970d761a445fb90cf0d1e319c9aa8c5292e702341de46918d222fdc03a8b4116f91a461c081a5000a0c141bf82fb0ce61aec34887810d1e314a41fcedf0cc51a461c08005060a0dfc17d86730d760be429c8bf700ea1a44633904916f91a461c0837f26851a3e28c86270d3519f641f830e834b0014182837f06ea11dc5fb8075070219f41668c3f088e25cc4c681a505f24e0c505868f0d22433c1ecc2df17550696241837f06ea11dc49582cd07020cec19c805b1fca00dc9c18a15143a4bf479a869907b242d40d29370931b00145fb844700ea2dcc0c6808f20ea225c4cc898d145e516a4ccc30507020dfc17c93ad173925ce0028bf7187e111c03a83050cfa0b341bf837508ee0cf419c8999005a25cc9c14999893e00145fb8c3f088e01d4182867d059a0dfc1ba847706760ce450a8a1d145e0f6403a8b7d011e41d444b8998945f12fc8cb89a89333516c5fb498d800a2fdc223833d06760ce401694e1130a26241ed898d12e71a5492246e18c522f9233ec0750cfa2dac002867d13320c141bf837508ee0e043708b2b13ea02343ec90750f9a225c4b98c390a6e4bf433989e98d8e4d0a4b9c4c511ca0c3478e46e18dc225ca4ccc30507020dfc17c901b172d25ce19e833f010a013c88580271a2e30e461b84c109de25ca370c02f186e311c91384ef187213044fb467d800a2fdc182837f06ea11dc22389f4877b01d45be42c58982216a03ac67d23f60ef400283050a7601d437082c517c62f9c5f48b910a4623fc77c8999112a2ff435e8330858b19f403a82c5182e2666014833d06720b243148256858b14ec0028305077a19f403a86e123f600a44f482c518ce148c4cc8c59186e2e6435e844705be06eca014999867a0ce4291899917522e5c35e8331112e22747da88451e262db43028b5693d3301c6048c1b1726273e260804913d10b16014833d06720b147d946e18052020c1ba833b0672013c7f38fe52382026c2818929124a4004821892f07a61b840208c0727ca30da370cf43274a301203ac67d23f600a41de8083000a0c141bf837506760ce437089cf00ea013c7f293a51252249423b892f07a630e426084ef126501d600283bd0cfa1b844e791fb00ea2fa45c88523098223fc3f187e51df221d44408895091a4d4c96c85710b16179c27785ae80eb0014182838106fe0be41de867d0dc2273c8fd8375157611dc03a82df1416111c61c84c1141b13bc5064075800a0c141bf83750dc20ef433e89cf157611dc28e91fb0052020c387870b0e020cf43888339067e2e7c5cb84c1088e2ecc4979383145e009c34a8075256628c25d9c02901352aee33e8a5d80524e924e7c30507020dfc1c18be7139e2e6417c82df037629749e882cb03ae2ae252ecbe7060a0dfc1ba8477186e111c50549cf97ce00a4041830506fe0dd40278fe5274a11dc61b8447125d1b8633e91fb077a314c00283050a7601043708bfd18da2ea44ccc4c111fe3be444a945a8dc31af442d94e909820b7c5ce467d877a0014182853b0cfa1b844e782cb13322c8c5968b3f00821af45898a3385be53a24ccc005077a19f437089cf05960c1429d8999180e306c2638041146526661de867d000a1b844e782cb06ea0e0418282ad07060a0452e8be718b21af49e08c4909ae27ac4cc92b702a5266619c833f133204945d98031034603d252ec21905020c1429d838106fe131c020938b05f24d345d449cf96720dd41c08005060a19f415689cf182d28ce5c9933713d31af44f2c2df258d273e14089e0933b131c42d46e1987e00141de867d133a0dd41c08305055a0cec19c86e1088e2f8c14089e507a6279a370c005077a19f44ce830506fe0dd423b8381055a1b844f4499d860a0dfc1ba847707020ab4387870106722c7c5918b2b088e27d4959938314621a5431a441b8f02106a370c281182d19f6002830506fe0dd43708477077a1c2c3808f430cfa2f9c9c78c368cfb3d0c00283050a760e041bf804105f2) (ReplayFast.packedGroup 6 0x163c46388b90f8608ac096c3130259268e5868b6516e651445ae495385fe269c64489510452254c1648b0d16ca2d245b993c111ca09f444b889510ea21f49c8848f291226062ba88b892a70ce4314939d04a22c345b08b7292a3148447ec9a71fe516c6a2e82f9219d148629a867307020dfc4f44301810a0cf419f848327ed0bfe644801105fe003c01583010a4228c44a885b1097e1c043888589000a053489345b1a4ce319c9138c908a4328c44a88a3112a62e249138b6505be16c2180ca31000a0c045a4814d09de148426088fd16e5148619c8a171346036c06b898086030c04002814d09de1484a2e8bc88a430014388838314790c0600285210e220e0c180814d09de28f4a2e8be0947b166c87948fda8ba151a180c30111fa400a180c53919210bfe6448a31000a0c0417f8951800a2d140469075112e25445ce852309824b6498b89718bce15c40a690f092a3489c5d54301991228c44a88aff000a04fc70c8571067e0ce407a819f032205ec1808b6523da2f3a180c9810982028451e808b0faa0c04913900917a50c06050838106fe0c0416682df18e225c48854a3d87020dfc5b9910b244e0f6418082cd12e1260623c8fa116f925460508c8914620e041bf8a3d05f225445b282df1302254e2608b73244e2e224a8c38101420dfc17c83d10a4e28c4002808d0fba1f544228ef9160a12fc2608b0305be0294053803d029a018c03e8279061e04c44a889531fc92c161c080a106fe0be49338b0305be26062d884db1302442a581cc23244e30ca51ecc89147a2bfe19e83390c5249122d8c0050b622dcc98b8ac18ae22aee0a684ef224d16c629380051e0e1f8c3f28ef910ea220444a848d26a64b642b8858b0bce053427785b0947b02846448a3107020dfc19c82cd05f2406c60f933f13e128c600280290a3a3d0c9d28a0b9e9602640c9898d982e2f6461f898d177d281e61c8c09176e26345e949eb83ee01021dcc33b06720afc1dc401180223222493c51b1243064c8e0420d924e24841e9892a80231464008820c80eb146403a49e38a4620e425486bb234526969bd8c229333138c8cb4493934a2c5a209c58b077b0474879420d8c4e453a03ac62722d10046002833b0672003c01a802f0076004403a820d168a2ea404687dd0f7e0ef420982c10925104e5c98b1307020dd41568b9505020f6443884e3173a13144f543bd97262c4c1c0837f06ea4454333831b055a2e5417c828113c50ee62348412841b00bc00880750772083459f803f0a4e003c04687d520ea3be443e8897014632544388c6d098a0c0e9a985d30a810836017800f06060b7c31394ab0c4e1464293800518662c9c046867310e21b148a4803f20ea1a3c6118897082213142a085e704190c0e28c803b005e003c1c0837f06ea0ce4181862710e24524160808d055a0be43ea89e3140e283c77c822d1f590c0e01d802f06fe0e04181852706ea0ce431383bd055a278c5038a0f045a30721dec2c1226e199c76b43b980ea00d45c18b890c4e00d428c802f161a45241608a0a86370b0489b4075806a2df418d8011007200ec197807517262c145d78c050a4e063c04587d520ea3be486182df183a0ee426290ac877300ec0078871181101d6008807517450196001806480eb0c6c293808d0faa3be43ec87cd0072003c00281e1065e01d45818bc910e22edc262930f1ede3e1a03acc3f011a1f7440f83452826086418d828104f23b743028075230630c203acedd0c0a09e41a2803b006a0ce41dc80750dba0ef42678664877b1c3c1c086490cbd0ee628c860504f200ec01a914923060b3218dc011007200ec0178035001e0cbc5868b3f16262c8c57f8b17165614641a2818f011a1f743ea881f10ca3be45a1867306360c1436582191dba08bc302869b0eda0fac9b083b9073a21c45978f0724aa097c0e291e686370ce403ac2cd13e100460178011167e00bc01d8b23006a2c340078039162e01d428c821916860c6c1668b2b24ba3b7218dc6730d8a26620d2c519252501d686a8b42802300e401a807516922f1400881a5097e131418d8bb6802300d401c8b4900762ebc10c851900222ec41408eef179218143398539233e0ef435d8a2fa5521a6c4d0c78105990ef601d8039175e0a0400793c110e22eda03ac075001e00d41de803b16ba00bc1c08375171243541568b65050226845ae8339059a2dac1a28ac094172d944d0c0350ce6268401d8b5d0502003c9e0887116e5268635d89998f021a3a4c6c33b06722682290c33b067e32f2249c46917190ef61de898d133212542498375005e0e0401d82ad0a3200d400880050e161c4419d833f0a4219cc36285392292467c34782cd0b9610440e581708a431c3c1c086490a4a148432f49ab8706166a4ccc375005e0e0401d83bd055a13344cc498d897e0dd4017838100760ef4156898d1333513424986d90cc926362628c66877b069425f84c518ce0c6e96993630dba189c24a859d0cca0c5c6a741a5801e43540d292d3099a27dc18b831b1e3506966388525291a1aec046870f070219243ec87cd1e3a09e4313865e80eb003c1c0837f06ea0e0c03a8c3121aa28f203ac035170600ec60d800f00ea047464a88a32476131463640758076306c01a8b83011a41d444b87dd108a0dd40178381060a0ab4140800500ea)))) (q (q (ReplayFast.packedGroup 6 0x2d72727c63d022138666db87d49a4301fc03d805324452e5627f8b949a330bdc7714d178b92171c85745678ace15940bb4cc58a3a0b2ca214cbda6363ec2658c3ab28392b361338acc90d31cf41ce826110d1081621a820503bd114622a836708a1077638e81dd2485325602a84d1005e44a403d859f0c9e40e2644d05928b531fe23d8043098a524a638d1cb25164eaa636c2811e39316e0c48dde97ef06d45fb4c5987b64dd2473c30111cd31261488cc486b718b41ad4c4788f63462352c0370d4931161488f52987f07fc821404b8372012a3efc2b926fd188663787de8447188411143b983420ee261bc0c52471254628e8950843f19bc10f46f5857a1bd2619c3a528452fbe0028bee9863004463f4c258a5642b23b4c0870ed12ebe47f8f29175d308e3c586ae983f11d47e34c1b8fc621fc8c54c0789b23e5a598c58b0ae244fc9a940ff8d6a1abc16c863701fd1fae30282791a910b8601f84c70fd652245988897112a226443a8ef90f9a123c24693391e421c9417088b89663131c3f594890c6e149c97192d911ca174c35d8141268e1f8c13c8b310cb91fae01f888311021f4c3f5889900de4ce418488e4980b01fc58c91ab047e03d25fec53901624b6c8a94bf7a43a17a40be812520792fa602a8ee88c0f11d43034be78982499a5f1c4c110712f862688055054618bc7fc9495274e13e48844bdd80aa3c125e8c14d09de528a5e7c4e720092f267a189ea978f014c0289223178b3d148534bb7850201ba111c2230c8a04425d8c4cf1ed92ebea208281097e49849424bab85024c3a5d4c543251247225cfc63704f22e7627186629733133c7164b9790e21b447fe800f219e2e5633d921697271db45c7c4750dca3f1a5c6c19d22612e262638b878a4e1af4a37854297071af467348e3a1aa015c17986d129ba238a5b9d34500812db626b8e2c96d7435405892a296cb181426b865a8cbf01bc31b82790cbd2d86438800f00e92d7e14093be96bb148c262929896af13b47914b519e220be2283c5070d352d2626191a4968b162c98c4b3f8a62152a4f4c03913d12cbe26f8fa6964f13547d34b23805e45d258fc4ed0dc6477258cc013222d2c4e4ff8a030d0627f2586c13f033e082a582cf9d26a52c0e009801b00f52bfe00e801500f52b3e46382fa959b10fca5d4885910a23ca518d1410921281e28e89208cfb0b7c33e88ee93d313742c1907a93c706247ba8fd6934f0bcc87049a585be34824d1c0550972193c03d4905920a490a4c6c3bb144d254616587812661217e1dd8f3310be0f9a47ec1b324a905a639e85f525610436085810d015d044633a860281d704440b480eb2255231e79d843f015d222601691eb00f921460ce91c08fbf14dca674521807e5112257d2bf2911106e20d8005002212ac60b8c53092700ec14e8cb088373fcc35d8ba31922001423a8011011a1f743df9075112e1f5477c927b05b2001433f80890452106c59c8f87007e1f643e6930f04f20474257832505aa1044a99934e88370aa47ec43d980b614dc25c40718a363d2a008c01100e2314a198c339067e3d8a17fc2d90593149c861425780563cba038cc8900e20b2412b8115011a1f5443e8c910ce64b0429c90d505e6319c01e89e28593001426390931671095e12b82c916fa00148dc819d03422632164c00516fa064c8dc42578672095615e829d0c520942038cc8900220bfc12a825700e23d0c5c4939d16f901c617f8b39059209e464482ff04aa1aec0088257098e18a400287110706023498b87d90ae21f342f8807117be047426b8b188593322417f82550d76004412b8629000a17c4263866516be135c63342579672131c1ba8381055a1aec00282c90286095c6158331183a2d742f88b5f067a3022198c0050286095c263833117120cf45b9852318490cf626b8e4e866300140a184c722fe4c5c2b891ad18cd0b2659c84c706ea0e0415686bb000a0cec19c82c909ae0cc433286630c0a18fc247937d1792307443d8acd0fbe0d140468c4708362e22198c4d70d76198c31f8c3285932ce41ba8381055a0b24619870f0702192426386bb183a31c479092210cb90b2659c87010e22162400285f106ea0e0415687110706166c2d9811d18ce010ca45933d0f92181443e8b8717c9095e19c833f0062214212ac2ff19120cc459c8255098e222429042558c520cf419c88c7006e095412b827905920f645938b0d011a1f74422831105b22d0c86689a710722cba1ecc4c727820f647f98b7287b34f0c1c0837f06020be45ca90cd07b2124a463c88920c214867f989a30a422e22444c00510870ce419f80311111095619e8339006e09522c7c51d1e95124e18888411086211441887cd113a01bc2a180031df90cc617f858f12a2269c46382ff0b1e254419888fd17110cc62c782ff191225444d38005101a3d0c4a984930662281a4a9c1a1272d25461c092fd118e131c5a148c796722eac4638c328b1f3224290858e918f149c01f93f08b1f0bfc6448951000a0cec19c89531346163c20dc1a10596106a2c7c2ff1912254c1ba8381055a269c19c858f18122edc4d28c390d8a0d14567458f99120bfc19c8331162e2c8c59586c5068a2862198c5230662225c43a848d091e1c9444c87cd112a21f423c800503c2010c9e0948925c6522c1d188bd04c2) (q (ReplayFast.packedGroup 6 0x257e2f48fac8ffb4f641d68153005a05ec3fe83610dfe50dc4af8099012e13ec27e823b02ea075c191807300aa4dba4afc7a902f61bbc0b881750036141479d86d912bd118623085fe92bf0b4c69a8e851aaa3684755895b8a5a26924acce851bae061470349579aee063c6d049559d0a375c0c78d4c9273275c49c89df0ba2275249cc5d30bae292a2ffc3ad00b217fa487c059075a10cc2ffc47712da0d522a6c2f9211a0bea113c6fd044d0c8e1d68f97004e4f640168152863f17fc26b864885d710d40ed427592b62a0a0ebc3ad01d20baa055c20303ad01663728059249615342d687a9075a0d7c37c83391e8a117c37d94bd1db22ca4320879280b308a413a8323060a50dc02c80ab053a255a055c31f1272050c0b780e904ea075c04280ab075a0ce47cb904d047208847a286e529710c7e05589390a9a16942d68059045203a413a8323060a50dc14e8957063e25547cb822112bd0c7e18f89950cba243c90840ab853a24e40a1854d0b4a16b40748275064605bc4ac827114e229a405581d692b350dc1918275045225624afca7114d1256618289b292af255c4b089590e36265485c826112c9256e5398a7b12f629da4acc95b12ae25ec4b04059927209d4191854d0b5a16945538aa100b229c42e88ab280b30c8c0b782750a9a25a44b385a5154216b4553814301d208847cb805903ae174c537495592be259c4aa897b12b109d613a8207132303b40d4496f875a25ba13ac0870a9a05bc1d68339127203a4076943d02ee080c21a81d70a1613f428785c90b5a26447a28ed900b209d48268b2893231b9437c874106be1ea489e8784927315341d6847515450c8e37283228e07025c07893d88a3f0884129432392720eb428f8731297a18a419187030e82291c3c287a886470eb449c851f0e620d84a5e80e9064605ec0b783ad06720c9c21983550286310a49cc32302f605bc1d68339053a4f641af80f10df2025c4c88ed88a3f19741918995064d0c8e23a83228963050c377432382f615340b79437075a2a7c27e832302ee03a49ec81532262092c15e84eb1f9a147a191ca9f09fe13ec27c8323064224e40bd854d075a0ce483c913127b252f41af94b90dfa197413a922923023e5c2588648953f05ec54f90792262421e7a393d8953f15341d68a9f154713bc0a94a9f82f605bc1d6833901d23d1c4c88aa3153e0d52523c5ad0a9924e6043808308ea41e2498c08701061bbe3778ddf1c1a060c6aa454d948e1404a05808701061424498890f210e15344a1908f127214f470d8ea9030e35a2847ca472816243c1049438a10f0c8c48c506184be42e24d9c9af137a26cc4e2897b84be25ea7bec7430cc1371e3248660948f1b945234a9fa87a05dc1018a9f03ad34d650183dd13e5293e69a8ea8948f291c39886f90672199422f8ed8948f0eb41b081431b8d275e5278a470bba275a7a8ca7314ee2a0c12f896a9b8f0eb41af829d16aa0eb41b080e91f92371c1af80f106723d147a8824b19553d46110832704a609c4488904c9b8f0eb41af83391e8a117c1b080e91f9205bc621d13120f205dc7b28a9f8a0a53420ebc43503ad29c63a0843706a92656219874304e60d520ebcf6503ad264621a845d287a41e24b7c20701da054a4b6c6f902860d8246ec0ed035d1bbe3778d1b030a34a2377c18f0ddd0bae1b086ff019d09d6137827482df0eb4218816f20c20d7a13ac2751f2d05be21888dd075a310c53883cb1b8e0bac00f816e92d709dc38b896e85d70bac46e83ad08620f2c6e38a9f08ee1bec1b0825b0e06405c4458f511f2e1b941d6847706720a341828229286e421c4b5899112da26544bdc71b217125be7be874692d725ec38b874711d223c4483882904ee25ac7e7896ea10f1ea419c828d049641ee2d6866485d70eb421883cb1b8e2a7c23b8c4314e20bac0ef4c43a0c23f22551cb81188606345fd4a9f8406081c538d07b086229c486b8f4e94e314143b4c50b0ed129a65348a71153e17745544a718bae174c5514a6994d629a42e88a70a0f70eb4218836120c31bec1e550599d1a1af475b416f88623d4410181df02de11dc02c81f7004e00dc0a94f5184423d42826d21129793e5e078946084d309a47cb5049897e4832821c03327d140f60a690d8a07305349285035a2de0b3a602c07f1632423c602502f829a015426c9302a03713bc80d4f498a363d2280dd04f1a4140362608ee89fcf47547eb476989fa1da22a5c5050a953f6628b854a9f6706ec81740ff809214ac07f4fad8a4e51bc982410d8a72013c058807900f6231c08694049f43149c43988771df221f444c830324a932c611f8cb09f3b0f443b94f9784ca009a7bbc6d929393dd63088a308d931b249614f638db23d8a798c0850a723cc27b7cb950a213db638e9243246a23aa7b1cf63235e1df4312869c9ec71a7c35086250c3647f27a9c4eb270d3bce1dd8c0b0432421c97240a981523bcc1584f499e92432a797c587093917f62fe82268e1b19b410c8689201a0ada384c6fb0e1218d2300c025044e1c343848601223937e611392290bfa196a6c0cdf91b0133160d18cc48ed33d3c1e580c50b921da278dc38506ee0ab270cd0751c323c6a78ed25525160dc278dc89706e13bf60e590029deb40243ea92fa9dd301246444edda34e3bd48624b5d8086) (ReplayFast.packedGroup 6 0x246448e826882df01643cf87a708020fbc20283d102de1e8e4ca8662815b02b46ad47398852356a37ec8011a52346c0be8d368dc73be43f645ff9ade300c6ad40978052025a2f5c43503bd16be0df8eeb0e9e2b8a245c753074a5062214cde30312391204ac4350866025220ec4c303cd0f0e14d815686cf37cca1d8e2083af0164202840107de0f444fe8a031402075c38f908084b711b402c41e58a4e2ea20ebca0313e6280438b942a82df05bc4f7842713e505be5018a01140a1c5c9924157a0aa3c12087c38d29a102b69658e4480e7131ca46405980b20eb4039838508ee02b40a1829127b102b61d6805900e60e1423b80ad02863e12076c945123e0c2448b40ad82de03b40ab8a2b02de28a4056816f13ce0eb402c8073070a11dc104816f144205bc02c83ad00e60e1423b81e10406274c3908207021e23a447588f3117e228445985eb0bae075c0f28155028625620ebc07304b605bc516879d144e1af4184877114121bc44ca86391449055e07683ad00b201cc1c28477015a080c0eb872107ba1d4c0df890111f623b442b836702ae01641d68073070a11dc10189da86cf10a41e14157821e4d2c1b38fb102ae272a0ebc3ad00b201cc1c284770406277405683330852055c4f68059075a01cc1c28477028605bc02c83ad00e60e1423b8203040e079412d93d906c224c4398841d03ae1bbc82190f51e8600cc70d8e131c42439435e80411c2e35ec02484c113c910760b881750026006c28284fd015e02645298a5b28661ce41d288e91ee207144ab8d0e83cb381ca1e817102ea255400984fd013103b6a1b8a45015a0eb402c8073070a11dc103820302de50dc0768abf15f610a40ab83dd0ea63ec4706885d287a240c1b08715037d03b605683ad00b201cc1c28477040605bca1b871701da1c5ca1888eb1142287c0dfc3dd285503b655b8ad10852055c1ee8753197a50aa056c3ad00b201cc1c28477040e50dc4de83ad00b201cc1c28477040e0824056876d0406078424584b30f3a27044e2874711e622cc2f589c3135a14f42e989bb0b4a26fa056c05900e60eb41c284770406081c10489c70f3212ca039c0ed00e5025602780ac80e729c42ff843503ca025403981bf096616bc04a8073037e07942ff8435121e29c40b7841d14c62a342ee85a3151110761d69437083a493c37186fd155e2a6c5558fcf0916420a39dd43111d2241c7e546fd875a107492786e313923f3c48588ed0d462712371ca93156a2ab455887550dc61e222d7c5af03ca025403981bf14e2243c53b8a85150e2a0c7e786e39dda242a34ec6d90d3916be04a8073037e079453f83ad297a091c11481e5012a01cc0df85ff086a243c5388a77150a3d445308a8714e6175c1848a8114f9122e38d8721156106fe103941a821f0e949a540ed8f4a17fc0f2843514e2103c259407380e6051c03980f1075a025419c85ff07123fa44c8805901da0ab411f809681db0ce42ff83891fd201cc07880951322079421a841d121e29c40b780ed021e06fa191cea919d2131474f41bf875a50dc4c88967147e29a42d281bf15520c8c23041bf8e7616bc5538a91153229ac5528a8b152a29d435183a50666122c12f88e91ee206e40df8dfa8b5f175c5338a6514da122c2304323953a2a5c2458aae821f1e9c83d40ed875a493c04b4073875a025419c85ff07123fa44c881d727b2054c07684fb021e00cc0418073004e08ec04b410fa7b20eb40a983610e621bf40198097047e01ec02a93351b8d03b69ec8033013102562ff843502de025427f850f02ea05e410380ed12de004c9ec88dd0b5e13bc58140958bfe10d40b7810f09fa05d40bc82071f9203b44b7873127b206bc04a82a32331043ea1b8323040e3f24076896f0dfe4f6401686e311ba16bc277802d021d1b8e191896f01da081c9ec8fc90e6200b43d385ad11ba19942d7c23f0135043e2d7807b00aa043a191c3230f4e17fc21a81e514e212ce4e089ad0bae2722230ce450bd23ad2191c90f02de17fc21a81750a0a05c400d83ad287a0d8439886fd1f0a29c435a87a90b5a168c23041e58bfe10d44878a7102de0eb40bd81e50f4e0c8ca1e817102ea0d842d1801b0a0a143c37e87310b5a1ad4230c4b70c92196a191c1e5041205ec0eb90790106118428684ff0966027c0078015064512ce0f2820902f6118427f90790966421a230c3ad03ca08243d387a520f21184371924f12f61c0e28e869a88c30794104907908c21b8e0bd87030066025a230c05908c212ce1d6924f03ca1e9c11f907a88c319fc16741e582f617fc21a816f08c21ff4a1e907902de17fc21a87fd08c2243c3d186e3215605eca1e9437075a259c4b2808301e24bb404b924f12f612cc0f28a4c89670eb49278483286e18444b684d7047608fc2d78f97096619824bdceab1cb2060471041e5944627640f28a5292db38bc70281811cc907961ee81e51b01259e24e924f1fa11b8e3fe81470dc605ec041816f0bfe10d43fe943d01e211845388059075a259c27d851d0a3625940208061012e3e5c11d835f0dfe166c49c496782f63d1a4b2cea11c8a060470946e38f4629c437187a88f471e8c2ff84350ffa243c0bd83ad283a020c0788f47012e13e427d924f196208ec05986651f2e01cc79547fd80b211842ff8435121e29c40b78f850ff9))) (q (ReplayFast.packedGroup 6 0x131470b82ff1c0e096c6bd93af1c450bfe04687d51df2388c5ed8bd928ba2e5c17f8d7a9263060c04480d106ce25547098bdb17b21bbc0c48e0102f63fcc35e8e231c0e11ac5cc918f1c2e35ec2918fbb0bce24c24aac53b098e2dcc9a28d7b1706381a498c08d0faa3be4293803f1f0e4f34051469d8d964b12349c7810d391a3634686930a2124b616c88de83bb0e6c0ee490f8ef21df480a448b89160c42480c72d06c123ce28e93f491c7066c15f8fd084ef097c1848276919f21dc44c887b0fa621cc77c8f0e87870aa4860424f85360f0c57f807f049e1cc47e448b38da20aa48548138914f13148be4867a78a01aa42ec03f0a4e131ca2448498ad2172a421c3af04ce0ab2417c62f09c63b923fed3ef21891fe60bd90088f8b41b4987470f8d6a1d948a1464780be191c25c46f391725222374c8b922c9183e121865a8b233e9c31f944e8af313b42abc5171e45152e2898b3e8a5f484c07d450f8a72238a270cf41245e43d2227d2f7015d0a3679d8057064e5374146444b935e270c18689b881bb0f9406e844a83c70e840f1844e83db07b496744df887e448a26ec43f168d0e3e37486f30af104ce19c805908020e2c1c793d90266404a249c16b0791046608c932a88ff042402c412f820a155c06d85910ff204ba1ffc3ff20d1112e390834d10921f1445389030af21bcc3ba4427855236e209cc13900a601446b5413980f201ec14b8138883703f41c18c528783130c9c443b9837649b21c1c7bb0706004463c415381de054a1c1c7bb18f20e0c6158cc7182e30ac00283b9067e1bf410c83c11656131c417938b05b209e495c43c18c2230ac0028cc701fa1c3c380867f0c6a210c19f86fd081212fc26389a9162e2d0c1e08adb238a46f40c9800f09fe0262204c2190c2219b441b88cf1e5a21e41ed94a487830cec19c8af8870730ac00284ab16f90cfe19f909318550cfe0028c790dfa3d4a07ecc2b01fa0cbe197909311e50cbe37e84e1270d03f659c80fd0dfa217407e8c2b065e215c289837f07060cec19f81df07822e444f48bad1dba2f2c2a58178878330ac42b80fd065e106c20483c0883705ec0bf917a88131bf407e8c2b09be144c2f385490a1212041978381070614bc0308fe500720cfc19d837f10ae077c282817917462efc76e8bd887830f0409289e9177d0f062048b4a865f144c37e84dc81fb30ac42b849301fa31e4002832f083630241e08bcd183a072c864441b8926016c86a8c1c8783004404687d50cda311a197cc2b10ae03f463c80050022143c20d808d0fba1efc1e0832f00b643543fe43c18faa11eca808010865f30ac00281e100221bf41978339160e0864046866d0fba1f543df927b25ca0b6421383bb078230e42348c3d065624b423f847d124609e41ca844b1dde21b430788668a1f0cec19f88b3039614140b880b302f60b64048912d0fb9106e0088b1b011a1f743ea87bf10fa19b493d82d925a62f4c292847b098a213c97185cd1f7503f661580fd18f2215c37e833b067e106c487808b0faa3be459c84c51746319c4808527218606c416c81790a1e433c648490f86760cfc0bd817103622ce4480cba3011a3bec29040fd9856215c480817b06720cfc5ec8183177e00e407e49019856215c04587d5174640245ec48fb89c6449a479c00518f1237610c906291670cec19f90bc89bb1374792485790ae1eec63c485d8bde13742a840e1a46241240704857800a2df401a851b0772331c505484d8176210610c910301561ee43f188330146056c9724801809227423fec30125a600ec16c927b18391fb604690771e3d1e8e16c92d28e771b64020425786720cfc12b46fd8d9a324233dcf131f6e23ba2d7c2df1e2653d4188448ba54a2102202c9eb12e63132201c1a121e90fbe14088d284eb149c9f5425b8a4e2692102c4c5107106fe50d83d3145505be16f91bf11fd0576438800f099e444427f867b092e12642b190ae81e710b40818f70815720c410c9101001a0574972409f807e4cf202cc0590802100c04f83ad04b6054c07983ef080a27e44d88a0313e6280438d9081037d027e0a6809f0f5e05ba04fc3ad00b205bc1ac820508b6027c20183ef0672006c029804f214629c40558f650e8a1bf453442698902121c28686350db203c2102c0590802100c04b41d79f5612420bec485090216220b7c1d7075a051c7b441558ed64052078c48109f61a8431a40e998660e94426409f8f3e1e9c02c846b041216a42f381d70802100c1f7840507a2111408e80e9282e16b404f80f102de1bf40aa817d158a2b245618205159505f637e815502fa2bac5768add285e51cc96a417d8dfa05540be8adf15e62bd4102c20526364b520bec6fd02aa0c241348205120205f4476942f15c109a63d18ad6840b1c842d7417d920223ec4768857285e4b5457b416f950629ec5428a7914e61c6c24540f19bae353494e8e38813f0eb410480e90b5a016420284010f4e1e7c23581d7282e3da4126822902a6168c2d4840307de0f4404f903709fa08140ba8663132a03c46eb8e391c0e05f413a40f181e205bc5748ac506122b4a0b7c16f15922b0c565872108564c920b7c16f1572177456c416f86122bc456f8af315ea1c6c215873a81e32bbc56a8309158d03a602c835901d203c42358401075a16b40b78147055a) (q (ReplayFast.packedGroup 6 0x24a2410c39b25ad1b9e3918717130d113e2278f3a8c9b13ec00b80991442081a0f8c025002e007c011892f281207c448643b18caa0ec41d787a70f3a253432886fd004a005c00f80231282252449f94090d4623a445f94350bae247c2e88913159a24da238cacf05f90ec63668319003e140c1d88f3b118e40fa1d8c92f07621b3436c86550ca20c644a58941129224fc4c983a10e9223a445f82fd286a247a1dcc4850906255a1d8c91d047e24bc4a58925045238244a4439587ae4a82190c97d12ea25e218cc319060a121c240894b0dca0a744a487170e8e23c447a88d910de0e3c1d8867f0c6a24743988321062e2494497891f072a0f844e543b1860a252c37289490e2e1d1c47888d90d8225121c7c945127e1a0c360436f86de16ac7e5894c8633252c48b86e5129230cc4748907071e0ec43d5894d1f9e0c6448f43b1922e1b944a28949186623d443788eb108e121c24284830f3e24bc195848b1dbe24a4331865d1ebe16b42d38731121a24d47ca8924871f252c48b86e5128a25246198717060a1ecc3d4846b08e20ec448683b9126616ac85c82290dce193449f822d124a0d7c399838f12691b9e4a586e50f661ea44a48717060a245c2d590b90632140c114845f128a30cc47888d90902143432e86b30d8219fc361c7090f250c6618c891c8b57121c241825f04c2247c76f89408773252448b8305097e4b7441f825f123d0ec64a586e50f521d043d9847508e200940118017003e502448b8945129230cc47588a50e2e0c1427d85030dce106c2f583b10b4a24cc41f853d123e097c61988f111b20c1438b83b91efd16962d585a5126a24dc2e993651226034441043b98902120c36186831b6a394c75a83b91d7d264e24384810e2a1c7c38b8635132517ae00b801f1eb5042e08585ea93070f841eb898289170e7420f83d7091529b620f83d7089929ae2f6854e82ab10dc0aa46198cee18624c8c53b1321187e30f919a863f18bc825426f84de0c7a364c5310d9129a601894ee94cf0bd462446478a6a191a532c383184113ce0bf84f281a7206c0694a6385463382530c5232135264633f8b728763007c28183b1161120fe2438483107d035e1e88925123a264420380d71221296e0e08e0094a7131c67c4a4d84c6247a0aac50d0a160e24218815494970fec80b4a478cda01249374a458e6218d251fc50d0a0628b621990ee92eb1a0c4ba4a2b8e561622514c3a70e31289e74482df1b4d28963a0875b2029288e29589a493130124477464987f605ca135c26b0c9126164c283db1311288627d80170136101c04c4823924a0f4c49447c1925e252c1f08924850b09f4142885d091e012429386bd25921f0425792c7112a1cf445e82e31df2232486e814081e703cc4118286943f001c1174a1b898238640454a0b8e4a09f443e86f2876b4a5c1da4a09829a13bc9814a03843227e61408c7e93df08ec124802693db015490449e79ac6277e6a2816f1a99276e3c5876a916314a402481bb0146476c81646159a0e32cc86a8ce489bb277c4ed818d0316346a177ce8d05be36aa152c9ff13c20c244f7429389ba0a9414990a305dd137601784e51a410ece1d984dc871f23ac45088a511e222c435d86830f661ddc3b883a907a21bc41c7861501a2279a4f4c1831a99279e114835c93cb1d3c77549dfa99234da4eec7610f09276e4ed8c5b1aa9276ea648d2e9087021c0288d72863b0c74421448b861a113221dc66d09150ffe34a909082d705ac21d83fe93b31034658449387f6124a4ebc23f276927560158c04840f081c80949d3875e0c8423b49cb884211324ddc3a9080211da4d9c12525ad114e1d084531f021c624d4c16f1a0926568eb84bc93230e64a10497b82064e8a139c6af04e61ad24b9c42104be0e748f346eb8ce61b1435746198db21de434d46178c2e1bac30c496f91f237a24b6c7450b6d137613384dc91f7050c2c188fa92cf149ca3e49598cda3fc24abc1170b3524c60468fb92609116601784e7280d0d9e81c8295839e51fa0c1c9310312060c70080d101121bbc70d82951c0e0d9c35e89571c410a560c181891c020a548498cc286cf060c0bd81891c02022406886ef052a330c4988e1b09de2f6c5ec896d06ce02343ee87d520ea211477c889712ce384c01789591c2e148c98285e7029a35446bd925503623e24222846508b20c5413c930892db45bc709896797c6385c4acd2271c4524c614a818903063804068808902f61bbc661814d09d617bc03f82150aa209e422284690d76381c79b808c8be709e4a0642ff8e8a1d0c25a429583060a5470d81891c0217cc3678e22852b0bfc04480d10dde24c4160818317b62f644ac81830312380404480d10dde0bfc49882951c2e259c2638ff292cf0b045ec86bb12da384c2638115296e188214ac2ff011203443778931058206240c18e0108d22f6c5ec817b098a259c35d896d1c2646341b885e7022a0cb4a5b8211052a3f524b6c2c117b62f64823496785fe022406886ef12620b040c18bdb17b223948c68959a08e384a498c1830312380404480d10dde0bfc4ab85251261255e35d895588da1e047e34931830624c40398e129263060c70382ff0112034437789551262385a4aac519114e381416392931c4524c65b08e2285ff060c04480d106ce25547098931097e) (ReplayFast.packedGroup 6 0xc860128017003e008c183892f03bb1e743d380ed929a0774a0440e9929603c448b80d7004a005c00f80230db225241d2874b11d223d4483886f06de25ac074940901da1e74169c94d03bb175c48985d1077224da076c0250046005c00f9409045203c448b8949074a252c18c892f0f5a3b844898a6d125207743e080ed12390776114839f1d0903b627d80170ece0fdc1e6809905ad03a611480d706321e9c3cd892f129a109422683d10c99035e0788487090a035c07480ed122e252c4a2892f073a1eac4a4874b11e223d446c886f091624a47af873107621b020aac24b064103b606b80ed08022472076c0ed01ae0ea419c80f10632121c2418477070a055451f8731240103b648e80f101ae07741d482d301d20c6407682d7122e252c48f822904be25ac4a440ed81ae07741d480e909f63d2c1ae836101da08a438a891f20c225220eec0d707520c6421981dd08ed0b4e28684fb0d36493c35041dd81d2035c07884870906245c4a585f10f5225242d58edf12d6197411494bc81db03c448b40e981e2245c4a580d701e204cc1d483190a1a13ec00b801f01da10cc48e89bb0802493c34d8421127e03a4755871f12520f743a98911187e081c4898077121a0e8c6828771191609f44bd890281d313ec00b8f4f05a6064c04c40d781ae252c37380f10266245c4a48925286223ac48e88a101d20fc462c892881d303c448b8949074a035c4a586e7124a50c4475884701d20d2c1148945123a04cc18c81dd12521d4c7b686bd072a3aa44a6879f0a9d077680b894d059e1d3c33f8f6c81d3035c078891d026603b4219892512960c64286801f0a060f441d983db1252405c24980af0a9a09cc17e40d78632102c114894b128a252449280d7121a03a41e883b30f820f6c1038431125103a62058229128a25244a586e701e2245c49280d7121a30cc47a886f123a17ac1d28319090e120c74281dd01d2198c20387ab125e3b7c4e5891e880f142c0118a21080e0fc4488817713d103a607889171296252461988eb114a009400b801f004616b43d9940908ce11b42d240d781e2245c4a58c3311d2241c1b780e911ea21bc475884711e2236448e83a5124a0c6420a8e8503ba035c0928455125d105618c83d1059e19fc360440b81e2245c4a58949124a490c474890706de25aa1d9c94b124a0f94488422d922e2494116893e876310844a54133922e2514186892e81e30ec44a5813301e2247412184208413007c281847081e303c4099867f063208241b4c2d71239082607881330cfe0c6427d8017059e026a078c1330cfe252c1d88487090203c43808635084103c60788209063a0c6421983b1002e007c1b48657076601e21b4c94b0762108409940f1826619fc104826707620c64243848109061eac76f80f106ea1c04156863509de196a078c36906f6102c078841504120ec43d58441026619fc1338319003e140c17c8417015d102e099867f06320e7e499891c86d30824133831912ae0ab2078c3b1026603c41b4840b0cfe08fc18c84fb002e230a190c48709022912078c50d090e0c84123873101e10da61d5820904ce0c6400f823f13ae422415641338d7e0da418c894b0762143427d86830d3604cc1cf82090f56110441f8485207e1e2c7c7439f86720cec008839f1d510da610483b10266143427d86830d361eac22086a1107e0da435f82670632007c2a6903f0f160b2c3028279002e12144ba82ad0cae3e3c97c801114c63f145bb4975890a0dd47c7468382660da410482670632007c341897506f60ddc1d5854d123a105e18c893305a2105c0cd81a103b525d6104826706320da415686bf186204cc4abc3b1107e08241338319002e1eac22082f9207e13bc086493389f6005c1fd88c381320b42341c36906321936167891c873f260c4c2413384120c641b4831d0866252c1d8850d09f6005c00f839f0d361a8432b894900f204cc492864d07a20fc47b68753125119362198017003e01e432682cc873f0ebc18e8433003e0e7c5108a0908ed0e7e168891c86d30da4121891c86d3252c10483b1090e120c3418369073e3b7c3d5483f8e821eaa1cfc229121a24bc49f8941073e1c7c76d889111d61c644a44369841210cc1d786830452252c1d88319090e120c486893f0e3e0da476f87a9129225343a78a290be223ac23b88a11f391a0e35f850d076213ec34d8c3104120c64341843307650da638f89411db6252445c889106d223ac3a543b384ce143400f85030a9a40fc98883b28d071afc28683b109f61a6c618820904ce0c6400f87ab0e82110434146bf876229aa341c3b30a99108649f868312890e9e02090591d150e56215838f8eaa09a6585924284130ec4281850d071e1ad413583191296253448f89411f9e242c46188ed286a24fc3d587a912921c5c3a49243074e24944868339048e1cc4104826902aa26ea1c7c3b1072a10dc1c7894a872b0ec44a583950f3e007c01280170046247c4a294091292108438b89450a1a140c35986530c9e1d1c499893f11e214f434188d90d7d108638b848709021e4c37d826b12821d1c47488f1117e2364a1a893f123a090c31a86570cfe24cc29e86be84d7121c241826a872b252c1d8838f925e247c4a2830b0842143428189490e2e0e841ca86b30c9e1d2498e838e872b0e8438b915b072a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440415992e30ea21c7c2fa855c873b010c29184c508f623949e094a9112e09e4302929486db52a44c784f086c339341b0836d07390e7e7c1948d03c609e435d863717390e7671c8e592592225c1c7d075011a34da1b6c3611c9a0db41c78e38872b0864336883d24f50e3e14093c10d7a39621b6ce4d06c20db41c794531c4d0e3e726836106da0e5435e838e872b0db41c788e5112e3ed42718b4f11a90e3ea298e3086df0b9c472436d8a4614ec72c8e451c720104964946f1b110d86726836106de0db21c2c87d20fe52221b7cd371c72229c4cc8e2e86db0d8433f8e4d008613147228d371c7202348d888a70faa3e0c505931686c709f43794361a2d6396c72683610ce61b141b143698d8a19cc29c86eb0d660bd429f93df0b650d8e1148523098a018c7228e391e421f2c3e487cd10ea21f444c848f091a522497183710c0a15c46db86370b16179c6c4853917ca16cc359826727bd0d869ce8e2e869b3c843e487cd1b6e30ea1a5c34506ca2a3a19dc017006a2e5428d808305e614e419d8510820700fc29393c303ca150c963827b0506225c44a8fb510623be40518103085a1edc10c866d25ca1a1c34287530e3e1824456847d001a157c880433b8a3600d4271921711aa1d948f243358b7208b42db42e7807e149c44a88991df21f3405280a3261e472417382e50206212a190c1f719a50c6629c86c50ce60bcc15e829d29690b4e19a83370f690a1639983ab06c509de206924e84d710b4081886884d31ccc7bd424b810e1724819422d8e5e416a104c3452a3207ea0f8c3ab048e52f20f7c4c518d907b61fb943683c752240eeccd7011905f60fb8e8682d706ec99141558c9e1aba0a9c78b207504ce3ba931f284103c62918371250612a2077c285278103b698f877281d3421475440d783364d6a012c02509861304680402599f6131c7604023a09e199200fcccb0982333200bc01701d2035c2868487090a140c3d0879701e2007c31b86af12920e8401283390e5a008c4a6842501da11341e880ef121e1c4c3a68789121623b448e871902a903be1be8c35283a0a747f6824b0cb903b643688ed01e250b44a44023804a035c00b87a101d2008a012c01701ae1e5c4a6894901e2005c06b87a1084a009448e81e30eaa09a4492402592920094492890501e210944a4801f01ae24a43c492430de223a445f891d0c720ff4526402581e210944a4892507420f4ca13401f9292007c06b80170f42251200fc9410e86007c01280f1002e035c3cb8487090a25344928917084a490ca0f88f1104620a448e833b0ec20ff4389891f0e5208b413b4025803e00943a1801701ae1e5c3d0850d090e1214281826b0d6a106c7fb891d01e2035c1fe831710463a12012c0f1002e035c3cb87a1123a078c4a68925083e0e3a011c13313b2247200fc01701ae1e5c07887430e5a121c24283390e261d840a9874d003e23a448387891299007ea1680f0802f03b40be80250046005c00f940901d2035c2a78d9101de249419c872d144a1ec2077c0e9125e251407780d7002e13ec04d80990822078c1e981dd1d5103b60b580ec82ab055449f416b804a008c00b801f281203a418280d701de249419c872d144a42da077c0e9125e25241d080d7248623d44378ee1116a244c494816b122207bc1ef845081db03a449780e902fa36442a780ef01ae247420880ed1d0a3aa44a281dd8d7a3aac008890e81db03bc48e817d01da07840ee81e301ae1044494876102d60ffc489893f0846114c4a441e381ae24a44a283fd0616247a0eec0e902fa364406b83d303c6077448783391249077606b80ef123a10443c2875b03b905f606b879503b9054e212841f131503b64a4815301de03a406b80ed02fa28943d886bb03da05ec3b68487090a1e047fb8b591fc62ffa0f6c91d02a603b40be80e901ae28947bc87b081db035c07780e903e203b4207893b125e035c1d081eb126a24949a589130e3623ac0b5884712520f4c1a680d1035e104448e415381de054c0f1c0d70e5a24920a9c0d70efe06bc4a480d101ae1df43bf8715104208a41b440ef81d2035c2408017004603bc0f8821502a61c54395877f0e521cb48da877d09ba253c4b0896312d2257406d8dc51b9a1844410415381d203bc0f8821502fa054a0eec2d3127505f637e854f17dd03c6074892e81df03bc07480d70a1612040128017003e008c4978911281207bc3c080f10dfa29941b689450a9e2fbc61883310d7a35a40c18bb881e300940118017003e5024078877f01ad03be06b850b0046452c0774153804a008c00b801f281203c606b8a2505a503be07784b1122103be83c891081db03bc395817c81d3035c0128017003e008c3cc87a501d9035e07885eb01ae03a4078891712960c8448f8949074a1c5c3a488eb11ea228443781dd125e054c48883e303c6244c21f81ed1fba1eb43ba874d0f2507b61f187170e9223ac450879b129a10944f281ed126a16a4486415381e2245c06b894b03ba24bc4a48717074a1d24474890702a624ec3cd894d0e9e10943c4415381e2245c07480d712960c8448f81dd125e24744a48717074a1d2447588a10632179c7ee87ad0696292c2f3892f129224a43a9841f1dd64b3c104923f126a07840f8837902a50d2e1e883d7202e24a20eec0d7004a005c00f802303b9) (ReplayFast.packedGroup 6 0x3f3436693350cb609e431d8311125a450a350c6bd169d17f6272804f005e14e4042913b028e160c97988db1eba13fc14b86550c9e4c4478885b5072217f408c43d18a2a04b41e88cce802f005c4f7468d802e210a343c0170d191a1600b912089bf005c26f447f802e11fa08cc0170231042600b81088d07005c7984657802e3f92326c0170eb9144600b85108c1b005c7694027802e009a304c515025a334c8b78e5c875b06bc4e141ed89ce18bc33c82a30baa528c81293a702ae4d7427e84ff286e07b41d6840d2146450c3c8876a8bd7139c3178fde8bab139c78245d184f20a5c15583110b8a439a2aec4e5232d14560968515091617442ae85d5264207dc9338d828bb7012429187e310fe225c94845d58baa38d42ebc6bd1071175633f853b00822f8c35e8be71afd17462918cc909822c722d5c6bd29190a3e16c909d08ae118c8518c45290101661c58059051d169614d802d0f5e0f0c5eb801d17aa41522afcf0705b2224a28ace59091604b466785150abb13047224559802e23840278085005615648138605209e196c061922a8ab3005c015804f11c2409c13c904f107608c228ac5151c89153e16393848a2b20e472d86730d76148c0028bfb23624c5c7dd8be70c0a15c42f38d8911c213bca4e82972a19143616386290d25142e15186290d8a5272281c2a309f718a47bb44b185b23202249c2a32181122e1678d36890f0a8ca4e4485809e1c1a241d3b51629120615484e71e9201fa238c365142d107e91b90b2882b0b7c20342cf871e0b3c20f841488470d14211441f9e820afca4b8e3f1c5e107c28a84211b95108e272910d0347068c50b4421868a43d40bd851b0552139c812807f2196181408e857126f21fcc073441f8a3644ec27042cf9c9a10547a08421071e0b3c165841f1c710b3e21184151e820b3c1c7442388e21056726838f0052105491984210846391472c845117da38ba211c38f082a108c210447d88be0caa211c0292466391472c84511c5e44c415d84ef049d105671c84151cb60e3c2118e3888e345bc1c7416982d24bfa22ccef910fa49542ed9352880f0eec2e081c1236e1f8c4028831080e059a22ac66d24dd114626083dc878f2e5490b83c70ef6276a20fc41f1cb111367a685b8884710842118e4c885b00a40cb80c5028e539493a91aa884739142608fa109821b14277848f0c0a23fc3f2888121b64bfa210c3df1b11107e5e7816f1c5d105e99988fe882b0f7c7268e451b12273c72c440b8a46130492f94a9091e0c247d44407800e0ac21efc12d1cd2396c1c791770a72493402783df000a2fec22c43fd802e345c7b743df871e00a429d83fd274a0f7a1fece5b071e14ec1fe83df07ff005c8bb851d1e6205b48e043fd9cb60e3c29d8e01002e4b7c16c91770362391471f89eb17920eec28e8e2f1e62470410c85bb02f640ac15842cf979e0b3a1efc0411c890f468b78e5887730c1c1f3438f825a333a1b0c2a710c5068e2c08364825b0e3c1b08e4d008613140968e5b0da2068c69b81e3173e3e0a137cef910fa0ee492a41a39a6e4d14722412d86c2396c1c7812d1c9a0f7c1e8826f057e238c7e88e0103463624021852308f621346e5426f87a21b446c48e3f006a146c0028bfb09c6485c8f888d50f16372c302826f102e4de21e8c3fd057e36241e88e4487fb38fc26284091c890f7e1b08e5b0da20e3c0968e4d05e60f7c0f283f18e86408a1f1d0d5001e14e4368850f013613fc98843df8da2391417984c5000a51c4308926910e609e443e832b291218dc358874116d50f767d0947087a31314a3886110f8a21cc13c83b19df235f21c7ce5907620d847268043098a1b741e886271cb619cc1c783dd1a6e02347c187d504f209bc8d286a90cb90f7602184c51a163e0c13c918287a30d841d88e4d098a396c1c78d37022a39121c7c99f0c6e52241c7887e8627225c44a889910ea1f34247848d00de08ac18943cd830a1ff21dcc5d325c50ec61d8916b1cb10ec672683611cb6396426283b08767005c02184c5112a22648d2826f0f9a1414353806f04f252ca1d8c2c30a3a453430280051c8a2fec247850f1f42362218cc2c3034904b60968e2f22e60d82137c0431df221f499c8c9929110796002833a81e712bc13184c5278207941d180f2825b3914096826f06310e9629184c508f6239425794a909e24f0444b85f50c1a22f488088c10ab216fc456431986c2393472c93211a6d09be717812d06c2393415e86290dba131418c826f0ba90c6615e862923c21b7414e8673051a04541938d0b0a7e03fa146c3190de909be01b826e825b04b4722428785760bcc29c828c825b39341b083a51c5e04b435d8e5b05760a741438e59060a148c2628bf517f2362433682e726be0aec14e82871b1200cc02184c508f63e84937848f091a38043028db70ae2094c5f287c9042e18dc9b69489023a21fc534800d01aa372a143c2f3064d09be14e82530cba09bc655412d9c5e0aec182829d1c8a131429188e5112a21f497188990f9a12bc019804308f652a4278936d278218141d1810504c2094c143821710561f0c09643ab8a461314a5484f105d212bc9e085f50e4a226413087cd104a0e8c9b643a586c238bc019851d05861b7489e829d273a4cb2159d2c9095e225c44a8fb5106221f43368c9f1e26)) (q (ReplayFast.packedGroup 6 0x43d20f2c2f307e1048e1fd812d0246079414f85c319e2146c01a84e323e2432c24c8cbb0ae218148e887e30fde201440c921d1986238c6758209831608221fec1251f650a7e2e189a919c9079602483e919b5048e1fd812d0d4e0a7c0918b3d196633c40f28d068247048c6d384e3012641cc6bb412387fa1314a2d8043098a0c140028897112a2264418887d0f9a5224037806d0c6e1cf413c828304f6048c37886d105e6435405886b10656015c3a08f448de3323c1ca43fd800a32346dd8ed106763ae214fc12d053e33946598cf11a0a1af49d58897100a00d428d8083025a00146838539167a138c8f8849919760ff490e8cc28dcf127479790e2853f131414f8043098a471c0f78dd724b23a2235fc4c528b51a9e66d8e6b1832364c73f86a703ca3a02353c51b1cc21af48f491f11ba11a4e33888528c1713040218b5d291201bc650848e87f704b41fd84c11dd204b430586930da21304a2d889710ea51c482b8d048d270c142608ed10c2251c46498c8f1a0e21e443d80430f7e1f4c99e806f0256048c13d83948c1713040968cdb1d021b4482f43fb89820fec305464983de36dc3e4460b8a7601042608cdb1cc2364c73f80ef8d7a03ba1fdcee9076714ec0208dbb058a366a1a5c3fb064903c60099276815302a4096834b25ea07dc687916f0092356c26080f11ae10d2e054812d000a0ecc6a28b81194a13140218d7101e2356c271851923e212543c184dd035e346c2c0834b1aa903c60788c891a1d03c64cf86370bd203c21f4c4c519110ece09682c30a3a0fa48a686050ba6001428a851d05861a743658673010645ac2f48cf11b4e13141d9934e8ba7130478c451585860f8a1f4c2c307d214522e1c4c50086322228acf411d750fa609684c108f63a046839233008600c46fa831328b5089e16c932881ef18ec08840a981ee089c09683e922de356c00284ef0d8a19cc28a916f1d12369c2f480a91bc62544750818b116102a66d38e89198a02a44588ea0815339ac6628da712ca10b451383b7043206ec05443e98d8a0fa4297cd5b194a35146a684e30c4e07bc3e4887d21b652221f4c6c522d60fa2245c65b2452009a1f4c67319e23a2473584c503de1f443e4884510fa522431b83e912a23a821f4c281088e0c3c16c86b30a724e846d3422781ee35c48b58eba81ef04b424580f7044d0e3e1dd89d3143903de1c78d45098203dc7748d0e81ef1304a2d8b8109de1b1433984c1000a225c44a880510ea223c247848d0c0a184c30580f71a364874694852f07d21e0434d84fd11c2008c06481d30c9253e2297cd1b09de13740d78d55068a2a3c9da949c87d3181434940f78ae202145bd8b7f0a4611ec06880f71a52170c5888852871f00141c786730d8a13bc28a84c107d23ba46cd43e98ce61b14277851509820fa4a2d851d0d8a19cc2608523112e225443088751df2123c302870322921db416589891aee14bc6d043e98ce61b142778515028e403466284c11b42111c95d8cc51b421b14339886110ea123c24686050ae21c0c534876d07d235ea28ac53926220d7a1c7c4ef000a130460c835f1dd2364a1afc0290219089e245812d044e130414f82ce844f04b4113835f071e13042918ce51bae010c28a81250f961f245ae933d10ea3be443e85e70c0a12348c5948925c615c46cd86370ae7162c1b4438f8982516c362851d0ce6130444b889910c221d43e6848f1e42181465d91490e060b2c3b6852f07a10d7e260829f071d089e096835f044e33921afc35f0982516c3628cc501a2147433984c10a4611ec44b889d112a226443a88451df221f43e6848f091a0f4479086050c26182c2238b3b166e23fc65985390d0616ec4298671111a129431b86b305b241f432e435f99b6089e362907081ef013c813829709de236c0a3802b018a03ec07b80270332089c1af448b825a122c7408d711d36174c6fa85e91926323c260867f06e2225c4308875091e1234309860b0ae62974756844703160d141f383ed0ea651543b845d389824e347748dbc891704b4245927d1a0d14be223818b2a0914560218f21238e375a245ce811a0e0ba444c87cd1e423a6a1e8ce851e4233aa1c7ccdb1a123742167cd4d1a8a3c84652412d9c9a0f4409686d10a2a0e3c27382a90ba60f441c7848b059e07dc291847b011a1f743ea87bf1df238bc10c866d25ca213c1db85bb1b12012492a87b50362056c05b86a6859f0f440968515071e122c167852e8d4343a42da452fa2de38c40fb8d8b00921b4427382a916aa11ec0028219011a1f743ea881f1df21ed492a8f07016e06c416c852f1b9a02ec70083211a2e05cc0bc81af07f60fcc192452f805e4bcc2c181470c0a14ba304c4e70ba718bc33242d585e20c9c195845705a90c8627382a902b31b44332412d87a2174c1548515228e182435083d1025a0c846c480490a4611ec719808d0fba1f5410c866d0f7e3be43da82b7109e495405b8159076e16ec0d886a782f23802350c2cf1a75174e0968cd287a338e4350848b07a2396c28a85d30d7a02343ee88d1169d174e04687d510fa3be4291893109c6148c6c4804924aa174c25686cd21b51a8624583d10a2a04b404687d51df21a8447f8d8a8d4345bc66743d19c721454096848b1cb60f44667808d0fba211446886bd09ca14e40028bfb0d42) (q (ReplayFast.packedGroup 6 0x1240508a27258e1c5425f94a31cd511462a085e725dd0e1609f84ef13a9095e044849f03da0a4c038819d04ae19fc040838507662f44250438598ae369c8d982ab20dd0a4e044849f03da06740408293171a4a9c0388f4b09f213fc1c284fd0da2148c1af91a501fe1f2444a90170a8210bc2f3872f19b61144678472f8092148c23d872f26760474947472f9cd6384c0559464870b0c1420d86d12622463c1c285d39b2636842048da687c732b40208cde86634edc67e4293810249640188089093e07b40ce833105260d7c5c38e8919ca19b4024847b1f4249bc9c88e07028636ca1afc4c1098a33c2149c35f05650206044849f03da14ec04083e300e2214428e82931d7a130405090931d3a0bf416f8a0c87d3424c68243e381020fa41f18d048b0f11f44288cf081030fa4044849f03da161c03885d3097e13040408cf48ba7161c044849f03da4a9c5c683e90ba6424c66e840919d9174e038909319e9161e044849f03da0fa433f853b1d36341c0388ebb098227ac2c343e98112127c0f684c507d249642e98b8d254e1afa396c5e728c91afe75d86099d02102475645d3a4b20f8c29d85d300823aea2e9c3e924b2174a079c043098a148c2a192c701e622546db8f1c8ba7131474d8dbd01de3aea2c3cb871b790fa676883e38112127c2c781ec86db12bc9e0828106d90e1626084c5195d07b605485d307c604b41c28d0f07d23294151850b1ade182444a81ed0da23ba4260858683db2e040028d4d03da1af41748d5a8c1347dc68745878c12356a1f4c0a90ba60f8c1c28d0f00920fa409643858152174c1f1853b070a07dc151850b0082356c3178e5e8aff0b6486343858152174c1f18523025a001465284c50afe161c35f8d5b253618bc14e86d1070a225235fc6d120e232922c3c67f194a14ec6a686bd008247a46ad93011a3515fe652857f0d7e32922bfcd6f0d8a19cc0218539010a19e45c08895113221f43e69489276618dc68d86af20ae356c8b1919f0afe161c88746f38d561eaa1f1c12d0de60f8ca298033000a3ba425f84c1098a315c67882a30e923a2439682f10e5d1d2615180490a461af4592867a8e5f13bc69043e3a8a600141f1835f897e13042628da718ae0d7c67843e38de600cc096800507c60a8c39782bb03ee1b443968ba705e20bb42d287df21465202397c0050e5e369c62b88a88e5f0a8c29d8bc91b361af417488971f6a38ac78943e385661b441f18da720be32ca159c52308f60e9462a8c5119e23a2435e82b2874b19fc29d8041174a2e846598d9b0d7a0e9238dcd7b0082384a379c12d0de61c6a396c2a305761b44193471f8982131467946f3a8a64e74379471b800a1c6a1f1c2bb07c51c6e38d939d1b751c6ea29853b273a3234378850f8576143a378c0411d71174e05485d31ae204b4a298dbd00921bc475d46a7933235ba2e9c0a90ba635c21b6c4c50a464f04130836c8ba7514c305867f025a08a429d8ebb0bd22f2402083711a0e0c1444b88950ba62262305cf431da1174e43a887d0f9a182a2e1c1f71a0d11f628e851b1d71113e22788fe88ab4b24190c5c128d109b62f487ce824702544e940a9825a02a4091826d08fa1a9c00285c313be1b4415485d3005e138c5c080490a4611ec33684551a520c84302861d23a21f8c3f28fb511021a2464b876d2a1218dc91484ad0d1a162c7a287ab0f161e3c8a192230b691c568df8f068b87170c65245d39ab617fc2e946a78152048c6b844e1828e03140cc8fee890323ac351426d88fa02a40918523025a14ec6878481194a27ac6ad8d711702139c01780050a7207dc6a686bd009e04b45ca85fd0bd24c1444e88450d4e13847fc813d02a2486c86385c51f821b3413646a78bd2346c69481f71a9a226c98245d1900a4872270c04f0ba112066a28d0f098a12046b885e928b62d74270812509fe47c468d44e18086131444a889910fa1f34a448bb70c6e3fec6a64481898a356c2ff8f1888fb02a40918d6e889f0b7c95287e28843013c22742939b7e27ac75e4123824604b435384e108fa0a4c28d902509ce0124014800502de108424082a921ea01fc0bd811d0e0317a435b44818cda0864302851b009211ec61791d124de1f8c7039217172a3ed44188d170f161a2415b876d076e1daa210ce9b09023d046fa82bf08423ab2149c51b204a18140028c190e023984154947b00a2014c38d86bb1d023d1419582f105251c0602485230d7a19ea23ec4e10e021c5402480290a46001438d86bb043219b42288c571d120aa40dd8c89223212fc69082d908f91c6e0248c708e2b4034735470182de273c73544e1800a39fc379851b09ce40943808e99090243d42708df30336108475547018c0a3234024852308f6086447782df0fc6206441882b1076e024c6f9911b26f200347108eab016e345c0cd81768de7012475c86f189823222353c123025a001435384a10de2139c37987011b3612047a08d77057e10846d0470183ee30bc1af8e9a8de7146c81286050a464e4a378c6a70a4600143788da703ee3a2435e8c571d764b7c1af82d9097e49eca6285428de31304a9b44a1805214ec6c981f7009e27ac7308e6b0d7a146c2739025219640dc03c864f0caa167c52a8a4109422922353c0050a7632346dd89eb1d72139c1af8ed087f70b4c1ca429f8336) (ReplayFast.packedGroup 6 0x11c2190cf41080640d2162d23d0fc5095e201947484170c24987409b8112127c04d81ec838700a428e93a50352026204dc1c321f2070c04d867f091214ec1058e07170e1c6a105c20b17a20e92105c257170e2f441058ce484af02045c38dd68387026c0e18bd91c0a2f6c16294711c0e388c8c78fa11af5070e04d83230102095c1908489060a106c1b481c3070b364c7408c19231d070e0218523017611ec308947110e621ec43b8ef710fa1f4c44c83710bce4cf4971948900de0b4c3da811d0252048439f8261043618e446488550386481c0bd928e86d30d7401481f72772174a1aecb3d1a0e463c65943238136020412b83210416026c0408257064202ec1918337a126336a191c0490a4611ec4204321860a106c6e88bc328e237d48c78fa11aed095e33f853b0082095c1d98d9284af2e1c10ec3dd1cc1026e0408011013600cc10e82bb1e8638846468df30176095c682839d0d76082c6dd82871da1095e0408f431be602ec898817b0a762f240d98dba843b026c040853b043a095c71080411d3202ec0c08dba84af3d0c04d421d9e8637ca04dc081043a026c6e18e211c0a0b0c4a98e0d068a27c41ae86dd296d026e10e809b0102095c6f98e7f0176083c6dd821918fe09e44d38ed0841f11ec02180811be639fc189820f06e1095e10e809b0022095c10583211b26145474043218086095c4a9847b0b820c8428a82651d590c861328da084af48cc0078953058614740408ddf04ae35dca638f4f1fb5095e467848f0c0a45346fa421d8136010c0318523043a381c7108e051e421f2c3e487cd10ea3be443e88992722123c25484a706e2388c2b88605231618dc2c585e706d235ea10ec09b02c214ec10e8041041636ea10ec09b043a058412b8d931cc2254c2e08e65030a306404d804300220eec822836d1d02201c5fe92db0f9a11cc7a7806f061a287212bc47b0086170412b89531d0a09960c280bb04320eec3dc88072089095e05d8a02843b082c0b04215808611ec107d23d1835082e05d81b31f4207049c880d91f85058602180630102148c6f98dd11bae3c843e587c90f9a21d443e88992722123c25484a706e237d46db85710c0a18dc2c585e706d235da04dc09b2126330c04081610176341491991b9001e05ec18286150367012420f41619be64bd465d409b813633947038e990a3a05846fb8d9a8137026c6fb853b008214744a980811986336c65d8ceb068a06142e082190776341c79690450d0618144058fbf10ca1db41f54181809211ec47f87e30fca21d40068881091a123c10c821d13024bfa04dc181010232cc0148d771b76364c28e89532382026c6d0834509de40e469c8a16830301240c081c12166058478e87e50a3a179c4408d0526a605345a241819986053447f87e51df2220444a935306e2162c66841619f420124040847b038242cc93785c10fc61f94402888125fe4d4c39e85f702c247040bd8faf02c60cdc05d8757091a123c392888c82c3341465d8d07017625440b0818519d5057e35e83210a8504fe0d983bb0302057a08bc85d11fe4e4424787e50e4a1f344408363261d0446324837081a32e1c74440c78a7601046728cb3170e341204bce2524d50206044849f03da025c063807110a2147404084c11d710206044849f03da031c428809708fa022424f81ed018e214428e84ff09f2025c040819d006214ec4f58dbb027e0044105889505d20dc435d85e7262203fc10a843709de04e2063c0970112127c0f6819d018e46e4038871f0112127c0f680971e9611f4044849f03da025c00880c701021b447a584ff09f24c448c7819d23720c1401880d11b76010c291847b234a1f24439889526764c3c9c8901f091e0dc41d18725016e179c95a800d28c90346044849f03da025c063819d23723412063c0c7012e1304262820f098a130425f82570102022424f81ed0a764e748e18cdf11fe1f8c41882df198a12fc24f814322d63d841918219080e43cc89382b1197e158c2cd83b7022e5392063c0c701024e74088825701a2099459d8b3719ca336c47f844f04321f8c3f2866f0ce2102c43a88810c261234446935284cb00c4044849f03da067408882571f424e440a1857115c9031e08882570092025c044849f03da06740188d051d32217476a939106e215c46db85e70f924cec80f811d018e4622107d25919e5044612b80970112127c0f6847d070a04448f885868223022424f81ed0102025c00881110f924e7423e91f11d1207bc7354111833a1b1433980a11df221f492a8f0725fe06c416c8a270c6e189c34786b10eb61d04373865d02221e3c3cc879704ca083a1c2c09708fa47c475c42578112127c0f6819d0a760e149768041012e0204044849f03da06740188dbb1966366c12b939d0f96364c40c8875050208649c88c7f045e15c46964385812e022424f81ed0a760e14038858f0de10e1692c8da68527367465a81ef1b29095e6dd8cb31b364e740f78d92812f022424f81ed0526424c04b420b827e082a04bc2570112127c0f6819d0526025c428808100620e1409f8523097e275458c80f5081a100458682150362179c92a8ef9112a151435d8fc6870b13fc27c813f0a460e14228889504173be443e91a524aa3c1c97f865903620b6431b801b00a2014c10586b914e203d2250ce890d7a)))) (q (q (ReplayFast.packedGroup 6 0x4edc05f8ed081e7064c40691bb1b75034606380a3013602041148089093e07b40c9880d017a46ec6dd8e991a0a514c08b8eb8818f0204044849f03da2f4425f900506bd028e0408089093e026c05180c183da02f60c991308147022424f81ed0cfe14ec05e80410102148c0518d9b0d7a150c2788895113215c443e87cd17a2348c06340a381022f4405e80810a46012433f822908f6031c5c38c29185a03cc35d90570a823e8424786811836214c2e785cd160a028a05ec089093e07b404d880d010202f4a298da6817b03440409005097e0302040c0810112127c05e84bf098a13040f681691cd6378c67880291f16424c81c8da71d1209e40c08eb902ca05820c0c169017a130424f84bf011207b42628cf1029a00a47c58da7212612820b4c089093e02f40f684c5030205a484980bd0112127c0f684c503020c840b441818112127c0f681812126022424f80bd03da060401a93b903460c14262808119b60b7465d4181893e022412b81ec82c3281c1f58f2911fd04a63028a3882434ff487940c1a8a602f606080bd01360204044849f03da20340c98d7717422e945d18161060a068c8dc8da71b7651c443c887310f60da43df887d0fa6010ca44948b00de0984094812082c3026c044849f03da203406080bd02c232cc4938a070766369a0b0c0bd0136022424f81ed101a366c06080811aee2d7c6dd8dbd12a20adc6d040c1817a026c044849f1b2620340f640bd8112127c0f680c10136064c05e91b907d2026c0c980bd2372030487a8eb9010237cc73f80490a4611ec10783130a82179ca32887503024e42060c0c11d020f7404d819321ea3aea060c09b032602f4060816107ba026c0c990f5042b424c67841618a461c5416c847521c209e49a381b121f9030604d8193017a0cdc29184750be24f3a05ec0bd0182058404d81a3832643d20b0c21d1d1103065c380bd817a03048b58ed0818302f474d80c1017a3b4404d8a071a0d02f60b080bd22d63a6205ec161017a45ac5d78e7e82c302f406080bd00920204291847b1d1239846eb83131f4215049c881810429030606094411cd503060b08117009211ec06040bd813602f44938169a2d6341205ec0bd0a3a3a6404d8193017a13f49db851d09fe13e46828029017f148c20b80110d764c4407f878f203502f604d892119ca026c4908d0519b6254404d892119e2068c59b8ceb017e23fc2278219068a02f43f187e50ce2102c40c88810c2605a411741a3810232ea0c0cdb701aa1f249b6415f91fa17443f140c18626044205fc47b0092060447f82c519a9026e044849f03da026c7a080c102be02fc70282bb1c0d02fe04d80bf0486020404d80bf0182068c05d815f21ea05ec73081f70366364a0afc09b017e090c0af42578cfe095a0d1cbcf1ba1030604d80bf21ea0684040822905b6068c16d80c1013602fc87a81a10a360204291847b01760ccc1a181f7064636840248840864708a419143438452020420043338452057e060867f02be026a16dc0c1013602fc040847b1b860b6c6eb81f7148e35da16dc2290cfe057e1828256818302fc04d80c1179e45bc73f40c18182026c05f90f503420204114815f0347108c706415f8182026c05f90f5034211ec05d815f25ea07dc7558dbb04320eec02482da82bf08a404d8321017d030604d80bf010245bc6f940bf813600d4291847b017e030418293b9292e43d40bd815f03463994a3b8e048347026c04082dd0666068c70643338086148c23d80bb043202ac426857718fe1ef43e5833307760a0c13d87bf00da3104090c12107290b7623d8cc319d602ec10c83bb0aee00f4024861482bf026c06090f502f600d49dc80bf0102148c23d8dc328ee377a060c0bf013603047038cc316be514c70240c1817e026c060815f28a639820afc52308f6057a060c2dd0686100c060434385ba100c05d852319ca33ac35e8185068a150c44b87ef23fe039216ec0810a4611ec6eb8455197502fe04d8035010211ec05f93b92466525c7558e211a0a37cc73f804301760eec10c82db84ca1ef427a93ba817f026c05f916b1c410ade10c839c817f026c05f80bb056e341474c8a0328a639fa15bd16b0135030602180bb08f6086450180c085670d141dd868325b63d3c50983650dfe1bec2e540c18f7a3a143df83bb18c2099205fc03501022ef45e08dd7197637cc1d28ddf077643d47a1817b1ba2086414081ef13f21f2c3e480bf018220644188f33045e0adc16e82db06860d1c338866f1e2d026e044849f03da026c70980811bc602ec1598029077207dc9dc8da71d4206140d943b9813602046f18e1305660594291847b02be3a220b2c02901763ae423e92f5074a3d0c8e08e891d4239ac0bd8345077608642e081651016207c3df8865045e0ee415842b38136384c0408de319e2101c159841f1cd60aec2ec8ea1077627cc1e790170dca181a20fc04318ae314c291847b109a369c206d18f1d750ace04d8cf10a463a24964946f0565101e04d80811bc6384c75c847d080e0b0c7a189531cd63a841a283bb13e23aec4f983f90d39101e04d80811bc6384c05d8e8914063d0c73541a3868a068a121cf4109ca40f412188d48803108c74243eb80520e945bc8e0a874b06849ad439d850207bc1a28f148347138c0d190ca8647409427383450c56) (ReplayFast.packedGroup 6 0x8542628523011a1f5443e93890c6e3aec4cf8da6820b424c6788043098a148c23d808d0fba1f543ec87bf10fa1f347c1938925c601b4141827b0e7a041475c830507f50b3e29c8da685270d140c780e682231b44182841b055200bc5aa88b2809b0bcc1f8918e8003013400080331a990006000804d05262f8c26085230d763394068c08d0fb221dc24786050faa21f468187ec809b00cc0688d450002034418986bb0642044424f80a90066013465284c10a460d32026c08109820c8c2478605091a15c42f8867310b600440198523059e2e046878ca50f922384026887d058a15ca191c03310f61f4c16741118982216c019853b194e0c0c82b81108643000424f80d101520c84260814d0be22aec59893188643130442d8011006635c4191889710ea0c82191c03306e2179c0a684ef12da0604687432195821232189c00101a200cc17488990f9a0b3c000849f01a202a429184c1158213c2181c0411a21034606882930002336c16ec08d0fb21f343ea887d09824c5c8d887250a4616ac1b18f1e81a3000429184c11f76127c12b800117ce0a4c29184c10b5602343ec87cd01a246c4302948d0d764c5c2b88fbb0bce1f5443e87dd0f7e207c42288a70022341c659867311c214e459e84c10a460b143598be505b20c7413c8feb061e0864158822f07a61e041e842c58c6e1904252929715cd0a4e00084c1093e023483a8897041e130498b852312e23eea107d45b0259034629d80410525000606880011d3507be0c18f0c81a303440008eba823f1de43d540d181a2047c00081ef22de3b4424f820f025a0ade0469075112e547a107c4e722de00bc04687d51df2083c7c588ff1b7d083e273802f1f1605bc6de41ef914e341a08fc0011d01037e0198d5a81a30004040c0331ae1013629181ef22724b8a000c20f1d120204068820f056e369c27785230a76127c162812d000a17a47358c5718aa314404689310fba1f543ec90751f761bc440f87bf1dee21f444787f1112e19cc36293ab11c20b7402685710ab2378c90e8e13000213d4a9091150c0a0b6401181d3218d000610c84ef0d8a542433988e12446223c43e804f0a7211ec42786710cde037c37586b50c6e18ec16c82b1076e0b6c08f85df095a10ac000878901ca158448483491159047e23d858b0946047c05b916c85b7074c7aa411f82363c24312802281bf13bca849223009e11ec3c385e30bbe06c42c584a3218e45b435580b7192e046c827404d98ae13bc36295090ce6238491187f118a2315473585390b6a162ca7b85591bc60864025811f0dd61ad431b82d9095a0ac488a8001009a1d5c27a82db08561e24484890b10b21fdc96a812701bd047e3c3811f0bca13d40d8857f22290b762778e6b18ae156421442db809e13bc2f185df0362162c8638d192a1e16d2162cc5718a6060208fc4ef0d9a54243c3878f0bbe488c08f42b79d1239ac4538cf083fb07f4678424393423efa107c0d10102083c00882b709c630bc6cd82431d310ade04080d1041e0044271849f056e45bc017808d0faa41d477b8897058a04b46dd8c8d0bfa2e546f9804f191a00449d5921d0d76388447095092902413c6fc868c858b45bc6a88dba856f0204068820f0022138c15b88a71a0a2cf41218cb2856f138c73f8c191b26090e33986c5092a1464313868f010a14e40b2420f841e090c0178c2b09c6148c24f8d9b1aa2013c2fe812d0bd230bc6eb8b95011a0624a6187dd0faa1aec3df8ef7243a2384703950929020aac82785c50d1a320c86342438a4633942628043073d083e291849f041e24c412182578bd204b2121c49f0a4624c404687dd11a2211427185e7029a25b46a8802f0d7a2e8c87991270af6166c1bd8387261209e418a844517d63faa10ec12d0bd224c2107c6bd093e023483a8897041e4eac096420f811a1f54291893103fa1af4019847b041e19fc36688fb19760874168866d18e62af210ec1b1039623e4661420f996607f629184c50b550346040803301a2356a0c0d1b3055640e2068c03301a235320b2c64d093206048a140d181a205920c0c01501ed059600884e30066045c33986c5092a1464313868f0b0215ec24c801501ee05920b4c6190e2505966878b8122ba1a0a08bc0331add034624f80a9006603445af80f31aa2343a068c0331a8902060688081009202842918117011a1f5477c8a270149045e04687d51df2148c02480a505b221f40248523093e474408b812c82c30edc05b90fe822f139c2f8814d12da127c36690f3224e162c2b184ad0c6e1ac432d878b135642ba068c0331a9a02040198d5b1a8a45bc0b78d6e818f413c078409b9e7a009a040c09b19ca45e404040bfa286125204dc0490a461314040809b02f6034204dc081098a148c24f80c6810302040198d6f0d8a14ba040c081013602fa079c0331949026e0bd80490a46131404d80d181163e6c3ea907510fa225c18140c7811a07f47dd90750e5a04b2040c081017f02fc67280c18a46269205fc033193605bc64e4081893e131404081e103fa07b2040c49f025a1314291809b0102023204dc03301362d7c6a6409b898a00cc5c38d3c81033eec83a872c8067022424f8081018e026c060803281471bc46dd403381a2031c051809b010200cc044849f03da281c0c980f312423a6427c84fd09fe)) (q (ReplayFast.packedGroup 6 0x30606f80c10101097e0888be70101044612f8e8904be044400080330e72098c25f826084c7037c2eb808084bf037c115c67f0102148c29d84c104290446040822b14363a24088822a84af127c12b422b800208ac25f84c104be09865c58da684bf08ac26080df0102127c0968e890d7a4bac047422b81be148c040825f04563a2212fc6bd213108ae33f85230a76085602085ab1b350566849812c81df15ec24b40df81de037c768821501de000414d862f09ce056210ac08101de07dc06f8d1d1d7108460248fe683db06246fa41178546447a077c1ed01de045c76841ed81de17ac00041e38b06051c07c41178aba000207fc2a3005a13bc0a6912f2612014c2328351076903be07f8eb901fe03ba088d097010103be0778eba81ff02045f3853b0146140c00040ef8a16000206fd4a70001020624f808103c207b206cc5bf0d2502a616380a8810300cc06c80811a1d03660f184c501de148c23d85db01be4402040c0d9060a106c0008081093e04b405890c90daa11d42f88d91134e0a647ea40df81be4d3c22c889481bf173c2e680de81e7138c08840ef806635bc00080d9057a020433980f3022e08a418283ab0d761304077849f025a3e842478605118a2d2407f87c9261e09e423a853f064903ce0198d6f01b2020424f812d000203cc15e86cb05364a3208bc11701b2020400080330c62356a077c0330002127c096808101b203bc15e948f1a1d03be06c83050836020424f812d0066084468840d9806603640f184c5042a35346ad80ef05c1085601980d903c613140408001007619e44cc862f09c620bc24c857b0b0208545c38d6e842b13140008229006630ac5b48b6316ce1c4c1b784ff09f21aec3c580fe83c7127c0968001006632940e3c02d05460534277807d02970144090c4ef029a048455d40d98066343c06c867f006614ec0208d5b01b2052c0408001006618bc2718d4d0d7a28e49e040d98066343c008814b00861314040849f025a0004019853b14ce14e435381c70ce618a436293111a9a356c1b689550be223846aa929703c621fc44180d910ea1f4c68d848d00de00dc2b88279061a0c2484a9359012e34a41a0817b10bd078e02184c50a464e2497186370b162f9496682790ae20dac03740d98066020400086c50ce614e4988862914ce010c262849f025a21fc441886110ea1f4c246948b00de036406d830d06120fb442f83e70eda34a41db8fbf2052072ca7c41c7860635720a5c081093e04b4000803317022df4687814b194907168b98000835b139c5c5410180264d5a06fcb0524a903560e592f0816717c494740a98d8e4e02036c5c31b79000601980b31a8a06b424f80b3015207840f1800100861314291847b1f42123c0368ef910fa0b4c1378f0724aa4e241b881c7038a1cf413188990f9a01bc45b828306e501b62628fa1091e4e44392804308f61f2444a948b00de0dc4141822b1836003408080d50ab60aba000c1e3035a000424f80b3015200cc06f8d5b0dba01b206fc0df042a1aec036c4e300861314182841b0066148c12f854104de2e043e48475183e0fd4036806f0eb6047413c9127242a460a12fc043098a0784182852308f6225444c8ef910fa0b4c13787cd1e0e49549c4937300de11d42f8826b15f9085602184c5006611ec25788e50e7a225416981031add08465c2918e83c7000424f80b301521b940f1803308ea0c1420d85f11b22463c6b841e38066343a0d6c001093e02cc054803321263292099c08d020b130429187d50fb221f43e6887727123c7ca45848d091e09841d185f50e4a2092059c0b3011a04142608d1e8167127c0968001020a130408a808d060a0e0c0199075112e0dc417486bb0bce11d460f8d910f621d6c8c78793088210f495e94c701660ca41088213003614142088143035904160998105042a39aa099c001020a04cc735815b23a21f944408049191212fc63886bb1fce148c66d82a91ba2325c2c181470d41056e9128d9282670414099849f025a000419b8001060a1314024847b011a078c3ea90750e7a0b4c61241338002041424f812d060a106c1c24105820a097c082808d0faa3be48e881050266000424f812d212602343ea8ef924aa3c1c3ec87f10fba207c18280fd167a056c24a91510f0615c465d8ceb04320b941a282930ffe08ba0add093011a1f5477c925503621f743df80490a4611ec68282190cda4b943da884f076e056c05b85bb02f2330a099c1050266097e2629266826700040828cf1011a127c84991f9025904160828133042b081435d808d008613142918a3a826704140008133042a138c31385190932005424a86dd03ee0c1407e8b3d1a0e451429c82f30d0603dc3874215800207dc271830501fa148c23d8b3b167a341459b8d07011a1b4429c87dd0faa234440f87bf043219b4972884f187a1d642dd85bd198638a40ea81d31db21f1c5ce86050c6e087c119868907b61c8ca2c4133820a04cc8b78cb2826700040828215060a148c23d8ba1196636ec5d282a9011a1f743ea87d911a2207c3df91830c0a0864336927b250a4b94119884f0d12097c1cb87590e460f6c1ca804b0265085624f8215025909ee23a9160842b424c18280fd06b90136368804c820b00040828523042a131495642159b62369a082c001093e04b4082849f025a) (q (ReplayFast.packedGroup 6 0x48bf8eb50a3200e43138499097e4612067c0010046033c2428e78819f008c000808d0fba207c63e8c790d8a19cc11484ef0ab102e613f8449061d008e00080231d6a1b14339868f1332069406780891341008e0008e95019e008c025d1791b69008e06780011bda3a5433f802319fe010c261917f011a1fb48d893170faa09f42ba887d0dd1008e06780011bda31f463c80231c36060c04587d51dee060490e8e528047033c0008e95011231e463e8ded01aa394c06b8e791fae1f743df881f09de1f640278539010a31dc63d86c50ce619fc10c811105b21acc93880b50046190422185c50c0a488c082839303ae4de4119804b0d061a1c05c857501b61a5c52f88a10eed044663c8c7d01ae39e410c804f0a721b1433982b1076e041479d80c789de0bdc17a922305b6031a082cc7d18f213f42e485c71f1e28ba06fd04f2901035e36286730c520a8c0168a67009e13bca978022818f53e40638178804714e498890c703a6075401140d190fa22e45f840cf8002033c74a8ded1ad24e7473c80d719fe03445d78eb481a300049ce8e7901ae034467f40d7800200a406b8e1b017606cc0bd818526b63aa206bc02900024e7473c8c7d18f201243628673140e035c7298ea9239606ec223818b068a1f8c3f388b110c2204c2f383ed03e61db408e84ef0e0640ec98c85b90c361e2c11640d381a601aa068c4c32881033e362867300023a546f68d691b6a4e7473c916b1d6a00cc67f84c31e420a043e5881910ea468428e869f059608645ad8ea880670ffc0e18029074a14740198682818306848dc40ad8b9618042b68026812f24544a1830d125502065a886b280df00dc07d9307012d00ce29c8085009e4b7c800802923820bd40b681a9039e1804013856d019d000604080c1011a1aec00080330c5e01bc02184c50a4602b2060c081040a01ba056c7d50fb221f43e6865f271101be03780ad1a0d01be000806f22e600ca037c06f0fba23442918001010202b406087d7112e034425f80330c5e19e47728b3919ca2cf435e93052286327c2f3876d02a5034601981c5015a01bc83a8897262a030435e8ce481830004056803313323412037c08d010100ce019806f098a499c040406f80660284056808119e2347404080ad22f23392019c03300de369c0608c57060a106c20640c180de020406084c50a76148c2308fba81830304037c033060a020400082290982079c0998033010202b4659927f000202b4260808103ce34141b893c904ad00ce05680810a46127c082803300de05ec6d38ea106be063c0c681871f76378c0968e130bce3aec06281cb21da050ca4f82cf0ed205c2037c033015a02040ab80d101021314021808b0fb21f3403782790a461f5443e93890c6e00cc0008eb90dc23aea068c033018302b467840338102148c2608033018216ac4c88d9a818300cc04080010452037c0994033806602042608105015a148c29d80c10cfe16ac1f140c1810202b435684c10002148c29d81111976023498b8be31f761f5443e81588067020426080ad0a4614ec53086bb006619fc2d580d107c500ce0198081011641d444b83710faa21f453084c1293204140568001045214ec05180c102b3004401b86bb0ae232cc6758d070ce6299c29c88e10ce62cf42608523093e17a40969297058a425435984b1198504460208cb48067020426085230a7600cc33f8214806702040458105000208a429d80a301820044040808b0faa21f453086bb09823e7ca4c87250ae202b400082290066148c24f8ce5197632cc59e8ceb1a0e19cc53388e102224a5c966858b1469044609681af088e26c44dc89bb20264d42082c0ad01020414088815783fa3a22088c22b020b000429d850d0145037e040800104520b72060c2dd020902b600081112602030424f81590222020406f80c12642000401981e1015a020406f80c1264207dc6d391f9011d044600080c102220a6c8a341118182127c0ac8081022208440ab411182ae044404080df01824c846ed91f91ffd055e00080c10536451c06081f70102037c9908da682230004060829b0572055c060849f02b2020406f80c1264206b40c48bb502220004182833f053600b43368de50da20a3c04085231dad044600080c105720a6c0ab80c1093e04440ac41ad8182127c0d6815882af139c3178156835b06b400080c10572020414d808f07621f520d6c00101820ae414d80df005a0204088862f04a6085c5f9808e8223030404080df264207dc6ba8fd70fba1efc04080df01824c840fb8b9b000213bc6d586d5060a0cfc14d802d057211ac84e82d905da0bc492382172446500498440ff86b2067c98540c18002124c06040ad831a05ec0a380ff1d42051c2fc80ac81ff13942c18fef03c63f3412380f081830004040849f022209840608c2b09ce0a8c3178f7d035a060c0c7818901fd06b60608dd681ff3a1409682a3029a03fc0789484818309840bd81110102000424f84e70c5e409427e80c10306063c0c4808d025a1f540d68ef90546053489780f1111241540b9817703620fdc92a8da08183030400081111aee013c2ea426184c20444000862f09ce0204291808f0faa21f4151814d225e43cc01e91ce84c30444000862f0546020424f812d011e41d444b949d0d764eaa12fc14d0b6d044612f8e890222) (ReplayFast.packedGroup 6 0xcc09f80d50066131c08880cf1b3603e48c2413fa8ba2d846d34111a5823172082d193059103e601e923a81b74c445b640d58066008c65280cf1a1e00fc86686c516c20b646ad9339098e1f8c3f288750f9a123c3f5930e819f517401940c78a6a19cc36593110cfe0044061d0cf0c7e135c061404ba476017402540c385e24c34025ced9067900ce011801f006604fc67c80c31d220a0404687dd0faa1f6483a881f10ee225c0638eb1098e12344518f830ae20474001803d045e0d0406d8de901f2083c0bd85391e76067c0c882d90095031e09f801f0066008c67c80c31d222d3429c8085011a41d444b87d90fe21f7440f8281018e17a409686c722a212544aa8de90ae2033c75240c78a4a146433f80110ce63eec2a284bf0d761a3c31381650929030e06184c70d9619fc00886730a4a3eec2f481050259030e75886cb169a19fc0088673020a069409682c11156035470b40338cfe0044011801f0ce600cc6b1808d0faa1f6477c8ef70f9a33e46d78c6b0a4e2eac0a084bf098e06c43628eb10d1e47d40888de9234e385a019c023003e358c019801f018633e462e8e908187149400f867319f236bc7488e171d6200fc0e08f9b030e0c6c75240338066007c748801f18ba33e2056c27900d500ce00f8e91003e19fc008867318d63ac489b82c101a9008e913814b244e007c739867f0022030c01192df05ea00cc29c924d00520ffc28e804f010a19cc3629311015a154a025cea50ff6385a011d2270186008c096813f018e007c04687d51dee385c90e804b1bd1008e06380c30a72007c339900303620564362802312de385a0acc01f018619fc0088b750301031e91380c3027e02343ee87bf003e07dc33f8011009e2d3410c815925c20b6460780c682b313f42e485c71ec63e3c12140c3a44e030a0aac527037617a42f0415380aa301a061c0c30297007c75f40c3803e36bc00f8e73029625440ac801f0186052c97a812d02a63a94803815482a73a9409681550316054c6f4821905be1f8c2168831181d05562f481bb205a05544074159803e052c97a8e9082af3be416f93228297052c00f8e728297007c6d780c30296007c09f812d011a1f540aacef902a73a4416f816a8297052c16082a90d8a11ac3c08c970de6224a0a5c0c3027e02343ee881f0d8a0aa4096801f293a1814752937913a2480c6f4413f803e358a061c0c3027340bc090c14b1411044e6d18e871d3e105470740c3a44e007c75f801f1ce6007c8b786c512aa358c758867f002236bc7528c6b011a1f643f887dd103e1f540a684ef0d8a2aec87981210ae20dec08981d70c0a527413c80cf1bd200ac06191ab0ff2385a067c345031e033a099c2f108ba0ca207bc6850721039616c86b881af13e4282914b0d35033e50f80e4811f158c2c440238056021429c804f20064c4432b829520dd007e00f8023060a106c047851501ad007e0478951011e008c18c800101ee3ad4047801f11e6000406784c301a3394c1fe8dec819f008c04792f5019d007e0008ea9011e147401182c3229a181497a80d10fc6201443a848f093e130c00f8c0b198103de0008ea9011e147401192f523723d2c0c980cf1bda0f3470d40cf800233fa047c0011ad2023c07b808f0142008c16081a50002033c01182a92326008c36582c10abd03de01182c1034a03dc0ee813881ef008c000813281a3026c92a40cf81a23ad2047c08f019d035633986cb0d1e189c27180f7022207240e687c6819f00046b4408f819e008c182841b0d96035404780f78ce61a3c313851923e2125427181af0932004c00a914b01ee17249899142811f000475480d529b2023c01180910faa21f409981398046000475a8cff1b6a14a402184c3230e267a099c1f71b690356047800100460c1420d86cb0ce604146da408f80023aa4067808f29b2012404887d51df24992047c0011d520354047818f22a237b2047c08f0ce6008c365868f060a106c3ea8ef924aa3c1c0d882d907e204463138519092a138c24c8013002a03dc39591430ec23c2206ac02300023ad484980a101a3545408a40cf8002386c06781ab000235a40008ea9210a008c36591ed01a20bcc29c92711dce0352067c023060a106c3658673020a00046b480011d52033c06b41058a724c448c740d7800236d206ac3bb136d03466c393271815033e0c391ec81871b144aa80c5028e00ac0c884ef23560ddc09c40ad8d8a19cc28880ad0ebe1d940aa869a813706ec52d404b843208a40158085009e1b143398539262213bc81388db04f23bbc302804b0d6649c405a92290886026a025c04f11b600ac04286572436030c24540238046000474a804b1ad24e7473c80cf1b6a034467f804900022ebc77f8f211d690346000851d10a2394c0678db5009214ac9ce8e79198a3aa447782df04321f8c4028831027e0ac470d83b70859033e0008cc51d5214e42c78e53088e033c67f80d122d63ad2068c001273a39e41408043088e1b1433984c31e421f443e4884510fa0c3c16c91670d65033e662858f0a723aa428e8c7d18f20ffc96f924d1766386c7a782f5071e154a025c0011d2a012c0008e950046021429c80cf19fe000463e8c790d8a19cc33f80d51cf219e406b8eb5098602343f691b1262e1f5413e872501a1035e28c868f22c6193494f40d58086))))) (q (q (q (ReplayFast.packedGroup 6 0xa74a5c82bd0dea3e1401b851f06aa394433c867f003e05640fe87790f4a1c4c8f1857d0b2a16ca0d2c38d037d067e4cc8022802f008c285801680c301846a940979c2e40246d740619a1a07746a54017842a008c9ce820f003e056433c86290d8a19fc0fe8ea501921df43bc801700c20a440df80970f1e1e5c12c81a5047e08dc120820d0212067c342821302d9069695480cf034a246411c8245081e1a1410994be812f1b141078023052206fc10a939d003e056433c867f03fa025c11f820d033e0fd40b6409780460a4410a939d041e18a436283f5012d06fe1c482f907e1067e38980cd0c1a49cc784416da0d606ac9b34097a55223140d292711f2652fa030c01f02b20854011939d041e005c06487790efa3a9433c86290d8a19fc0fe86732972199432e87130c82018434c816d0f1e1e5c29f86a9012e067c04391910a21067e83581ab089627040df8e8e812f078494b818f0a2224f44958097128e25fc229416d8f620fd42d385a102da46442b7416da0d607640d589c9137e17744d6406193c227d44ff830d1d21005e06482150046007c0ac86790c521b1433f81fd002e0a443bc86731116405c0b283cf070e0e2408f8509118a0334030860c802f03243bc877d042a008c33c86290d8a19fc00f815903fa52e4332865d0e2619040b683f9019a3e44339888b02ca0e1c00b88c482db19cc080901702ca1ec428285a7255d032600f815900464e7410782151d4a19e431486c50cfe07f433993850d3613e427e93110f561ecc3c7878b202e05b411f86650cba169c2d086410be2067c064856f0e2503261ad8357035e0e440648176833f06ac0cf4223a0d607640d584b2802f018400b4215804618a4054420f80460af436290f6840b3afc5298eb0806700cc75441fd8022317a0f1c12d1c95046e2ca811a80b3016491141dd882a349203ec02d261201f41d4905283af1d043b287130ad215942da41d38ad6072a0e7c7912285072e08c859a82b3008c33985350d8a18fc78881cb02b20ce41c082550b61056636285350ce618fc78886eb262218a486682230f2e1e6429f8159054209642cc899483971b1433980230c521bd429a863f28ba02041488d4882e328b40b841c980aa13647b341c580aa061c26c81ac81ef0d4411e824d01ed070e29a864705fe06b20dfc5e91c7106ce0d383f31e1106b68eb9253072106a64da89c5132e26f44df839b025d06964d889f307aa27d20cfd079136e112c4dc89c707ae3a12076d079136a271c4d789b7072e1c8c1a783db0ea603b20c0c10126ba05e40b28767086206020c7c5690aca16ca0c3c7451f79047e08f91710f5506062a686b482e309cc17c86b482db28dc0df83d707c2284a0acc7b30f1645c20a5c443087e1ad209fc72b1ed5035636582f10f1e49c2063c5e9199d00ce2f48e3e8047008c0a580330a6a18fc36286731e224c4406386c50a6a19cc31f8f1101aa0e042d840c7860a106c02540238046007c0638e7281ab035409f816c81ab020c28e90b500b603540ac4023806625440638023003e33e40b880c70066007c0c08e911b5e061c75891c3097e51020c3c4c72881060600f80c702e200cc28e82c3229a18146d783191d62131c467848e82e305c48b5803282e305c400f80c70cfe004401985150a3a3a447528e1704da04b42c782b31bd105c600f80c7004633e40638033101a0f7c28e86830b8e172400f867f0022145429c86730d8a4c447c787031d4a3a4414084471d62131ca2d889d108a1df41878227232105b6041851d216a14d433990cd0d8a05b209fc0830a3a42d42e385c90a6a19cc36293111f1e04fa0b2d01721160f2a088c6c70f510356041851d216a171c2e48c6f0ce61b147c792a90e06020c28e90b501aa1b1c339811081f3017c0404065903e1fc403240c78d8a059407c80c70066020c28e90b50a6a19cc866816d8c7e0564138808082d713349b141658066020c28e90b501f2016c0acc5350c7e1bac25e8765109103e636285350ce64c4401980830a3a42d42e385c90cfe004407c8f8f0d3d03e601980830cfe00440ac80f9006614d433993110106147485a80c70cfe004409fc703027e1df48c8413f8a6a19143018225010103e601980830a3a42d433f80110ce6035407c81118d2a1df429a9311232219143018015013103e601980830ce619fc00881590e0503560b68f34806703540198e7881b7086416f915681ab0354019814a81ab517436285350ce618fc78890cd022203540198b770d8a14d433980da81ab517406a8033004603e436285350ce618fc78890cd02230be402f923a81f3433416c8b6101f212fc0888cef11ba369207cc30508361b1429a86730c7e3c4498891c5261a475c76c881081ab00cc36285350ce618fc86682d90046517406a808d0faa3be409f80f9050233fa0acc5350ce61b1498886250c361a5c8c890b4827f338c8ac8d9881f30b34040826713c103560198ea90d8a14d431f86eb219a008c80b80d509ae198a06ac2a7062e0c7429980cf93e227cc1e989f48067008c0198cdb0066007c7398d45019e03e46c940cf8066007ca2e8e728067008c01980d5019e14d4866863f05b2149409f84bf275e12e4659803d2326029209fcb6119e218fc3628b65236104469608114819f035401980cf01f3433416c8104819f) (ReplayFast.packedGroup 6 0x447c32d82790c6e35a475f808d0a52010c3ea87d910fa1f34256841300d5053e1bd814f1479043603c810c82df162c2cd84ad06f60e2c31b82ad0cc504c64d28db4822f450c893410d9cf235a475f8cff1bda0a04046847b00861f643e680d2819f01e4067862f25e635a475f8e5319fe37b40468043024a1f642f9911e819f01e42718d691d7e394c73c8cff011a010c14087dd0faa1f6440f8ef90f9a47bc0358db5023a04940428ded00724bcc2c186050b6a08d4010906480f301e40ac80ce80ff139c8658083005e28242bd814d003a01fa067c0cf00f1042e3f788190411033e5e78c7918fa39e475f80cf01bf05bc6da40cf8a3600bc90b84e72196013c81b8b23052e488c2d48095035501e608b80790193489c76640799ad206a401784e700f205440648ecd019e2d5403d8c7921460b444f082a5061a10cc4fa40cf827a05342738297019e16a42cf8c7901be0e243a081df1271037e2cf85a9027a00bc8278b9501be13e4788814b0c76073c49c40df8b3e16a401792170f2206ac0858938819f00bc7e684970c9e13e4040c4ff0101032609e8151005e139c0428405009e033c5aa8ecd2436431c06f8539172a1ad4064921681bf13e427f86b30296190406f40cf805e139c13c80cf204a1814766810d1f8a304a067c4f909fe10849888c8680ff072c8794079805e139c03c807f00a204c481293a725e613e427f82851d9a4c4463c901b1e2218ec98884e7005e01e402880632036450c0a58a2d11be0b44067413189ce071403f864f03a615ec2c1828518fa3b3463c84e700fe0aac017807900a2014c00c905100c6406c857878d0d620b447c684df019f10e44cd89cd13ea033c09841d389ce00bc03c80510032414424b85b509f213fc3a281cb0e22406c7888ecc838b013c591412b8be22aec01781c9052e01543a2859701be3fa47e381ab242e3d3427c812a835f3fa40d541a989ce018c2448a4113fe295c2658885035106ae3c687b083531a8c3a5874724861c5c5288393143209dc52c40218042074a0cfc4d7033d069626d8bdc833f18fc19e865b04f218140df417188da05c20acc51b02b1065626b813b0b2e43ca0c7c03f0cf5061e18f84cf0c8e0cf41568375023505d631f84d70c1e0cf20b8cff71f8d05b601488e682cb020c28d8537099e432c46a805b097218f49b181dd0b3e18ac326859d0f521d8c0eb851082b3409464a944a8257135c17f89ed2796164c321863d1fee1ecc22d84670389046e2718871222218fc29a800f0e8a164c32d8b95184642ba089c4cf0a8d044656092568203191c04040bf8cea19dc05f40d79cee3a9c1a28dea81ab04248a940cd898e52a2065cc6f18e903263b2851081530d9c79a408f898e3eea032c3450b8209941dd8185208a202c032880680df16e4047825e80c3135c0c381ac8067164c25a4023832a05d200fc4f90a0d005e00b81590cfe007c0fe86c50ce614e49888023051a19e43148033145a02a4037877d0ef21e94389806108ee404c1d783a904a21a640c7868280df008c0ac801f002e0a349ce862901521b143398539006628b49c2806108ee404c4e989bb26ba04049a480c900de0442064c1e3045216842d38c27035e13744e289b5035204ac4cb40618ce61b140ac867f003e07f400b853900664c442398bfc8067056433f801f03fa03243be86c50ce6005c29c9311004619e43bc87130c5202a40b288e1051a299c9ce80610f2e00cc34c86830b8e063c94b91e3243e05b475240338f2e032c0f189fb13ea00cc2238e908197299c06682a104b23f5402b80cb252e046a066c53920aa01be29f8f3a80c3056433f801f03fa03243be86c50ce6005c29c9311004619e43bc87130c5202a4470828d273a018434c86830b8e15b43d8806f0be206ac83c844b1d2101be042825900ae1832030c023002e18a405486c50a7219cc064877902ca28044fa8a0513e627f41d08719084a1d545854017833e008c31486c5090e0354011939d0c521b1400b806f0152056400f8673077e1e640b8867f03fa06943be86790ef21c4c06687a501ae0a44102806081af19cc01186290d8a005c06a806f01520efc3cc817102b219fc00f81fd034a1df433c87790e2603343d2939d0cba4d2432084bf00c1033628280cd02f2044c06b40619d4a01842b881d9044507fe2638f1882571c7409541d38026074a09fc741027d07763a2822c837f131c3e2410987020422085c2030215060639f888c825f0c1c4b9412b825626ca08cc02d049d043e1cc812e82130e2c08740ed87465092037c0170ce6035401186c5270a18a434d84f902e2007c0ac867f03fa28b4988879f0a0201bc14882370482096404081190212194c2db406f80464e7406a801f02b219fc0fe86c50c52005c2a793850ce61a6c27e84f902e2405c28086650cba12fc32081bf0dfe01bc2b8857d00c23dec0c081130acd01be0118629002e1b142a78673270a1a6c27c81710cba19049ce9017262228b427e801f02b219fc0fe822903b2419c4dd9013030252fc03786ef26a203b20eccfe90276165496641bf82e219743208665097e1e2c80b9311145a19e4389835b037e15c4134810100c206040bb811383fe419a030c113262e01820dfc735049208ec4dd847f03964b3206ac017004618a415e91e101aa008c12a86290d8a)) (q (ReplayFast.packedGroup 6 0x263475040df8d7a14945c3803f04ea12fc69f867a819b1af473580cd08760a0467840dd85b24b4c51340cd800240bc75840c982da489c6d540c780421af402080c9019a000406e80c7196636bc2638fe0818f1af406f84d71482131c0638fac81bf000472685e9027d037600080dd1b5e489c6de40dd85463eb42f4812d067a396a066c0c90082008435e852517a2000406f8cb31b5e033426384f10c0a150c2b888990f9a037206fc00117122ce467c80df1a0d03762f884d717bd032602080210d7a14940648001021a267442d80dd196633e425f8ccf18e2341c01e91c4821b336c5c48d9281bb000435e899d10b62ce459e8cb319f212fc68385f1032a471488886470c7e0cf47f4803d0b26196c13c87b327d61ca416c9031219d0326020802100ce000409c80c91ce603469138e808193018c35e85250c220324913812b260a225c44a8dbd1cb6323c7da881910ea3be44478c710376233434592572646000c27a866b0cd21c8417181550bc64c940fd81808193184400086bd1c9a36bc2f493ab18e206ec4668897112a227c00184f51f6a206443a888f102a08c411981550d16495c13f810f01ba07d2010c00500423ad2039c5b900e616da010c0c900ce010467f8db5007e14b40108e5324ca1f943e691071e4e16eca7883b7085e37b40688125098601ac75f8279067a3b32010c005019201046da852d19fe00fc63c80670106043447b91071e4e1f8c3f285bb29e20edc43a87cd032605dc01080df1d99008675f802109864db4246811d1ce9043667f8c7918fa39e4766925b1a663afc25f863f0a6a4714323930d0066006c0078fe90be20fd47e381ab067a1e2c3c78729055a4a5c3c2912703424ba451540df8c7e14d433c84d7032a0cf401986470cb60a84316810c8193001475a80c9008211e40338c7b18ee36d475f852d0092048472992650fc61fa43f287e71f6a21d4440881301be39e40d782a3293a325c3028637095a163433680d9043e1a24a2c8721092106be6da82a309de52740d786050ae212420d7c1bb088e06bc6f6818b116248140f941af828e29a42dc8e1b0bce54c20acc7b3086e1ea2085c5f1029a13bc55d931920a201ce2b181ca80cf0014085806702ea0564033810b0002358c35e852500e633e20acc067021600140ac817580023ac20acc0670216071435e852500020234498948d0fb217a425f8877025a0534893857124ae071c739410b821605649138d7082b3056408580670d7a1494498948d0bd212fc5ee8175035b489c72d4175811a1f6443b9227022304447404159800a356c08580670d7a1494002947d291a118425f81590a6e520c8018efd1bc606c447c8e1282b326946d3410b80ce1af42928005021605640ba85ff019a32920bac6bd0a4a023403989ff291a1f740e682d7097e234423681ae82b300146ad800500ce042c0ac86bd0a4a24c44ff846105ae369c236808d19ce1f7425f88d1035d05666ad805b0a6e1af47358cf105023ce416c8f3a8217019c085804102b232945c48d0e82b31af4292807313fe05d4683410b80ce001435e89ff02ea3aea03cd45d1d75019e085800500823ad2002c067000a01e4098c0011d89040631f810080ff489c7684067800a30c408d8ed0800b04c4033800500f2146c81286050a4a01fc9c9812c827f00047d68dae826300140ac8066825717a472d406780f20014033945300021af467c8e7309c60a040d688d480cf04c4095800500f2133c46a86050a361af429281871e26232c4688ef9113a150c09f8d0700ce0a044778d92827f16bc6de413182ca0012095d135000b01e40958005038904ae09580790d7a1494002812d0bd251f2002c005019f01542689129019e32542cf813f292904ae03c8005025604c40e2c0011ac504fe27c84b6826304ac6a880010a4a26946d7412b805e1af45f08131221604aa002c079027e07140008d63000a046c6b841c580f204fc29281c50439073629280c728f907160028525126217a408d8e5a835b18144694171986e0cc209fc07902e204fc0008d6300021af404687dd1ce633e442293fb088a3f1c3b681ac82e301e409f84cd0be207340e284cd0be211b46c88fc703561dec30e8b7d02e2450c7ab41cd8be21af404687dd11a206bc23681c585ae353a0d7c5f11f8e427c0d5c6650cb63c6c31f915e827f06ac417857b223e09e400081af1ac6000435e808d0fba211418a844518ce3f1c1fa901d027d06be000846d1f8e1db46b181ad8d7a25620d5c5f1099a18bc18f88fb105e065427c84ff0b0215ec88f865b0c3e0a84148863f021a0dfc385915f0f2611b496887a8825705342f8812b263101e603c8eca821736d4296810a83534d8c9cf85931fed05be73c83451bd9008e0e683c5004504c61688976821704c46b44095812a081a067d44b09f200bc26889a3093501e603c80cf0216146c0c38ecc82cb00d418081648217033ca298079019e138c04988d50c0a1874865857b021633fc73c8ebf18fa31e46f682810a52010c0b88ea9068a08d440b881f10fa1f440b783bd00d5042e67f84e30126432c2b888d50a3600d43028e791d7e31f463c8e531bda3b3414080431006049470d806b1a2e1f2c1e3810b1d5104362f882ff0e2606bc0d640cf819e31e408d8ecc819f033c47d80cf00f2043467f862f09c6) (q (ReplayFast.packedGroup 6 0x4862077c527098e184441b809f10e621dc77c889903d1037e29384c710ee21d444c901101bd02ae6de8013098e00fc04780ab01dd045e6448e2e821f322472c40ef9912396a055c0ab007e131c23c8ed10a3a0b0c8dc86dd119e064c24786050d3e199c9378e22815f49bc70240ab898e02ac05484d71d020aec14e88cf214102ae2638489045220dc6de88cf057e1afa047c013011e02ac00084c70a76005c08a9345015b4f4c76240ab811e106c07581c4811f02b40558013083635c476880011d8e14940008b4d09ae4d8c2c9859716a618f4321853700b602bc7a2808f1f1e06042f3878d01dd038610c9155011902be36e8f450f8e02bc2218180815b004c26381151ae102ae00993451ae1008e1f282328027004c0bb8e9b0027004c67880130046000467c40238836004c09f8d068027004c01180ab02ea106c056810b05e61b441f8833a815b49640008de9000200fc056812d024a038470b88e31d4a062c38040ad8346100c70b83cd1d4902ae20d80eb0045026605587e2805f00d428d8535099a02b446a82ff0255008e0548023002600bc75d4023804602a2035c0011b45008e0098ebb1b7a133446a86050a3600d424b802300d6238c72d8ead0132514c7404099a45a37d40c5809880d7008c28d922d1cb637d40708e228047146c91681a321ea05ec6fa87fd1c45004e0098001021e008ca2e8eb08047004c08780010a76005c7e98ec50836004c011810f1fa6045c026812d0bd20bcc00081991bd204947eb89e30fb206c43e68ee3007a01aa0ccc4e30da217a4292800118ca31a45a682f30a7200e42c180c523e24bcc5ca920f09fa18147fd91e51ce619043c3808d0fba1f54468881f111e237c47090af23c615542b78fef01f6162c2ca8199068217942ef83911d4a08cc11a81bd037213d42df839304ba086c42a86890ede1bda08bc001009a04b44558e16821f004c20d810f000203ac758410f8046004c20d8117000204fc6d78c150259008e0098023083600046ab8b7116d9008e20d813f0389007e23a86e500b6531c8af40139d7602a4009841b003e008a077c6df2681008e637853700b6133c9b18ed10046165c8584023854e2ec200fcd7122e63a0404687dd0f7e1e8c93d40138152106c00f841b1b7a008c6b8808d0faa3be48f790c51cb6004c71140bf83d6396a011c67f099a35c46de808d007e1f543ec8ef90f9a47bc0118e5a816b1d14087401f803e3b4435d80798c4e513426685190c32196c3a1863d2285007e00f8e3d0a4a35bc03c801301dd007e7688d71016a35c4292947d0bce1b7400f8627289a133423a87791b2246748a1401f8c4e1334347801f05fe02fa077cdbb1c423b748628df31df22254077854480f336ec03c8e58833f026c29040b5a3e602d436f83ac832b0bec21981878882060636c811e82f31b340c341778a7605ce00b80dc82031b34080415d8a7604ee35d810c8257188c319824a81df179c09540098012481a05ac4dd23e62eea056c4cd01dd004e37284690be22e3c13d8d91002502662b881250fe900be26783d900b6021428d8035292e432c04c9229005e3cd2035c06b04f21b4429c82f307e202d40078b950d6618ec00d84e311be32ac8a18d17103a0bcc1f88539016a006c007849709362e5427e862b0c3a3fec0bc8dad02e606cc327834a80271dec0094023971e1b9423a83f50eb63d343c291270c56047405691828027008ca4284fd0025045e2f886d508ea364427183f50f1e1e2c08b861d066a04ec94b8ed90c822e7208bc6d508ea0fd43c5878f09c617c46c887c70cb604ec31d81168027004c90b414d8572350209fc535099a0bfc368863f02ba3c4402541399b16005c6c6412396da04b2075c53509ae025617f8e2c80ef0a74368833c809f013c091809500ed0376366810c80df43447d2402f81d6009a00cc021005e0064272806f0392194432a8ff509f242fa037c06f027e02a2037c13f1d990086037802101b901be01080190d9a3a5a016d52725cd008609c802100321bf4016814d000201bc758414d80321cec016c02d1d7600840168da70a4e356c00b89a51d7100b6010802d022335c400092271ac500b600c86d9029a00840008111005a0a8c0e48ec6829b00840008017244e36bc12d8ec48223023476887d910ee0442010c13900421b6400c40219d6a04fc6b6813f029a008402a912f02ed008609f85f1004205de6fe8ece827f1b3400c41358a461304a439470821700046d740a980023b1a00cc10d22de0062037cc6f0151006600c84d900aa043400b900b00dd00660868017003201be2f8814d09de449c03786fb0e56056434840198056042c00c9088823730b461482e71b35038e00380e2821b046c0028135021a031a090c05b24760e9a086c41b021a04846728e891b36067c74d4135800a037408d412b899a050c2c185b882430104744411b800a3a52087c7430975043608d8e9a81bf131ca3240dd818e03369138e9a818f000474840a3825a063474f4079807e31c2033d0d7186e04d40ef4021854600b40a6912f09de3d6400e8072800b00140108eb9004200140518ecb00023b140338d05033e3b42033c00100fe3b12010c00500ce008406380cd08c23eb46d3800100f23ac2066c6bd00023ac406e80cd205e33c406f8da7101a3cd470985d90792) (ReplayFast.packedGroup 6 0x384172807880d7001406d806b018e489c0b68dbc818f01ac002853b015627ac085406b800a14ec0358019018e257c00281ad0259031e0358005019a01ac063407b802a001473392271cdd01ae06d806b17da001415d85a480d701ec00281f701b600a4213806b015204b406f8daf000a17a415480cf000a018c0ad40df81b601ec0028029084e07dc035806302b636bc00281f7098210246d0406b800a00a421381f7002a01aa03dc00501b600a42138305067e0aa4054812d0bd200042778bd7027a054403d811d007a014c35b8c7102f61aec8e084f909fe498c763404180820cb206dc111000903062e080c081a744c415d8118819f0afc09a86bb1a2902fe0008e72815700540ba40a9a1260012052c01500023a7a03ac005002a14ec8498020802b14ec03a8173002901e610c8fc525ca08cc1cb924118b1004e001801280eb0014197801500bb139415486d128f62f5c5aa8bc6802b0054054404188c6361200fc8950376055a00ac0cf0009004e0978eee800b01046838041002a35c400f8013000a0c1433f853b01ba01d402e801f0026001435e80790a4a138ca2988d50c0a0fbc00f80130002001435e818f1b1d01e628d801f00260c140bc805d099e149446a8605003e004c00286bd031e36f202ec01f00020174758945d00ea017606d805c802b005402ec0011d8e010600f80130082001200ac005003e004c04687dd108a01e435e84cf014a0054317831f241e13e427f82ff0c3e02ac438863f00ba196c33086fd04f209648a183110f220392055c25b1b790056020808d0fb21f343ea8ef90fba211435e85251d0224c49fd85251b7a050405f828127f6111400a40a580f2133c00f8013060a3f4c2a34079800a007c009853b060a19fc06e8075803e3aea020c67f060a03ba00ac527007e05044338966800b00040028ec50a76005c0008ec7000b00540028d04802b00440028041003e33c2002c079000a146c00f8013060a05e400a8ed0800b007c00980ab002a01e40028dbb04520c14267831f0c5e13e427f8101060a0bf416f8a0f0c2e22442408a10800b005400f8013060a02ac03c82d1123601d400282df007e149c05282750fc60a0483a808d1a8d01d66888d95011a0a047e287d90c0a1f349798d791b7e21c401e80d2802b01e42668519002201d4313944d001e00542c0857b016a393c0b440db899e23541ec864b02c902ae03c805b10e2007c0098079060a044a03cc01f1d7202ac7a1801f002601e406d8d5d1b520b7c08240db803e004c03c853b002e0c141778dab020a357a055c01f002601e405580db1cda36a416f8281007e001413a40db803e39ac00f801305020c1429d801705de14746d58527007e4ce410c867d27da1f8c35d8819106208c411791150562181433383d30d3e0b2c75140ab8a76036c00b8d5d1cda02ac6d440db9cde36ac6af80ab81b6023203cc01f00f2007c29d80171d7501e6a2e8ebc80831b6403c401f803e037c29d80ab060a0374683401f803e010401f852701be131c00293f08083007c06f853b060a010406e8dbc81df14ec06e4005860a14ec35d800481bf14ec00b8d07021e037c077801f098e14ec00b8dbd1ae23d0ca208e8081df03bc087c0010a76040e00b8ec681df007c06f84c70a76005c04687d50fb23be43e68dbd19ce082c16440df803e0c1429d8017161d035636890d2818751ac3089378815702ac00f841b00024aaa060c1c1224902be0ae85e912cd02ae672801f803e14946168c290026131c29d80af00823a646cd815d0156150a057c01f0a7602b600b8e9a8157040c08d40978e861be438286350cb9023e0c68ddc803f025c29d8001003e023c00b80ac811f007c04780970156004a030c8c700c23cd2055c001098e02ac0578ec5025a147416192330bd207fca2d809d001e00c4302889f02f637a440a812523c2515c0fa40af8156131c79a81b11da2396c28e82c3246617a4a2d809d0062227c0bd8df5102a3c2a030c1db06f60182055c60b0156030476840ab901a11e47688e231d023ab42c780651be9027e36e945e803f023c04b80130836007c9e990c90002131c23c809f0cda07440ea812d1c2e53aca2d409fa1aa015c05882f327a62d341c8850f098e39cc20486d106c23a9200fc08f0026007c04f82bf254e02bc898819b015502be26380ab03364e6474040ab9c46396c5fb8df4813f131c23c860922620aec0bd809f032e396c6fa85e9024a27dc4fd85ad1335027e292809f1c45007e20d8013011e025c00084c7169a007c15f93b90342027400784f9298e42ec06a401f8a4a203400084790c1244c40bd809f1c2e080400f409f8b824e6c7564097800202ac04780130836025c5d38b6d1b5d025e263841b007e030c057841b012e14ec00b80011d8a32345b64097898e025c04f82bb0bb2233c24786050da252dc9b589011625027e00080eb1ce5025e293803f0002131c3088837037e027ca54887310ee037c13c811d0d763be444c817b032642a40a09339269e025c0d882d90bce084c1f8846f23ae48ea057c03f098e106c05780c38186322401f811700ee04b2061c4c70a76005c01f810f01de2fec09140af806200fc000853b002e131c7a58b8d033a4ee427c84fd09fe037c0578c8d1d8a1b4406140af88f220dc73986d10c7e19b435780af202e)))) (q (q (ReplayFast.packedGroup 6 0x3cc9138d0512b633920aec5ef010103ce0799227194a04ce269855681e701dc0b9409d83260c1420d86d1057e11a4099832d013a13e427e84ff276e4c4476c401981e6006209ac1350199056e2898b2e82b314b43f0808e81770eec2e0852d017606147d7939b1016002ca5241578dfe444a07cc4d50c7e1b3c32d40818d9e2c9c27f85310c7e03e4a0a405f8d9e14c431f94150e6e017c0404155819615e466441539c6a391c5118e40828b05fc03d4141822200340858ef300fd010615c8040827314c426a8590826b102400a413182621b5c14d853109da3c14a518b5700a601440a284ff24c504c636b84ed0552403c16a91cc825f489c027412d87062cb2095d1d1009d049e8d483650e661272073c6e301cd048e2ec810a824331bc0d4411d86fa0472084c3790211047e3648016823b0dd41da40f7867203da025c6d10095046e0c8817081c70d140718232800300040b740e9800203a208cc001149d045e00094d882270004599411180023b3a087c0011669042e0008ea8820f000472b41058002328a081c0011a4d04060008c8681df000468040ed800239ea072c0011ca903860008dee81bf000474a40db800235a206cc0011d95035e0008c7881a3000467740cf80023aba066c0011d69032e0008e42819300046f040c78002313205fc001189d02e60008df0816b00046f640af800232e2056c0011b9102ae0008dd48153000475b40a780023b32052c0011ca5028e0008e10811f00046e040838002387203fc0011c3d01f60008e0280f7000470d40798002385203ac0011d8501b60008de680d7000467b4063800239c202ac0011ac1013e0008ebe808f00046314045800233fa013c001199900860008ce2803f000466c4015800239e2009c0011b9d00460008d42801b000473e400580023562001cdb5000314ec0018017001a0004065800509de07dc33f80111d8e14dc1ec93630c7a190c2c98597002641745f48651004e42ac0838186802714ec00180170026007c0008ec7001a001427793630b260f64321863d019607dc33f801103da00540d881952155005629d8003002e00140068013003e000476385250bd2022c3ed88130faa223c27793630b26162c1ec863d0cfe032c00881f90bca11143c38180802714ec0018017000a0034009816d1ae1004e009801500020114002800d03ee13bc0f0853b0006005c6b380290a3a2f245d991c1271a4e94027848301ae3a9c2238a14802b001400681f700e90036006853b0006005c6de4013801a14ec00180170cfe005400280131a2604e497a8020808b003429d8003002e00540028d5f01923aca013c0030cfe00442218435023d004e29d800503ee00640018017025a05b469d400d800a003415184fb000500360098047003e003429d8003002e001404687d50fb63be4409802702a617a40dd9323061607b40fc40278002018a006c53b000601ac23c8017191e007c0008527000a011c031805509b235c42f48e811926020c01481bb05be086405387e30fd21f9c41880d9108a22bc88a82b109ea05542f1858b085612ec3c492291216009c05b800d01720112031c53b0206000a023c53b000602b403183050026007c0008527014214ec00180170cfe001403585e91d023b1c26c81bb022a1b0415488d719564174413860503da37d47e28f9b13c6011c076406b800614ec00b806c8027004c03580758a7602b4001406d802a3aea009c013003d01ae00f80010a4e14ec0018017000a018c76385e929860aa482e81ec80c7001400192f50a76005c6b84059802e396a00fc53b0006005c03a8e5a8027007c9d54003800a004c001807e802704c4001c06b00b20adc002853b002627ac0018079244e367c00292270006018c03640798002004c002853b13d6000c6d74059800a01ac0098059025a015429d89eb000648ec6c64059802a001429d84ab0041004e02c80130d7a4bac046806a80b3001400a853b00260c1400c8e44802701ac00a80050a76004c02c81f7024200645a08e3480b3004c002805509b202d400a8003067e365c5b68daa8027000c0008015000a05f46d1400380d6149c4d2800500b2069402c806b000a000c91380af0a76001400c8e3a8007001402c805500d6000c154922700f201ec308902700fa023429387d51df206dc3ed8813191e1844002806303da06ec4e8932303f2324c009407d800a0aa403581e7097e00542f3853d1de21b94655876d0f520564361407b800a034402c4079800a01640358003244e12ac72d4003800a016402a806b0002149c00a80630552489c26d807900f602343ea90751df2225c2f485410992409c0dd91cb1956221c6f28003008e181441689e31dde049c145407b800201ea03cc005244e00540548e4880b301ac00080050a76016400c80af1c6d016603c8005067e01ac14d807d03ce12ac25f812d011a1f5483a8ef9112e023c15c81bb13a24eac991803d0d760b648978b55213a115c02c408f800212ac096808d000a1f6c40981bb0bd2274401e8707225e04740fa89e3011d01f6002829b00d6000400a8c4b01523acc3688dff05b213bc05182b9213a115c02c807c814704b42f481bb0002005400280a501463ffc3ea87db1df2204c8e581f5007a04748ec407980d602ac05f808d0c221f743df881f11a20014031866d0d12) (q (ReplayFast.packedGroup 6 0x5c06e800509c6005c06c8005060a03f409f8087003a007c027801508f6012404687dd0faa1efc77c92550362086486887b502c24b9200fc0050da218bc8ca401d81b600140d1801b800a152c052801b003a3054022401d803600740a28ef500f50076002801d227613f42c18fcd09ca051c00d803901420314270806701f605ec0f88f5d007a477a00ec0a50036007400f8c15015d007e0dd852d03123e64022401d814a006c05a8fe7009204ba00dc0050036496406d401b8036036c052801d033e1f8c402807701690076002801d053e042c00284cd219615c405a80d7024a062c01791ef0002039a00ec0a5003a001414f810b016a04ac09287e307fa1fbc40c84bf219623542b88605200a038c00a401b8036011200ec0b5009e057c03d401b82e60014197805c800b028400d8005003e0072002c0050199007e26985ef012a020200dc01f000a0074010802b004e006a015c0d1004f134c055401b982a032a002c027003a0014050805e800b009c00e8005060a0e0c36b853509a60bfca0a863f2222012c00d800f00660bc47888ffd20622c9c09c85a30cb61cc407d4027803a135c00e81730a6a0bfc182838316d90086913801d8d9a008400e4025826e05248f18b2121bd00763dd810d003e0284012801f007e007c0508115004e007c0508115097e00b400282a9204e00740a38f59005632ac64b81570bf618d40e585850b6900b600f80a1005a009684980cd0956009408a402d803e0014016803f81962004067402d814204540168027804e00fc26189d103c5009e013880100d500b6050829d022a12fc5aa802d0216021c33c83050836051c38380f1007a014c02886a50136045c7cd81b11e12405c4ee940e8137022404d81191f35021e050852b203100b614e830508360d6415c8e9327621814110832705e2478c0a69369005305ec2b88a30803f007c056802d010e17bc58f800527ce14c405086cf09d2047c7d38d5d194e13fc01480811ac900a62618b490f9221cc9878129091d007e056802d010e0014059809d003e4f9c5b78b710cfe2c7c0a186cf09d23214879857d0b0a376478d80bb01f21c2401440bb8b36053c9ee409d814200b4043800527ce02b400f85ef163e020405e401f810e13a401685ef0a621b3c2a484ff09fa001405980ad163e4f9c652803f16fa027400f40b3816600b400280ad010e17bc9f380ba817b32946a68d4524b6358a05dc0a10102279a059c02d000a02b4043814301fe006c2fc8b1f27ce5054997801f9a9a34a4296801e815b00b46068086813b4c4408d8f73202e09ca043c173000a00b40a180db033a02ca039c07b010e0052016c09d005a01cc6ad409d80e60332043c61107761c32039c02100e61eec0524073810e01cc00280bb015a1eec085803f23de1f8c3f2880510ea1f3404e80bd1816020a05ec03f0f76042c8f787e310ea1f943e6809d106220140dd80e9182201ea04ec30507061eec0188197018a03ac04e40bb800a4a9c056c02d02e5027680f84c3009d021e69b8073010e1eec0b9408781b61b5c182838309d203ac8f787e5110206ec2968d63098649b41e090a5274101ce010809d005a027405d8ca51a6e35bc2968073037611e469480ad1a9901ce6b78005010e051c0158d4d09d60b7c93c87e31062489c2f69249042e01ca05dc09d194a0c141c181310009027604e8172815b170433682df220a43ec3f18f3e813b01141e180048043005c2748f03002d00160028017004213a408f4021800a17b400b40058042001482080cc812f0f340854005800a008404b842901161f5477c91ef1c89025e01080cd0a623f646ad4021804237cc04b8005004200b404e80ad181a028474c815d22f23b12056c03f1fce396204ec0211add025e01080d8812b1b5c2a840298da617bc2698647252e070c239844d0f6500863dd80b5004200a425580dc8043008405a404189861022010c021005200141c180dd012a025c06d807b008202ec091409781b602f404e81350215025626180eb009d0106296807b01820052014c00500420e0c01484c3009e03ac06f402987fa0292010c30501b9007e2e09106800b0014678801f000a341200fc02112b60084002801f19f23394024852b095600a465b81bb16023e6a014c4ab00923f9c6674021804200a4016c517167d00a60028ca480430114002c0211d7200a400f8021008200b40028b1f02a5010600f8021005200b40028b1f02aa34c2016c02d1d6201245118fe71ba500b600285791ab500a600f8021012a00160b980cf005200b40648211000900b684980ca805302fc06384ef00521b44154802d1a5601040694021812e0082055c6cf270d0086010801f01de01b4055806d01c212ac40080ac815745e405540ef8042007c06e80d909560294108804e8043008404bc6cf1ea5025636b853109d63c0427f8305067e0aa45eb8151027a542493140218042037203bd21d00f5008601080db005200b6182841b0da20aa42778d2b012e3484029805117890086182841b01b622ec15d84f909fe0a6c36887af0b4a4c44020401fa44e34140109227003e01dc04a80ef19b600b467240ef8c0a03e204ad227060a04b429a801f09a60252010c0210266007a010d2271949007e03b922701de034400f80f3004204ec51940f38226043c5b6407780ee) (ReplayFast.packedGroup 5 0x48420c40138f7600bc00280cd0076000460080b7036a05fc04587db10261f5477b87dd0f7e0c1420d8583184e19b46088c4702160d6427985e70daa013c266803e800b000460080b702fe022c3ea8ef7243a06d43dd8033002600140014013800600dc00080330036022c3ea8ef70fba1efc179830508361b4414e8a671822042c1ac8e93213a181422b8018801f000c00081e703ee008404587db10261f7440f83050c223dd41198eef0e4e01a443581f2801b00a403d400b860a106c02640018f761b9400883050836036c006800111760aec2ec84f900060424a6e847514864a3414c9152800300a403d80030022036c006800b2772042c0fb8021001e01c40938015000202d44918064801f004406d80cd001a002c9dc810b01b200a45c980728017003401a800b08d20afc194832d01b209e416c801521d60332005c003001e43540888003001e43540119021021600c401a81f70042004c0058003005207dc010807d00f20104051400b8776170400582888027004c064804100d9002e336880b10121efc972800b09ed008e00192d305b23cd40d8810b006200d4014802300fa023c05180c324f5008e33683bb0b820ad44198835103620240b18167030a001c00980c91cc61844011400d80060034014853702120c1420d805b00c10036001802b060a106c0068287014d0036001802b060a106c014800d0222020c07280ed0a72432486a80b1043200f402b839129ba052c15f866702160eec9de8c0a801b00a40249021020e00340668f41057e0502006c003001a011c0fb8021009621cc41b84c300e9012e23c8ec88093000c0158305083600a40fb80210a720bcc86490d5016200f402b839105d65374221832b057e1ac4327810b0c6e194c46a80cd009214a4261938910fe21d441b80148093078c03c8ef300c5011e014807e808b000c5ca88e0807f000c17990ab0386117c741403d86f6482a019c00303ee1074010402d8f760362014c6e5005100ae00181e5020100a60018305083600ac016802f05e643241f881d5005100be3dd80a6805b000c3dd80b1014d00ae00187bb00ae435405340299e8a0352013c085000500668f1801880431eec022401f81b6060c05a401d8a5201ba001c7bb0005006e6378046800b5174036400380061eec002401981ea00a407d4011802e029a002c0a7000a006c00885ef02b5004600b80d90022006c47d800480230074008801b000a0064010801f00f500860ac80ae803f3e8c008c173000a215c09f808709c6006c00c801d003e160c049882f0206041402a932f0022431423d8098803f036c03d80b5008a00d49dc8096803b))) (q (ReplayFast.packedGroup 4 0x531c182841b00124b4c16c862108de0004044802924f61efc3ee8091003e0a9c1a9811c801b000c0138009000a0c1420d80070c4211bc02d94c70a6e042479a8c6f05321bb407b811c8013000c085800725a60b640008029190201ea003c003000a001c00493c9002900260048110800f000c0fb802100ea010c23d8009000a00a403f81110dba001c2f884751952050c05c4009801211ec0274009800a000425590210052002400680a322e601f2006c005000212ac066800511f6170400080890052007c0374009809e0024001802903ee0084021800700fd00260008005095602a447d80b8800f000401481ee800b00143dd800700b20392003c003000200a40028e010f76023433687d5188e078ca2e80a6800b1eec00687bb002200b4001802f000205fc3dd808b0faa3bdc00281b50b820024009800728ba00740314007800205fc04587d51dee1b6c6008007016e06d490e87dd103e1eec00780cd000600e42c185390f760c1420d86d123e24bcc01584ff0c0a08cc1a080fb008a0092009c003000205fc04587d51dee00bc0da8009243a17043dd945d003a01b2002c003005e00040bf808b0faa3bdc3ee87bf05e61eec182841b011200a40da921d0db60edc00280cd002619b46088c47021601b415c816b099a42ac2cb81a705d6) (q (ReplayFast.packedGroup 1 0x5c06e8005181a000c002800b00060014003805b298e31bc182841b00121884237837b00020b0404f4001801a036400a8003000a001c29b810900b6) (ReplayFast.packedGroup 0 0x7bb014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36696 : (runProg 6 (evenMask 217) (s36696,get4 s36696 0) p36696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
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
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h22 h38 h46 h47 h52 h55 h72 h85 h108 h110 h116 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36696 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z807,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),Z807,Z807⟩,⟨Z1537,(R Z6342 u55 55),Z1537,Z1537⟩,⟨(R u121 Z2532 121),(R (R Z7301 u46 46) u110 110),(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R Z193 u72 72),Z3645,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1001,(R Z5098 u22 22),Z1001,Z1001⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6620,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2754,(R (R (R Z7555 u46 46) u55 55) u110 110),Z2754,Z2754⟩⟩,⟨⟨(R u27 Z515 27),Z3876,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1199,Z5878,Z1199,Z1199⟩,⟨(R u101 Z1893 101),Z6860,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z674,Z4382,Z674,Z674⟩,⟨(R u91 Z1384 91),(R (R Z6080 u46 46) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2157 108),Z7071,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3496,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z859 65),(R (R Z4842 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1558 27),Z6454,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2574,(R (R Z7385 u46 46) u110 110),Z2574,Z2574⟩⟩,⟨⟨Z300,Z3697,Z300,Z300⟩,⟨(R u116 Z1030 116),(R Z5169 u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1773,Z6722,Z1773,Z1773⟩,⟨Z2803,(R (R Z7691 u46 46) u110 110),Z2803,Z2803⟩⟩,⟨⟨Z567,(R (R Z3998 u8 8) u72 72),Z567,Z567⟩,⟨Z1238,Z5971,Z1238,Z1238⟩,⟨Z1958,Z6917,Z1958,Z1958⟩,(R u57 Z2952 57)⟩,⟨⟨Z711,(R (R Z4739 u8 8) u72 72),Z711,Z711⟩,⟨(R u27 Z1401 27),(R (R Z6145 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2254 108),(R (R Z7122 u46 46) u110 110),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3546,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z921,(R (R Z4864 u8 8) u72 72),Z921,Z921⟩,⟨(R u91 Z1597 91),(R (R Z6511 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2627 116),Z7444,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3786,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1136,(R Z5314 u22 22),Z1136,Z1136⟩,⟨Z1819,Z6771,Z1819,Z1819⟩,⟨(R (R (R Z2881 u52 52) u55 55) u64 64),Z7773,(R (R (R Z2881 u52 52) u55 55) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4032 u8 8) u72 72),Z603,Z603⟩,⟨Z1307,Z6020,Z1307,Z1307⟩,⟨(R (R Z2033 u8 8) u38 38),Z6950,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u47 Z739 47),(R (R Z4761 u8 8) u72 72),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u21 Z1467 21),(R (R Z6211 u46 46) u110 110),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7180,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3327⟩⟩,⟨⟨⟨Z139,Z3599,Z139,Z139⟩,⟨(R u27 Z945 27),(R Z5058 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1642 128),Z6571,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R (R u116 Z2697 116) u124 124),(R (R Z7506 u46 46) u110 110),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨(R Z481 u2 2),Z3837,(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1154,(R (R Z5451 u22 22) u124 124),Z1154,Z1154⟩,⟨Z1857,Z6820,Z1857,Z1857⟩,Z2901⟩,⟨⟨(R Z640 u5 5),Z4156,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1356,Z6048,Z1356,Z1356⟩,⟨Z2086,Z7001,Z2086,Z2086⟩,(R u121 Z3138 121)⟩,⟨⟨Z777,(R (R (R Z4784 u8 8) u22 22) u72 72),Z777,Z777⟩,⟨Z1513,(R Z6286 u55 55),Z1513,Z1513⟩,⟨(R u47 Z2404 47),Z7249,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z822,(R (R Z4814 u8 8) u72 72),Z822,Z822⟩,⟨Z1542,Z6366,Z1542,Z1542⟩,⟨Z2548,(R Z7341 u55 55),Z2548,Z2548⟩⟩,⟨⟨Z247,Z3661,Z247,Z247⟩,⟨(R Z1013 u52 52),Z5107,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1712,(R (R Z6662 u46 46) u110 110),Z1712,Z1712⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7646 u46 46) u110 110),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z541 91),Z3882,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1208,Z5923,Z1208,Z1208⟩,⟨(R u101 Z1897 101),(R Z6881 u55 55),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z682,Z4472,Z682,Z682⟩,⟨(R u91 Z1389 91),(R Z6094 u55 55),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2168 u110 110),(R (R Z7076 u46 46) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R (R Z3233 u55 55) u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3512,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,(R (R (R Z4846 u8 8) u72 72) u124 124),Z883,Z883⟩,⟨(R u27 Z1565 27),(R (R Z6469 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2580 116),Z7401,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3716,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u116 Z1034 116),Z5177,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1788,(R Z6729 u55 55),Z1788,Z1788⟩,⟨Z2849,(R (R Z7706 u46 46) u110 110),Z2849,Z2849⟩⟩,⟨⟨Z579,(R (R Z4004 u8 8) u72 72),Z579,Z579⟩,⟨(R Z1251 u72 72),Z5983,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z6926 u46 46) u110 110),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z720 u110 110),(R (R Z4744 u8 8) u72 72),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u91 Z1421 91),Z6158,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2262 108),Z7134,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3569,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,(R (R Z4879 u8 8) u72 72),Z926,Z926⟩,⟨Z1623,Z6534,Z1623,Z1623⟩,⟨Z2646,(R Z7451 u55 55),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z443 65),Z3792,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1140,(R Z5325 u22 22),Z1140,Z1140⟩,⟨(R (R Z1842 u44 44) u52 52),Z6783,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2888,(R Z7794 u55 55),Z2888,Z2888⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4040 u8 8) u72 72) u124 124),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1327,Z6034,Z1327,Z1327⟩,⟨Z2058,(R Z6957 u55 55),Z2058,Z2058⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z751,(R (R Z4767 u8 8) u72 72),Z751,Z751⟩,⟨(R Z1494 u85 85),(R Z6226 u55 55),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u101 Z2322 101),Z7194,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3351⟩⟩,⟨⟨⟨Z161,Z3614,Z161,Z161⟩,⟨(R u91 Z970 91),Z5065,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1646,(R (R Z6579 u46 46) u110 110),Z1646,Z1646⟩,⟨(R u37 Z2706 37),Z7523,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z488,Z3858,Z488,Z488⟩,⟨(R Z1173 u55 55),(R Z5477 u22 22),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6829,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2915 57)⟩,⟨⟨Z645,(R Z4180 u124 124),Z645,Z645⟩,⟨(R u27 Z1364 27),Z6056,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u121 Z2102 121),(R (R Z7010 u46 46) u110 110),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z784,(R (R Z4788 u8 8) u72 72),Z784,Z784⟩,⟨(R Z1524 u22 22),Z6314,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u47 Z2444 47),(R (R Z7259 u46 46) u110 110),(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z827 u72 72),(R (R (R Z4823 u8 8) u72 72) u124 124),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1546,Z6371,Z1546,Z1546⟩,⟨Z2560,Z7354,Z2560,Z2560⟩⟩,⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3668,(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨(R u116 Z1019 116),Z5131,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1737 u2 2) u38 38),(R (R (R Z6666 u46 46) u55 55) u110 110),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2794,(R (R Z7654 u46 46) u110 110),Z2794,Z2794⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3980 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1224 u8 8) u22 22),Z5956,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1904 101),Z6898,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z698,Z4616,Z698,Z698⟩,⟨(R u91 Z1393 91),Z6110,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2194 u44 44),Z7087,(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z906 u2 2) u22 22),(R (R Z4853 u8 8) u72 72),(R (R Z906 u2 2) u22 22),(R (R Z906 u2 2) u22 22)⟩,⟨(R u91 Z1580 91),Z6482,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2586,Z7408,Z2586,Z2586⟩⟩,⟨⟨(R Z349 u72 72),Z3756,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5190 u124 124),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z1801,Z6740,Z1801,Z1801⟩,⟨Z2854,(R (R Z7735 u46 46) u110 110),Z2854,Z2854⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4010 u8 8) u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5996,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1987 101),Z6936,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2981 121)⟩,⟨⟨Z724,(R (R (R Z4753 u8 8) u22 22) u72 72),Z724,Z724⟩,⟨(R u91 Z1426 91),Z6186,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2271 108),Z7142,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,(R (R Z4890 u8 8) u72 72),Z931,Z931⟩,⟨(R Z1630 u64 64),(R (R Z6545 u46 46) u110 110),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2680 116),(R Z7459 u55 55),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨(R Z1144 u85 85),Z5354,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1848,Z6790,Z1848,Z1848⟩,⟨(R u116 Z2892 116),(R (R (R Z7840 u46 46) u55 55) u110 110),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u108 Z611 108),Z4066,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1344,Z6039,Z1344,Z1344⟩,⟨(R Z2062 u72 72),Z6982,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u57 Z3111 57)⟩,⟨⟨Z758,(R (R Z4771 u8 8) u72 72),Z758,Z758⟩,⟨Z1500,Z6254,Z1500,Z1500⟩,⟨(R u47 Z2388 47),(R (R Z7209 u46 46) u110 110),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u8 8),Z3620,(R (R Z167 u2 2) u8 8),(R (R Z167 u2 2) u8 8)⟩,⟨(R u91 Z979 91),Z5072,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1650 128),(R Z6594 u55 55),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7531,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z499,Z3862,Z499,Z499⟩,⟨Z1183,(R (R Z5503 u22 22) u124 124),Z1183,Z1183⟩,⟨(R u37 Z1879 37),(R (R Z6842 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2923 57)⟩,⟨⟨Z665,(R Z4314 u22 22),Z665,Z665⟩,⟨(R u27 Z1376 27),Z6064,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2117,(R (R (R Z7025 u46 46) u55 55) u110 110),Z2117,Z2117⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z796,(R (R (R Z4800 u8 8) u22 22) u72 72),Z796,Z796⟩,⟨Z1528,Z6319,Z1528,Z1528⟩,⟨(R u128 (R u108 Z2480 108) 128),(R Z7270 u55 55),(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z4834 u8 8) u72 72),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1550,(R (R Z6380 u46 46) u110 110),Z1550,Z1550⟩,⟨(R Z2567 u52 52),(R Z7368 u55 55),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R Z295 u72 72),Z3691,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1026,Z5158,Z1026,Z1026⟩,⟨Z1761,Z6716,Z1761,Z1761⟩,⟨Z2799,(R (R Z7675 u46 46) u110 110),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z558 91),(R (R (R Z3990 u8 8) u22 22) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,Z5963,Z1229,Z1229⟩,⟨(R u101 Z1937 101),Z6908,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z703,(R (R Z4735 u8 8) u72 72),Z703,Z703⟩,⟨(R u27 Z1397 27),Z6130,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2211,Z7110,Z2211,Z2211⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3525,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z911,(R (R Z4858 u8 8) u72 72),Z911,Z911⟩,⟨(R u91 Z1590 91),Z6498,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2616 u52 52) u55 55),(R (R Z7428 u46 46) u110 110),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩⟩,⟨⟨(R u1 Z408 1),Z3775,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1132,(R Z5208 u22 22),Z1132,Z1132⟩,⟨Z1814,Z6756,Z1814,Z1814⟩,⟨Z2858,(R (R Z7756 u46 46) u110 110),Z2858,Z2858⟩⟩,⟨⟨Z596,(R (R Z4022 u8 8) u72 72),Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6006 u46 46) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2000 101),Z6943,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u47 Z731 47),(R (R Z4757 u8 8) u72 72),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u21 Z1449 21),Z6202,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u108 Z2275 108) u124 124),(R Z7150 u55 55),(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,(R (R Z4899 u8 8) u72 72),Z935,Z935⟩,⟨Z1635,Z6558,Z1635,Z1635⟩,⟨(R u116 Z2692 116),(R (R Z7476 u46 46) u110 110),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨Z1148,(R Z5430 u22 22),Z1148,Z1148⟩,⟨(R u108 Z1853 108),Z6798,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨Z631,Z4134,Z631,Z631⟩,⟨Z1350,Z6044,Z1350,Z1350⟩,⟨(R u57 Z2070 57),Z6993,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 Z3124 57)⟩,⟨⟨(R Z772 u111 111),(R (R Z4778 u8 8) u72 72),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1506,(R (R Z6270 u46 46) u110 110),Z1506,Z1506⟩,⟨(R u47 Z2394 47),(R Z7236 u55 55),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3375⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3639,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z989,(R Z5090 u22 22),Z989,Z989⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6606 u46 46) u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2738 101),(R (R Z7540 u46 46) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z508,Z3868,Z508,Z508⟩,⟨(R Z1195 u85 85),Z5592,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1889 101),(R (R Z6850 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z670,(R Z4356 u22 22),Z670,Z670⟩,⟨(R u91 Z1380 91),Z6072,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2140 u44 44) u46 46),Z7050,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u128 Z3186 128)⟩,⟨⟨(R Z801 u8 8),(R (R (R Z4804 u8 8) u22 22) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1533,(R (R Z6327 u46 46) u110 110),Z1533,Z1533⟩,⟨Z2511,Z7296,Z2511,Z2511⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z809,(R (R (R Z4811 u8 8) u22 22) u72 72),Z809,Z809⟩,⟨Z1538,Z6354,Z1538,Z1538⟩,⟨Z2537,Z7312,Z2537,Z2537⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3651,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1003,(R (R Z5099 u22 22) u124 124),Z1003,Z1003⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6622 u55 55),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2764,(R Z7564 u55 55),Z2764,Z2764⟩⟩,⟨⟨(R u27 Z518 27),Z3879,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1200 u85 85),Z5887,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1894 101),(R Z6861 u55 55),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z676,Z4424,Z676,Z676⟩,⟨(R u91 Z1385 91),Z6090,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2158 108),Z7072,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3508,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),(R (R Z4843 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1559 27),Z6458,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2577,(R (R (R Z7386 u46 46) u55 55) u110 110),Z2577,Z2577⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3707,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u116 Z1031 116),Z5171,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1774,Z6723,Z1774,Z1774⟩,⟨Z2805,(R Z7695 u55 55),Z2805,Z2805⟩⟩,⟨⟨Z570,(R (R Z3999 u8 8) u72 72),Z570,Z570⟩,⟨Z1242,Z5974,Z1242,Z1242⟩,⟨(R u37 Z1959 37),Z6920,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z714,(R (R Z4741 u8 8) u72 72),Z714,Z714⟩,⟨(R u27 Z1402 27),(R (R Z6146 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2256 108),Z7128,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3547,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,(R (R (R Z4865 u8 8) u72 72) u124 124),Z922,Z922⟩,⟨(R u91 Z1598 91),(R (R Z6512 u46 46) u110 110),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2630 116),Z7445,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3787,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1137,(R Z5315 u22 22),Z1137,Z1137⟩,⟨Z1822,(R (R Z6773 u46 46) u110 110),Z1822,Z1822⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7774 u55 55),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4034 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1318,(R Z6022 u55 55),Z1318,Z1318⟩,⟨(R (R Z2034 u8 8) u38 38),Z6951,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u47 Z740 47),(R (R Z4764 u8 8) u72 72),(R u47 Z740 47),(R u47 Z740 47)⟩,⟨Z1470,(R (R Z6212 u46 46) u110 110),Z1470,Z1470⟩,⟨(R u37 Z2294 37),(R (R Z7182 u46 46) u110 110),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,⟨(R u27 Z954 27),Z5059,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,Z6572,Z1643,Z1643⟩,⟨(R (R u116 Z2698 116) u124 124),(R Z7510 u55 55),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨(R Z483 u2 2),Z3840,(R Z483 u2 2),(R Z483 u2 2)⟩,⟨Z1156,(R Z5453 u22 22),Z1156,Z1156⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6821,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R Z642 u5 5),Z4168,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1357,Z6053,Z1357,Z1357⟩,⟨(R u121 Z2093 121),(R (R Z7003 u46 46) u110 110),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3142 121)⟩,⟨⟨Z780,(R (R Z4785 u8 8) u72 72),Z780,Z780⟩,⟨Z1516,Z6294,Z1516,Z1516⟩,⟨(R u47 Z2406 47),(R (R Z7251 u46 46) u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3447,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z824 u72 72),(R (R Z4815 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1543,Z6368,Z1543,Z1543⟩,⟨Z2551,Z7343,Z2551,Z2551⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3663,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1014 u52 52),Z5108,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1726,(R (R Z6663 u46 46) u110 110),Z1726,Z1726⟩,⟨(R (R Z2779 u22 22) u38 38),Z7649,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u91 Z544 91),Z3883,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1210,Z5953,Z1210,Z1210⟩,⟨(R u101 Z1898 101),Z6886,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z683,Z4512,Z683,Z683⟩,⟨(R u91 Z1390 91),(R Z6095 u55 55),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z7079,Z2170,Z2170⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3514,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,(R (R Z4847 u8 8) u72 72),Z887,Z887⟩,⟨(R u27 Z1566 27),(R (R Z6470 u46 46) u110 110),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2581 116),Z7402,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z343,Z3719,Z343,Z343⟩,⟨(R u116 Z1035 116),(R Z5180 u124 124),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1789,Z6733,Z1789,Z1789⟩,⟨Z2850,(R (R Z7720 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨Z582,(R (R Z4006 u8 8) u72 72),Z582,Z582⟩,⟨(R Z1252 u72 72),Z5986,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u37 Z1971 37),Z6929,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z721 u110 110),(R (R (R Z4748 u8 8) u72 72) u124 124),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1422 91),(R Z6162 u55 55),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2264 108),(R Z7135 u55 55),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3570,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,(R (R Z4882 u8 8) u72 72),Z927,Z927⟩,⟨Z1627,Z6536,Z1627,Z1627⟩,⟨(R u116 Z2674 116),Z7453,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3810,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1141,(R Z5326 u22 22),Z1141,Z1141⟩,⟨(R (R Z1844 u44 44) u52 52),Z6784,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2889,(R (R Z7805 u46 46) u110 110),Z2889,Z2889⟩⟩,⟨⟨Z608,(R (R Z4044 u8 8) u72 72),Z608,Z608⟩,⟨Z1329,Z6035,Z1329,Z1329⟩,⟨(R Z2059 u72 72),Z6973,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z752,(R (R Z4768 u8 8) u72 72),Z752,Z752⟩,⟨(R Z1495 u85 85),Z6234,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z7196 u46 46) u110 110),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3615,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,⟨(R u91 Z971 91),Z5066,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1647 128),(R (R Z6580 u46 46) u110 110),(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u37 Z2708 37),(R (R Z7525 u46 46) u110 110),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z492,Z3859,Z492,Z492⟩,⟨Z1180,(R (R Z5478 u22 22) u124 124),Z1180,Z1180⟩,⟨(R u108 Z1862 108),(R (R Z6833 u46 46) u110 110),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2916 57)⟩,⟨⟨Z647,Z4260,Z647,Z647⟩,⟨(R u27 Z1367 27),Z6058,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u121 Z2106 121),Z7013,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155⟩,⟨⟨Z787,(R (R Z4789 u8 8) u72 72),Z787,Z787⟩,⟨(R Z1525 u22 22),Z6316,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z7263 u55 55),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z828 u72 72),(R (R Z4826 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1547,Z6372,Z1547,Z1547⟩,⟨Z2561,(R (R Z7356 u46 46) u110 110),Z2561,Z2561⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨Z1021,Z5136,Z1021,Z1021⟩,⟨Z1758,(R (R (R Z6667 u46 46) u55 55) u110 110),Z1758,Z1758⟩,⟨Z2796,(R Z7658 u55 55),Z2796,Z2796⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3984 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1225 u8 8) u22 22),Z5958,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1932 101),(R Z6899 u55 55),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z699,(R Z4684 u124 124),Z699,Z699⟩,⟨Z1394,Z6114,Z1394,Z1394⟩,⟨(R u108 Z2198 108),(R (R Z7089 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z908 u2 2) u22 22),(R (R Z4855 u8 8) u72 72),(R (R Z908 u2 2) u22 22),(R (R Z908 u2 2) u22 22)⟩,⟨(R u91 Z1584 91),(R Z6486 u55 55),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2587,(R Z7409 u55 55),Z2587,Z2587⟩⟩,⟨⟨(R Z350 u72 72),Z3762,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5191 u124 124),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1811,(R (R Z6742 u46 46) u110 110),Z1811,Z1811⟩,⟨Z2855,(R Z7739 u55 55),Z2855,Z2855⟩⟩,⟨⟨Z592,(R (R Z4012 u8 8) u72 72),Z592,Z592⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5998,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1988 101),Z6937,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z726,(R (R Z4754 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1428 91),Z6194,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R u108 Z2272 108) u124 124),(R Z7143 u55 55),(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3577,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,(R (R Z4892 u8 8) u72 72),Z932,Z932⟩,⟨(R Z1631 u64 64),(R (R Z6546 u46 46) u110 110),(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2683 116),(R (R Z7462 u46 46) u110 110),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z462,Z3817,Z462,Z462⟩,⟨(R Z1145 u85 85),(R Z5422 u22 22),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u108 Z1849 108),(R Z6791 u55 55),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u128 Z2893 128)⟩,⟨⟨Z612,Z4068,Z612,Z612⟩,⟨Z1345,Z6041,Z1345,Z1345⟩,⟨(R Z2063 u72 72),Z6983,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u57 Z3112 57)⟩,⟨⟨Z761,(R (R Z4772 u8 8) u72 72),Z761,Z761⟩,⟨Z1501,Z6258,Z1501,Z1501⟩,⟨(R u47 Z2389 47),Z7228,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3359⟩⟩,⟨⟨⟨Z176,Z3632,Z176,Z176⟩,⟨(R u91 Z980 91),(R Z5073 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u128 Z1651 128),(R Z6595 u55 55),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u101 Z2729 101),(R (R Z7533 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z501,Z3863,Z501,Z501⟩,⟨Z1184,(R Z5504 u22 22),Z1184,Z1184⟩,⟨(R u37 Z1880 37),Z6845,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 Z2924 57)⟩,⟨⟨Z666,(R Z4332 u22 22),Z666,Z666⟩,⟨(R u27 Z1377 27),Z6066,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2126,(R Z7034 u55 55),Z2126,Z2126⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z798 u8 8),(R (R (R Z4801 u8 8) u22 22) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1529,Z6320,Z1529,Z1529⟩,⟨(R u128 Z2481 128),(R (R Z7280 u46 46) u110 110),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z840 1),(R (R Z4836 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1551,Z6390,Z1551,Z1551⟩,⟨(R u116 Z2568 116),(R (R Z7371 u46 46) u110 110),(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3692,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1027,Z5159,Z1027,Z1027⟩,⟨Z1762,Z6717,Z1762,Z1762⟩,⟨Z2800,(R (R (R Z7676 u46 46) u55 55) u110 110),Z2800,Z2800⟩⟩,⟨⟨Z560,(R (R (R Z3991 u8 8) u22 22) u72 72),Z560,Z560⟩,⟨Z1231,Z5966,Z1231,Z1231⟩,⟨(R u101 Z1938 101),(R (R Z6911 u46 46) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z705,(R (R (R Z4736 u8 8) u22 22) u72 72),Z705,Z705⟩,⟨(R u27 Z1398 27),Z6132,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2222 u111 111),(R (R Z7112 u46 46) u110 110),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z914,(R (R Z4861 u8 8) u72 72),Z914,Z914⟩,⟨(R u91 Z1591 91),Z6500,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2621 116),(R Z7432 u55 55),(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3776,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1133,(R Z5210 u22 22),Z1133,Z1133⟩,⟨Z1815,(R (R Z6758 u46 46) u110 110),Z1815,Z1815⟩,⟨Z2859,(R (R (R Z7757 u46 46) u55 55) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4024 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6007 u46 46) u110 110),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2011,(R Z6944 u55 55),Z2011,Z2011⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u47 Z733 47),(R (R Z4758 u8 8) u72 72),(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u21 Z1455 21),Z6203,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2276,(R (R Z7160 u46 46) u110 110),Z2276,Z2276⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R (R Z4901 u8 8) u72 72) u124 124),Z936,Z936⟩,⟨(R u128 Z1636 128),(R Z6562 u55 55),(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R (R Z7477 u46 46) u55 55) u110 110),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R u21 Z1149 21),(R Z5437 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u116 Z1854 116),(R (R Z6800 u46 46) u110 110),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 Z2897 116)⟩,⟨⟨Z634,Z4136,Z634,Z634⟩,⟨Z1353,Z6045,Z1353,Z1353⟩,⟨(R u57 Z2074 57),(R (R Z6995 u46 46) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z773 u111 111),(R (R (R Z4781 u8 8) u72 72) u124 124),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1507,(R (R Z6272 u46 46) u110 110),Z1507,Z1507⟩,⟨(R u47 Z2395 47),Z7238,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3376⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3641,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z992,(R Z5093 u22 22),Z992,Z992⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6607 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2740 101),Z7543,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z509,Z3873,Z509,Z509⟩,⟨(R Z1196 u85 85),(R Z5677 u124 124),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1890 101),Z6853,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z671,(R (R Z4360 u22 22) u124 124),Z671,Z671⟩,⟨(R u91 Z1381 91),(R (R Z6077 u46 46) u110 110),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2145 108),(R (R Z7062 u46 46) u110 110),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4806 u8 8) u22 22) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1534,(R (R Z6328 u46 46) u110 110),Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z7297,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3443,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z813,(R (R (R Z4812 u8 8) u22 22) u72 72),Z813,Z813⟩,⟨Z1539,Z6358,Z1539,Z1539⟩,⟨Z2541,(R (R Z7314 u46 46) u110 110),Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3658,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1006,(R Z5100 u22 22),Z1006,Z1006⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6623 u55 55),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7637 u46 46) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u27 Z522 27),Z3880,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1201,Z5899,Z1201,Z1201⟩,⟨(R u101 Z1895 101),(R (R Z6871 u46 46) u110 110),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2936 121)⟩,⟨⟨Z677,Z4428,Z677,Z677⟩,⟨(R u91 Z1387 91),Z6092,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2159 108),Z7073,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z3209 u110 110)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3509,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z872 65),(R (R Z4844 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u27 Z1560 27),Z6460,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2578 116),(R Z7395 u55 55),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3708,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1032,Z5172,Z1032,Z1032⟩,⟨Z1786,(R (R Z6725 u46 46) u110 110),Z1786,Z1786⟩,⟨Z2841,(R (R Z7699 u46 46) u110 110),Z2841,Z2841⟩⟩,⟨⟨Z576,(R (R Z4000 u8 8) u72 72),Z576,Z576⟩,⟨Z1249,Z5981,Z1249,Z1249⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6923,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2954 57)⟩,⟨⟨Z718,(R (R Z4742 u8 8) u72 72),Z718,Z718⟩,⟨(R u27 Z1403 27),(R (R Z6147 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2258 108),Z7129,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,(R (R Z4874 u8 8) u72 72),Z923,Z923⟩,⟨Z1606,Z6522,Z1606,Z1606⟩,⟨Z2632,(R (R Z7447 u46 46) u110 110),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z437 65),Z3789,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1138,(R Z5318 u22 22),Z1138,Z1138⟩,⟨Z1825,Z6779,Z1825,Z1825⟩,⟨(R u116 Z2886 116),(R (R Z7784 u46 46) u110 110),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z605,(R (R Z4036 u8 8) u72 72),Z605,Z605⟩,⟨Z1324,Z6030,Z1324,Z1324⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6953 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u47 Z742 47),(R (R (R Z4765 u8 8) u72 72) u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1476,Z6222,Z1476,Z1476⟩,⟨(R u37 Z2296 37),Z7192,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3339⟩⟩,⟨⟨⟨Z149,Z3603,Z149,Z149⟩,⟨(R u91 Z964 91),Z5063,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,(R (R Z6577 u46 46) u110 110),Z1644,Z1644⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z7516 u46 46) u110 110),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨(R Z484 u2 2),Z3841,(R Z484 u2 2),(R Z484 u2 2)⟩,⟨(R u21 Z1160 21),(R Z5467 u22 22),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u108 Z1859 108),(R (R Z6823 u46 46) u110 110),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z643 u5 5),Z4172,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1358,Z6054,Z1358,Z1358⟩,⟨(R u121 Z2096 121),Z7006,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3143 121)⟩,⟨⟨Z781,(R (R Z4786 u8 8) u72 72),Z781,Z781⟩,⟨Z1519,Z6296,Z1519,Z1519⟩,⟨(R u47 Z2407 47),(R Z7255 u55 55),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3449,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R Z825 u72 72),(R (R Z4816 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1544,Z6369,Z1544,Z1544⟩,⟨Z2558,(R (R Z7347 u46 46) u110 110),Z2558,Z2558⟩⟩,⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3665,(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1016,Z5114,Z1016,Z1016⟩,⟨(R (R Z1734 u2 2) u38 38),(R (R Z6664 u46 46) u110 110),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2784,(R Z7650 u55 55),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3976 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1219,Z5954,Z1219,Z1219⟩,⟨(R u101 Z1899 101),Z6892,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z685,Z4548,Z685,Z685⟩,⟨(R u91 Z1391 91),Z6102,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2181 47),(R Z7080 u55 55),(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3515,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z898,(R (R Z4848 u8 8) u72 72),Z898,Z898⟩,⟨(R u27 Z1570 27),(R (R Z6471 u46 46) u110 110),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2582 116),Z7403,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3750,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1036,Z5181,Z1036,Z1036⟩,⟨Z1791,Z6736,Z1791,Z1791⟩,⟨Z2852,(R (R (R Z7721 u46 46) u55 55) u110 110),Z2852,Z2852⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4007 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1253 u72 72),Z5990,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u47 (R u37 Z1973 37) 47),Z6934,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z722 u110 110),(R (R Z4751 u8 8) u72 72),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u91 Z1423 91),Z6174,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2267 108),Z7137,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z929,(R (R Z4883 u8 8) u72 72),Z929,Z929⟩,⟨(R Z1628 u64 64),Z6538,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u116 Z2676 116),(R (R Z7455 u46 46) u110 110),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3811,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1142 u85 85),Z5342,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1846 108),Z6785,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u128 (R u116 Z2890 116) 128),(R (R (R Z7806 u46 46) u55 55) u110 110),(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4048 u8 8) u72 72),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1330,Z6036,Z1330,Z1330⟩,⟨(R Z2060 u72 72),(R (R Z6976 u46 46) u110 110),(R Z2060 u72 72),(R Z2060 u72 72)⟩,Z3105⟩,⟨⟨Z753,(R (R (R Z4769 u8 8) u22 22) u72 72),Z753,Z753⟩,⟨Z1496,Z6238,Z1496,Z1496⟩,⟨(R u47 Z2383 47),Z7199,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3353⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u8 8),Z3616,(R (R Z163 u2 2) u8 8),(R (R Z163 u2 2) u8 8)⟩,⟨(R u91 Z973 91),Z5067,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u128 Z1648 128),Z6590,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7528,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z497,Z3860,Z497,Z497⟩,⟨Z1181,(R Z5480 u22 22),Z1181,Z1181⟩,⟨(R u116 Z1863 116),(R Z6837 u55 55),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2918 57)⟩,⟨⟨Z648,Z4308,Z648,Z648⟩,⟨(R u27 Z1368 27),Z6060,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u121 Z2109 121),(R Z7014 u55 55),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3158⟩,⟨⟨Z789,(R (R Z4797 u8 8) u72 72),Z789,Z789⟩,⟨(R Z1526 u22 22),Z6317,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z7266 u46 46) u110 110),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z829 u72 72),(R (R Z4827 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1548,(R (R Z6377 u46 46) u110 110),Z1548,Z1548⟩,⟨(R Z2563 u52 52),Z7362,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z293,Z3689,Z293,Z293⟩,⟨(R u116 Z1022 116),Z5150,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1759,(R Z6702 u55 55),Z1759,Z1759⟩,⟨Z2797,(R (R Z7661 u46 46) u110 110),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3986 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5961,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z1934 101),Z6905,(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2946⟩,⟨⟨Z700,(R Z4724 u124 124),Z700,Z700⟩,⟨(R u27 Z1395 27),Z6122,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2200 108),Z7092,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z909 u2 2) u22 22),(R (R (R Z4856 u8 8) u72 72) u124 124),(R (R Z909 u2 2) u22 22),(R (R Z909 u2 2) u22 22)⟩,⟨(R u91 Z1585 91),(R Z6488 u55 55),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2592,Z7424,Z2592,Z2592⟩⟩,⟨⟨Z352,Z3763,Z352,Z352⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5192,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z1812,Z6745,Z1812,Z1812⟩,⟨Z2856,(R (R Z7742 u46 46) u110 110),Z2856,Z2856⟩⟩,⟨⟨Z593,(R (R Z4016 u8 8) u72 72),Z593,Z593⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6000,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1996 101),Z6938,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u47 Z728 47),(R (R Z4755 u8 8) u72 72),(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R Z1446 u124 124),Z6196,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z7146 u46 46) u110 110),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,(R (R Z4894 u8 8) u72 72),Z933,Z933⟩,⟨(R Z1632 u64 64),(R (R Z6547 u46 46) u110 110),(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2686 116),Z7465,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,⟨(R Z1146 u85 85),(R Z5423 u22 22),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u116 Z1850 116),Z6796,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u128 Z2894 128)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨Z1347,Z6042,Z1347,Z1347⟩,⟨Z2064,(R (R Z6986 u46 46) u110 110),Z2064,Z2064⟩,(R u57 Z3118 57)⟩,⟨⟨Z764,(R (R Z4776 u8 8) u72 72),Z764,Z764⟩,⟨Z1503,Z6262,Z1503,Z1503⟩,⟨(R u47 Z2391 47),Z7230,(R u47 Z2391 47),(R u47 Z2391 47)⟩,Z3372⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨(R u91 Z982 91),Z5081,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u128 Z1652 128),(R Z6596 u55 55),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R u101 Z2732 101),Z7536,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z506,Z3864,Z506,Z506⟩,⟨Z1193,(R Z5505 u22 22),Z1193,Z1193⟩,⟨(R u37 Z1885 37),(R Z6846 u55 55),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2925 57)⟩,⟨⟨Z668,(R Z4348 u22 22),Z668,Z668⟩,⟨(R u91 Z1378 91),Z6068,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2137,Z7043,Z2137,Z2137⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4802 u8 8) u22 22) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1530,(R (R Z6325 u46 46) u110 110),Z1530,Z1530⟩,⟨(R u57 Z2490 57),(R (R (R Z7281 u46 46) u55 55) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4838 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1553,(R Z6394 u55 55),Z1553,Z1553⟩,⟨(R u116 Z2570 116),Z7374,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R Z297 u72 72),Z3694,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u116 Z1028 116),Z5164,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,Z6719,Z1763,Z1763⟩,⟨Z2801,(R Z7685 u55 55),Z2801,Z2801⟩⟩,⟨⟨Z565,(R (R (R Z3992 u8 8) u22 22) u72 72),Z565,Z565⟩,⟨Z1232,Z5969,Z1232,Z1232⟩,⟨(R u101 Z1941 101),Z6914,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z708,(R (R Z4737 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1399 27),Z6134,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2250 108),Z7115,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨Z918,(R (R Z4862 u8 8) u72 72),Z918,Z918⟩,⟨(R u91 Z1592 91),(R (R Z6509 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2623 116),Z7434,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3780,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1134,(R Z5218 u22 22),Z1134,Z1134⟩,⟨Z1817,(R Z6762 u55 55),Z1817,Z1817⟩,⟨Z2875,(R Z7766 u55 55),Z2875,Z2875⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4026 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6008 u46 46) u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2028,Z6947,Z2028,Z2028⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u47 Z734 47),(R (R Z4759 u8 8) u72 72),(R u47 Z734 47),(R u47 Z734 47)⟩,⟨(R u21 Z1456 21),(R (R Z6209 u46 46) u110 110),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R (R Z7161 u46 46) u55 55) u110 110),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3596,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z938 27),(R Z4937 u22 22),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1640,(R Z6564 u55 55),Z1640,Z1640⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z7486 u55 55),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨(R u21 Z1150 21),(R Z5445 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u108 Z1855 108),(R Z6804 u55 55),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u116 Z2898 116)⟩,⟨⟨Z637,Z4140,Z637,Z637⟩,⟨Z1354,Z6046,Z1354,Z1354⟩,⟨(R u57 Z2076 57),Z6998,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z774 u111 111),(R (R Z4782 u8 8) u72 72),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1510,Z6282,Z1510,Z1510⟩,⟨(R u47 Z2401 47),Z7239,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3378⟩⟩,⟨⟨⟨Z191,Z3642,Z191,Z191⟩,⟨Z995,(R Z5095 u22 22),Z995,Z995⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6608 u46 46) u110 110),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2748 u85 85),(R Z7544 u55 55),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z510,Z3874,Z510,Z510⟩,⟨(R Z1197 u85 85),Z5710,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1891 101),(R Z6854 u55 55),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z672,(R Z4364 u22 22),Z672,Z672⟩,⟨(R u91 Z1382 91),(R (R Z6078 u46 46) u110 110),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2147 108),Z7068,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4807 u8 8) u22 22) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1535,Z6338,Z1535,Z1535⟩,⟨(R u121 Z2523 121),Z7298,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z815,(R (R Z4813 u8 8) u72 72),Z815,Z815⟩,⟨Z1540,Z6362,Z1540,Z1540⟩,⟨Z2547,(R (R Z7337 u46 46) u110 110),Z2547,Z2547⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3660,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1011 u52 52),(R Z5101 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6624 u55 55),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7643,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z534,Z3881,Z534,Z534⟩,⟨Z1206,Z5919,Z1206,Z1206⟩,⟨(R u101 Z1896 101),(R (R (R Z6872 u46 46) u55 55) u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2937 121)⟩,⟨⟨Z679,(R Z4460 u124 124),Z679,Z679⟩,⟨(R u91 Z1388 91),(R Z6093 u55 55),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2163,Z7074,Z2163,Z2163⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3510,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z878 u85 85),(R (R Z4845 u8 8) u72 72),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u27 Z1564 27),Z6464,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2579 116),Z7399,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3713,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u116 Z1033 116),(R Z5175 u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1787,Z6728,Z1787,Z1787⟩,⟨Z2847,(R Z7703 u55 55),Z2847,Z2847⟩⟩,⟨⟨Z577,(R (R Z4002 u8 8) u72 72),Z577,Z577⟩,⟨(R Z1250 u72 72),Z5982,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u37 Z1962 37),Z6924,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z719 u110 110),(R (R Z4743 u8 8) u72 72),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u27 Z1404 27),(R (R Z6148 u46 46) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2260 108),(R (R Z7131 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,(R (R Z4876 u8 8) u72 72),Z924,Z924⟩,⟨Z1620,(R Z6526 u55 55),Z1620,Z1620⟩,⟨Z2639,Z7450,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z441 65),Z3791,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1139,(R Z5319 u22 22),Z1139,Z1139⟩,⟨Z1831,Z6781,Z1831,Z1831⟩,⟨(R u128 Z2887 128),(R (R (R Z7785 u46 46) u55 55) u110 110),(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u108 Z606 108),(R (R (R Z4038 u8 8) u72 72) u124 124),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1325,Z6033,Z1325,Z1325⟩,⟨(R (R Z2037 u8 8) u38 38),Z6956,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u47 Z744 47),(R (R Z4766 u8 8) u72 72),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨Z1483,Z6224,Z1483,Z1483⟩,⟨(R u101 Z2320 101),Z7193,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3341⟩⟩,⟨⟨⟨Z151,Z3613,Z151,Z151⟩,⟨(R u91 Z967 91),Z5064,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1645 128),(R (R Z6578 u46 46) u110 110),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2700,Z7522,Z2700,Z2700⟩⟩,⟨⟨(R Z485 u2 2),Z3854,(R Z485 u2 2),(R Z485 u2 2)⟩,⟨(R u21 Z1162 21),(R Z5469 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u116 Z1860 116),(R Z6827 u55 55),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 Z2904 116)⟩,⟨⟨(R Z644 u5 5),(R Z4178 u124 124),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1363 27),Z6055,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2100 121),(R Z7007 u55 55),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3144 121)⟩,⟨⟨Z783,(R (R Z4787 u8 8) u72 72),Z783,Z783⟩,⟨(R Z1521 u22 22),Z6310,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2435,Z7257,Z2435,Z2435⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z826,(R (R Z4820 u8 8) u72 72),Z826,Z826⟩,⟨Z1545,Z6370,Z1545,Z1545⟩,⟨Z2559,Z7353,Z2559,Z2559⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3666,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1018,Z5117,Z1018,Z1018⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R (R Z6665 u46 46) u55 55) u110 110),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2788,Z7652,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3978 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R Z1222 u8 8) u22 22),Z5955,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1901 101),(R (R Z6895 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z688,Z4568,Z688,Z688⟩,⟨(R u91 Z1392 91),Z6106,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2188 47),Z7086,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3517,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z904 u2 2) u22 22),(R (R Z4849 u8 8) u72 72),(R (R Z904 u2 2) u22 22),(R (R Z904 u2 2) u22 22)⟩,⟨(R u27 Z1571 27),(R (R Z6472 u46 46) u110 110),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2583 116),(R (R Z7405 u46 46) u110 110),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3754,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u21 Z1053 21),Z5182,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1799,Z6738,Z1799,Z1799⟩,⟨Z2853,Z7733,Z2853,Z2853⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4008 u8 8) u72 72),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1254,Z5994,Z1254,Z1254⟩,⟨(R u101 Z1985 101),Z6935,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z723 u110 110),(R (R Z4752 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1425 91),Z6178,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R u108 Z2270 108) u124 124),(R (R Z7139 u46 46) u110 110),(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,(R (R Z4888 u8 8) u72 72),Z930,Z930⟩,⟨(R Z1629 u64 64),Z6540,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u116 Z2677 116),Z7458,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z455,Z3813,Z455,Z455⟩,⟨(R Z1143 u85 85),Z5348,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1847 116),(R (R Z6787 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2891 116),(R Z7815 u55 55),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u108 Z610 108),Z4052,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1331,Z6037,Z1331,Z1331⟩,⟨(R Z2061 u72 72),(R Z6980 u55 55),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z3106 57)⟩,⟨⟨Z755,(R (R Z4770 u8 8) u72 72),Z755,Z755⟩,⟨(R Z1498 u85 85),Z6246,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u47 Z2386 47),Z7207,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3355⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),Z3619,(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,⟨(R u91 Z977 91),(R Z5070 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1649,Z6592,Z1649,Z1649⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7529 u55 55),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z498,Z3861,Z498,Z498⟩,⟨Z1182,(R Z5484 u22 22),Z1182,Z1182⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6840,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2921 57)⟩,⟨⟨Z656,Z4312,Z656,Z656⟩,⟨(R u27 Z1371 27),Z6062,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2112,(R (R Z7024 u46 46) u110 110),Z2112,Z2112⟩,Z3176⟩,⟨⟨Z793,(R (R (R Z4799 u8 8) u22 22) u72 72),Z793,Z793⟩,⟨Z1527,Z6318,Z1527,Z1527⟩,⟨(R u108 Z2479 108),Z7269,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z830,(R (R Z4828 u8 8) u72 72),Z830,Z830⟩,⟨Z1549,(R (R Z6378 u46 46) u110 110),Z1549,Z1549⟩,⟨(R Z2564 u52 52),(R (R Z7364 u46 46) u110 110),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3690,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u116 Z1025 116),Z5156,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1760,(R Z6704 u55 55),Z1760,Z1760⟩,⟨Z2798,(R Z7665 u55 55),Z2798,Z2798⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3988 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1228,Z5962,Z1228,Z1228⟩,⟨(R u101 Z1935 101),Z6907,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z702,(R (R Z4733 u8 8) u72 72),Z702,Z702⟩,⟨(R u27 Z1396 27),Z6126,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2205 108),Z7108,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R (R Z4857 u8 8) u72 72),Z910,Z910⟩,⟨(R u91 Z1586 91),Z6494,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2594,Z7425,Z2594,Z2594⟩⟩,⟨⟨Z406,Z3773,Z406,Z406⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5199,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z1813,Z6749,Z1813,Z1813⟩,⟨Z2857,(R Z7746 u55 55),Z2857,Z2857⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4020 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6005 u46 46) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z1997 101),(R (R Z6940 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2999⟩,⟨⟨Z729,(R (R Z4756 u8 8) u72 72),Z729,Z729⟩,⟨Z1447,Z6198,Z1447,Z1447⟩,⟨(R (R u108 Z2274 108) u124 124),Z7149,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,(R (R (R Z4898 u8 8) u72 72) u124 124),Z934,Z934⟩,⟨Z1634,(R (R Z6548 u46 46) u110 110),Z1634,Z1634⟩,⟨(R u116 Z2689 116),(R Z7466 u55 55),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨Z1147,(R Z5429 u22 22),Z1147,Z1147⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6797,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,Z2895⟩,⟨⟨Z621,Z4128,Z621,Z621⟩,⟨Z1348,Z6043,Z1348,Z1348⟩,⟨(R u57 Z2067 57),Z6992,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3123 57)⟩,⟨⟨Z771,(R (R Z4777 u8 8) u72 72),Z771,Z771⟩,⟨Z1504,(R (R Z6269 u46 46) u110 110),Z1504,Z1504⟩,⟨(R u47 Z2392 47),(R (R Z7232 u46 46) u110 110),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3373⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3635,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z985,(R Z5088 u22 22),Z985,Z985⟩,⟨Z1653,(R (R Z6605 u46 46) u110 110),Z1653,Z1653⟩,⟨(R u101 Z2734 101),(R Z7537 u55 55),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z507,Z3866,Z507,Z507⟩,⟨Z1194,(R (R Z5507 u22 22) u124 124),Z1194,Z1194⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6848,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2929 57)⟩,⟨⟨Z669,(R Z4354 u22 22),Z669,Z669⟩,⟨(R u91 Z1379 91),Z6070,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7047 u46 46) u110 110),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z800,(R (R (R Z4803 u8 8) u22 22) u72 72),Z800,Z800⟩,⟨Z1531,(R (R Z6326 u46 46) u110 110),Z1531,Z1531⟩,⟨(R u57 Z2499 57),(R Z7290 u55 55),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z4840 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1554 27),Z6450,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2571 116),(R Z7375 u55 55),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z298,Z3696,Z298,Z298⟩,⟨Z1029,Z5165,Z1029,Z1029⟩,⟨Z1765,Z6721,Z1765,Z1765⟩,⟨Z2802,Z7688,Z2802,Z2802⟩⟩,⟨⟨Z566,(R (R Z3996 u8 8) u72 72),Z566,Z566⟩,⟨Z1236,Z5970,Z1236,Z1236⟩,⟨(R Z1957 u110 110),(R Z6915 u55 55),(R Z1957 u110 110),(R Z1957 u110 110)⟩,(R u57 Z2951 57)⟩,⟨⟨Z709,(R (R Z4738 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1400 27),Z6136,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2253 108),(R Z7116 u55 55),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z920,(R (R Z4863 u8 8) u72 72),Z920,Z920⟩,⟨(R u91 Z1596 91),(R (R Z6510 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2626 116),(R (R Z7438 u46 46) u110 110),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3784,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1135,(R Z5282 u124 124),Z1135,Z1135⟩,⟨Z1818,Z6769,Z1818,Z1818⟩,⟨(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R Z7770 u46 46) u110 110),(R (R (R Z2880 u52 52) u55 55) u64 64),(R (R (R Z2880 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4028 u8 8) u72 72),Z602,Z602⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6018,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2032 u38 38),Z6949,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u47 Z737 47),(R (R Z4760 u8 8) u72 72),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u21 Z1461 21),(R (R Z6210 u46 46) u110 110),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R Z7170 u55 55),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),(R Z4964 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1641 128),Z6570,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2696 116),Z7503,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z480 u2 2),Z3835,(R Z480 u2 2),(R Z480 u2 2)⟩,⟨(R u21 Z1151 21),(R Z5450 u22 22),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u116 Z1856 116),Z6819,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u128 Z2900 128)⟩,⟨⟨(R Z639 u5 5),Z4154,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1355,Z6047,Z1355,Z1355⟩,⟨(R u57 Z2083 57),(R Z6999 u55 55),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z775 u111 111),(R (R Z4783 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1512,(R Z6285 u55 55),Z1512,Z1512⟩,⟨(R u47 Z2403 47),(R (R Z7242 u46 46) u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3380⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3644,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1000,(R Z5096 u22 22),Z1000,Z1000⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6618,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2753,(R (R Z7554 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨Z511,Z3875,Z511,Z511⟩,⟨(R Z1198 u85 85),Z5875,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1892 101),(R (R Z6857 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z673,Z4374,Z673,Z673⟩,⟨(R u91 Z1383 91),(R (R Z6079 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2152,Z7070,Z2152,Z2152⟩,(R u128 Z3197 128)⟩,⟨⟨Z806,(R (R (R Z4809 u8 8) u22 22) u72 72),Z806,Z806⟩,⟨Z1536,Z6340,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z7299,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36696 ok36696)
