import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s26320 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878300894926897196) (lf 57349) (lf 57349)) (node (lf 12550791341) (lf 9150422829054728552500) (lf 12550791341) (lf 12550791341)) (node (lf 1053962173398220994) (lf 7231862345302922264590) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1693423836756623476)) (node (node (lf 7379454317793767399556) (lf 1135023667417153620) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1369121227842879528) (lf 806234502648332300) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1117010369560772760) (lf 8781541981979301953572) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3162383)) (node (node (lf 3825410057) (lf 9150296712871999160344) (lf 3825410057) (lf 3825410057)) (node (lf 16711688377) (lf 13154803780) (lf 16711688377) (lf 16711688377)) (lf 16040911047) (lf 3244363)) (node (node (lf 1368227) (lf 8486403079600620503068) (lf 1368227) (lf 1368227)) (node (lf 1581241) (lf 792708306576998408) (lf 1581241) (lf 1581241)) (lf 13503516619794991923246) (lf 95667175841838))) (node (node (node (lf 1597603) (lf 1116999921649516590) (lf 1597603) (lf 1597603)) (node (lf 1417381) (lf 9298167925027583557696) (lf 1417381) (lf 1417381)) (node (lf 16040714439) (lf 882783600880680974) (lf 16040714439) (lf 16040714439)) (lf 17114816699)) (node (node (lf 1171471) (lf 1117018065000661092) (lf 1171471) (lf 1171471)) (node (lf 8855301943827497320592) (lf 806241099852414990) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8523538463) (lf 8781532981377116962864) (lf 8523538463) (lf 8523538463)) (lf 3326235)) (node (node (lf 981871590655615122) (lf 9372062965723380514840) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980123835) (lf 974928) (lf 16980123835) (lf 16980123835)) (lf 16711983273) (lf 3375461)) (node (node (lf 99517145063587) (lf 9298275991627431346204) (lf 99517145063587) (lf 99517145063587)) (node (lf 97926681115941660810297348) (lf 129751499767816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507192107185) (lf 878294296514854936))) (node (node (node (lf 11074117765) (lf 1008913531397734458) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 9372081006510169096264) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 738675006653104154) (lf 5704933445) (lf 5704933445)) (lf 140204243271870)) (node (node (lf 97316511015049) (lf 900806796556959774) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098979476296319140) (lf 806241101328810020) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930162520133) (lf 13153992772) (lf 59930162520133) (lf 59930162520133)) (lf 3211569)) (node (node (lf 10671579279) (lf 9297915703657241051164) (lf 10671579279) (lf 10671579279)) (node (lf 864793395117523100) (lf 15973376110) (lf 864793395117523100) (lf 864793395117523100)) (lf 16040960235) (lf 3309935)) (node (node (lf 3154436131) (lf 1080969474959999016) (lf 3154436131) (lf 3154436131)) (node (lf 7896134315035445444742) (lf 6493992581253686394892) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2056371) (lf 900827138327379996))) (node (node (node (lf 13356032135) (lf 963880284506996808) (lf 13356032135) (lf 13356032135)) (node (lf 131404458762415) (lf 806241099449761800) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255881) (lf 130852219371546) (lf 15101255881) (lf 15101255881)) (lf 3227907)) (node (node (lf 5704491033) (lf 136355549151352) (lf 5704491033) (lf 5704491033)) (node (lf 9076653869361316282518) (lf 98417297588260) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15906676933) (lf 1071965571556163654) (lf 15906676933) (lf 15906676933)) (lf 3350935)) (node (node (lf 15100780689) (lf 9150395794262824747036) (lf 15100780689) (lf 15100780689)) (node (lf 12953575611) (lf 7231817306008113594376) (lf 12953575611) (lf 12953575611)) (lf 139104396091621) (lf 3219847)) (node (node (lf 10920724719606218145828) (lf 9150449846254446313516) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 13490495625) (lf 882782501369053196) (lf 13490495625) (lf 13490495625)) (lf 16712114357) (lf 1135014319085289502)))) (node (node (node (node (lf 286727) (lf 1008913530458210348) (lf 286727) (lf 286727)) (node (lf 128655344107682) (lf 9298167918430513791028) (lf 128655344107682) (lf 128655344107682)) (node (lf 129756131000460) (lf 8707601871202370748430) (lf 129756131000460) (lf 129756131000460)) (lf 2039993)) (node (node (lf 1155085) (lf 131955758227542) (lf 1155085) (lf 1155085)) (node (lf 97318524493969) (lf 98415686582284) (lf 97318524493969) (lf 97318524493969)) (node (lf 745555) (lf 1071946878650286116) (lf 745555) (lf 745555)) (lf 3326223)) (node (node (lf 12416393353) (lf 7896044216647034552344) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 135802840416324) (lf 1531963) (lf 1531963)) (lf 9076870067985174806694) (lf 3178833)) (node (node (lf 55528088969251) (lf 9298113862040845713436) (lf 55528088969251) (lf 55528088969251)) (node (lf 565315) (lf 882780299124572168) (lf 565315) (lf 565315)) (lf 140203907735783) (lf 107215269789760))) (node (node (node (lf 73733) (lf 954870335466537012) (lf 73733) (lf 73733)) (node (lf 1941677) (lf 1117024661869101120) (lf 1941677) (lf 1941677)) (node (lf 1513262256791076936) (lf 891790800135438350) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1711436586065756268)) (node (node (lf 96216999387271) (lf 1117019164512288870) (lf 96216999387271) (lf 96216999387271)) (node (lf 483379) (lf 9529876494) (lf 483379) (lf 483379)) (node (lf 12913288357932064948254) (lf 8781541988576371720240) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3359011)) (node (node (lf 1286173) (lf 7084261378811794538524) (lf 1286173) (lf 1286173)) (node (lf 12550774941) (lf 129750358917200) (lf 12550774941) (lf 12550774941)) (lf 16711753897) (lf 3408231)) (node (node (lf 125906229469349) (lf 8264952079822667284510) (lf 125906229469349) (lf 125906229469349)) (node (lf 7822338331541218279556) (lf 1071931486695702536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1007733) (lf 900827138058944536))) (node (node (node (lf 1006706695) (lf 1135014320964337722) (lf 1006706695) (lf 1006706695)) (node (lf 61027123601455) (lf 1144046261780856928) (lf 61027123601455) (lf 61027123601455)) (node (lf 134154714497220) (lf 96767358402586) (lf 134154714497220) (lf 134154714497220)) (lf 70927023808609)) (node (node (lf 11879456909) (lf 900814493138354220) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123072213014) (lf 882795694904606756) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 64328745918501) (lf 13154385988) (lf 64328745918501) (lf 64328745918501)) (lf 3522869)) (node (node (lf 855771350710796430) (lf 7379481341585722294300) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1135009372759752860) (lf 2023552) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 16040943843) (lf 3391859)) (node (node (lf 11745435815) (lf 9150593959243499175976) (lf 11745435815) (lf 11745435815)) (node (lf 1646665) (lf 90169349013516) (lf 1646665) (lf 1646665)) (lf 8389599349) (lf 131954482839580))) (node (node (node (lf 9740205143286557491204) (lf 131954817695755) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819226767) (lf 1112496869227397128) (lf 12819226767) (lf 12819226767)) (node (lf 16711868569) (lf 792723699739787300) (lf 16711868569) (lf 16711868569)) (lf 3547567)) (node (node (lf 1237015) (lf 6420169582758764707864) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 891811144321777712) (lf 3825639449) (lf 3825639449)) (node (lf 15369543845) (lf 1071986461069115472) (lf 15369543845) (lf 15369543845)) (lf 3522881)) (node (node (lf 15101075609) (lf 8412553052910864777244) (lf 15101075609) (lf 15101075609)) (node (lf 17114325179) (lf 8707556831907562078216) (lf 17114325179) (lf 17114325179)) (lf 132507057627309) (lf 3441021)) (node (node (lf 11342766245) (lf 9298276000423524368428) (lf 11342766245) (lf 11342766245)) (node (lf 876635) (lf 9395896332) (lf 876635) (lf 876635)) (lf 16443547861) (lf 878304193193394216)))) (node (node (node (node (lf 1204357) (lf 1135014320024813612) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 9298185936127558189114) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747535) (lf 7305703364793423233038) (lf 7449747535) (lf 7449747535)) (lf 8389615675)) (node (node (lf 9887652997285959254020) (lf 1026943873429831776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 132504104607917) (lf 16577036300) (lf 132504104607917) (lf 132504104607917)) (node (lf 16846119067) (lf 11006902308) (lf 16846119067) (lf 16846119067)) (lf 3424537)) (node (node (lf 32437673631771) (lf 8265006119719660945432) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 16577511494) (lf 12819325083) (lf 12819325083)) (lf 16712081639) (lf 3342673)) (node (node (lf 55528357437477) (lf 9298167905236374257692) (lf 55528357437477) (lf 55528357437477)) (node (lf 1614019) (lf 108860778528776) (lf 1614019) (lf 1614019)) (lf 140203773452463) (lf 123158389719136))) (node (node (node (lf 2483134469) (lf 1035935128759353396) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 9372062987713613070400) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 78073916162062) (lf 5839167571) (lf 5839167571)) (lf 2089087)) (node (node (lf 927828394321764486) (lf 138554572824700) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1532083) (lf 806241100657721370) (lf 1532083) (lf 1532083)) (node (lf 6913040483) (lf 129754184122416) (lf 6913040483) (lf 6913040483)) (lf 3195173)) (node (node (lf 1286299) (lf 6641584557038233780252) (lf 1286299) (lf 1286299)) (node (lf 16980123829) (lf 12013535312) (lf 16980123829) (lf 16980123829)) (lf 1117019166727536808) (lf 3195245)) (node (node (lf 8412490009117514285188) (lf 1144046257351671838) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 639588118269378572) (lf 56630151028807) (lf 56630151028807)) (lf 2056437) (lf 131954482806808))) (node (node (node (lf 9597689991) (lf 1008913531800387648) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567662002214) (lf 1135043461646352504) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12618104419007622332438) (lf 107762474844186) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889590849)) (node (node (lf 10403111059) (lf 900818891184865332) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 98417297195044) (lf 1564851) (lf 1564851)) (node (lf 13134604257418382426148) (lf 1062958370958999622) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473719)) (node (node (lf 12953313433) (lf 1080959578549895196) (lf 12953313433) (lf 12953313433)) (node (lf 4362592303) (lf 76974940848136) (lf 4362592303) (lf 4362592303)) (lf 2056427) (lf 3375481)) (node (node (lf 1384489) (lf 1135039058768003112) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7305703363693911605260) (lf 44535120437257) (lf 44535120437257)) (lf 8389566565) (lf 878294296917508126))) (node (node (node (lf 92919001391241) (lf 1144024264971190283) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458745999) (lf 98415418146824) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711852233) (lf 882795692287361060) (lf 16711852233) (lf 16711852233)) (lf 3227913)) (node (node (lf 5838725143) (lf 8264843990133075312664) (lf 5838725143) (lf 5838725143)) (node (lf 8120705081) (lf 11811577904) (lf 8120705081) (lf 8120705081)) (node (lf 9003074083391570215076) (lf 15838740588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227973)) (node (node (lf 1008911880251736216) (lf 7379562406379015110684) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1581121) (lf 7305649318299359805448) (lf 1581121) (lf 1581121)) (lf 8855504637150434525356) (lf 3309953)) (node (node (lf 11879653541) (lf 9297969756748374245422) (lf 11879653541) (lf 11879653541)) (node (lf 1794253) (lf 129751768203276) (lf 1794253) (lf 1794253)) (lf 1040503) (lf 963877533915988008)))) (node (node (node (node (lf 1335431) (lf 954870335063883822) (lf 1335431) (lf 1335431)) (node (lf 11879686309) (lf 9371846814931498893376) (lf 11879686309) (lf 11879686309)) (node (lf 5302181903) (lf 8781442890692871716878) (lf 5302181903) (lf 5302181903)) (lf 16980599003)) (node (node (lf 918820095555379332) (lf 1135030264486920288) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132504104607889) (lf 98415686975500) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510272543) (lf 7305793455477668479024) (lf 6510272543) (lf 6510272543)) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 9298167903037351002136) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16845856923) (lf 108863664685126) (lf 16845856923) (lf 16845856923)) (lf 16712081637) (lf 3277151)) (node (node (lf 88253503491431971867082756) (lf 9150620974244193681436) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 9127460872) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 136352529252472))) (node (node (node (lf 4630814725) (lf 1144021519816441908) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 9371972920119112007752) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 8781713106670514438158) (lf 14295916691) (lf 14295916691)) (lf 140204578824383)) (node (node (lf 79724190736521) (lf 1144052856904466556) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639461) (lf 12013748250) (lf 3825639461) (lf 3825639461)) (node (lf 6913024035) (lf 108864805060676) (lf 6913024035) (lf 6913024035)) (lf 3457321)) (node (node (lf 2080595983) (lf 8264898035527627112476) (lf 2080595983) (lf 2080595983)) (node (lf 12148121757) (lf 15839158380) (lf 12148121757) (lf 12148121757)) (lf 7449976939) (lf 3162479)) (node (node (lf 1368103) (lf 7379508369780556333096) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 639588121490604044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023651) (lf 878288799225069596))) (node (node (node (lf 10134610055) (lf 1116999922857476160) (lf 10134610055) (lf 10134610055)) (node (lf 16040468655) (lf 806221308240166920) (lf 16040468655) (lf 16040468655)) (node (lf 1108003719927611542) (lf 10335420442) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14167680482238421270592)) (node (node (lf 1946361875) (lf 1117002668415320136) (lf 1946361875) (lf 1946361875)) (node (lf 2023615) (lf 11006828580) (lf 2023615) (lf 2023615)) (node (lf 15369789605) (lf 130855172161606) (lf 15369789605) (lf 15369789605)) (lf 3391803)) (node (node (lf 10537345169) (lf 8264952078723155656732) (lf 10537345169) (lf 10537345169)) (node (lf 4228341791) (lf 78074452492296) (lf 4228341791) (lf 4228341791)) (lf 68726792429613) (lf 3473785)) (node (node (lf 31339370061861) (lf 9372080988917983051816) (lf 31339370061861) (lf 31339370061861)) (node (lf 1646791) (lf 882782498147827724) (lf 1646791) (lf 1646791)) (lf 7852564533) (lf 1008913529518686238))) (node (node (node (lf 7379382255801213173892) (lf 1026937276360065108) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 9127780360) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711950489) (lf 882795695508586532) (lf 16711950489) (lf 16711950489)) (lf 3244301)) (node (node (lf 14429708439) (lf 9297861658262689251352) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 1062947930162167856) (lf 12416622761) (lf 12416622761)) (lf 13208400242012121219110) (lf 3211591)) (node (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 12953575601) (lf 8781388844198808289288) (lf 12953575601) (lf 12953575601)) (lf 1957999) (lf 107212853870620)) (node (node (lf 12416589993) (lf 7379535397975390371892) (lf 12416589993) (lf 12416589993)) (node (lf 1925327) (lf 1062926486464200716) (lf 1925327) (lf 1925327)) (lf 2089207) (lf 131954482937896))))) (node (node (node (node (node (lf 286725) (lf 878307491996762156) (lf 286725) (lf 286725)) (node (lf 102266259734690) (lf 9297996781644673400884) (lf 102266259734690) (lf 102266259734690)) (node (lf 15906480325) (lf 7305649321597894688782) (lf 15906480325) (lf 15906480325)) (lf 13872528070710259515448)) (node (node (lf 106507) (lf 1144030866671910996) (lf 106507) (lf 106507)) (node (lf 1369129474381430828) (lf 1112485874379390988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1117015867253129368) (lf 891802894763343908) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3211535)) (node (node (lf 1261038683667218440) (lf 9297870665461944008728) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416524441) (lf 13154312260) (lf 12416524441) (lf 12416524441)) (lf 16040911015) (lf 3260747)) (node (node (lf 1859747) (lf 1080973872201269276) (lf 1859747) (lf 1859747)) (node (lf 1581233) (lf 96766150443016) (lf 1581233) (lf 1581233)) (lf 13503584176538449985582) (lf 107214061830190))) (node (node (node (lf 873787397950718084) (lf 1135014320159031342) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185293) (lf 9371954901322555981888) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 108861181181966) (lf 13893165199) (lf 13893165199)) (lf 9372081034554964132026)) (node (node (lf 9961593097067773902854) (lf 1135032463510175844) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8855301943827497287824) (lf 882803942785318926) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 12913288357932333449294) (lf 891809488611885104) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3375389)) (node (node (lf 981886983952629915) (lf 9372080980121890029592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550840493) (lf 2023504) (lf 12550840493) (lf 12550840493)) (lf 16712081609) (lf 3391845)) (node (node (lf 125905424130211) (lf 9372062967922403770396) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910645915652) (lf 130851011411976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194289) (lf 878296495538143256))) (node (node (node (lf 13221601413) (lf 1026927929907249210) (lf 13221601413) (lf 13221601413)) (node (lf 26941189316623) (lf 1144046261109768278) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852433477) (lf 90170288537626) (lf 7852433477) (lf 7852433477)) (lf 70927023841401)) (node (node (lf 11879456911) (lf 864783497096069160) (lf 11879456911) (lf 11879456911)) (node (lf 466995) (lf 1112485875990003748) (lf 466995) (lf 466995)) (node (lf 59930162520101) (lf 107760730112068) (lf 59930162520101) (lf 59930162520101)) (lf 3309873)) (node (node (lf 12819095707) (lf 9371702679952213475356) (lf 12819095707) (lf 12819095707)) (node (lf 1135012671697354924) (lf 16577839214) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 15906726115) (lf 3342703)) (node (node (lf 6912532515) (lf 9298023796645367906344) (lf 6912532515) (lf 6912532515)) (node (lf 8486430125394151096454) (lf 7231862344203410636812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859795) (lf 954870333855924252))) (node (node (node (lf 1122313) (lf 1008916280780783688) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 1112485874110955528) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711950551) (lf 10335813658) (lf 16711950551) (lf 16711950551)) (lf 3252619)) (node (node (lf 5704687641) (lf 138554572406908) (lf 5704687641) (lf 5704687641)) (node (lf 1515577) (lf 135800692932644) (lf 1515577) (lf 1515577)) (node (lf 15906676901) (lf 15838576720) (lf 15906676901) (lf 15906676901)) (lf 3375425)) (node (node (lf 15101075613) (lf 7084387479601361141788) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 7305604282303086018568) (lf 12953575599) (lf 12953575599)) (lf 132507057823917) (lf 3375485)) (node (node (lf 10920724715757726105608) (lf 9298023798844391161900) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 13490495625) (lf 108861046964236) (lf 13490495625) (lf 13490495625)) (lf 16980549861) (lf 1144021518340046878)))) (node (node (node (node (lf 548871) (lf 1026927928967725100) (lf 548871) (lf 548871)) (node (lf 128655344124066) (lf 9150611980239078457396) (lf 128655344124066) (lf 128655344124066)) (node (lf 1695823) (lf 8781388847497343172622) (lf 1695823) (lf 1695823)) (lf 2056315)) (node (node (lf 1206980094170578948) (lf 1117010368419266646) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132504104607919) (lf 9395658764) (lf 132504104607919) (lf 132504104607919)) (node (lf 1007707) (lf 90168544067620) (lf 1007707) (lf 1007707)) (lf 3227925)) (node (node (lf 1253513) (lf 8264979098121896673304) (lf 1253513) (lf 1253513)) (node (lf 1414197357364863026) (lf 108863664291910) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 16175128805) (lf 3211601)) (node (node (lf 55528357404707) (lf 8486511165991677591580) (lf 55528357404707) (lf 55528357404707)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (lf 132507192058031) (lf 109960827043851))) (node (node (node (lf 2483101701) (lf 963877534721294388) (lf 2483101701) (lf 2483101701)) (node (lf 15906218125) (lf 1135039060378615872) (lf 15906218125) (lf 15906218125)) (node (lf 1513262256791076936) (lf 9530114062) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980599021)) (node (node (lf 96217938927759) (lf 1135033563021803622) (lf 96217938927759) (lf 96217938927759)) (node (lf 417827) (lf 12013649934) (lf 417827) (lf 417827)) (node (lf 12913288354633530064926) (lf 11811815472) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3391779)) (node (node (lf 1946378253) (lf 8264852999531353325596) (lf 1946378253) (lf 1946378253)) (node (lf 16980074669) (lf 135805524607056) (lf 16980074669) (lf 16980074669)) (lf 1117024664420122824) (lf 3457383)) (node (node (lf 125905424130181) (lf 9150395795362336374814) (lf 125905424130181) (lf 125905424130181)) (node (lf 8412634141899923931268) (lf 6051171644292049518604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 958563) (lf 954870333587488792))) (node (node (node (lf 4764803079) (lf 900827140743299136) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 9298276029010826690656) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 8781442897289941483546) (lf 1761367) (lf 1761367)) (lf 70927023808577)) (node (node (lf 11879456905) (lf 131952939237420) (lf 11879456905) (lf 11879456905)) (node (lf 1564857) (lf 1112496871106445348) (lf 1564857) (lf 1564857)) (node (lf 59930162274341) (lf 1062957272789778500) (lf 59930162274341) (lf 59930162274341)) (lf 3359031)) (node (node (lf 10671595673) (lf 8264925057125391384604) (lf 10671595673) (lf 10671595673)) (node (lf 1135012671294636188) (lf 7231754255613330292744) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 16846282987) (lf 3473779)) (node (node (lf 15503532199) (lf 9298167911833444024360) (lf 15503532199) (lf 15503532199)) (node (lf 44535120453701) (lf 8781388846397831544844) (lf 44535120453701) (lf 44535120453701)) (lf 8121131109) (lf 1116999920441557020))) (node (node (node (lf 9740205152082650513412) (lf 131954818703432) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16040583343) (lf 891787497708085256) (lf 16040583343) (lf 16040583343)) (node (lf 15101239497) (lf 96768029491236) (lf 15101239497) (lf 15101239497)) (lf 3383707)) (node (node (lf 2080579607) (lf 6641530511643681980440) (lf 2080579607) (lf 2080579607)) (node (lf 8120639541) (lf 1112497971423395888) (lf 8120639541) (lf 8120639541)) (node (lf 134706081079493) (lf 129750962896976) (lf 134706081079493) (lf 134706081079493)) (lf 3547567)) (node (node (lf 15101075601) (lf 8486340029205837201436) (lf 15101075601) (lf 15101075601)) (node (lf 12819226783) (lf 8781343808202534502408) (lf 12819226783) (lf 12819226783)) (lf 139104127590573) (lf 3473789)) (node (node (lf 11879653543) (lf 9372062976718496792620) (lf 11879653543) (lf 11879653543)) (node (lf 12175328519692063621130) (lf 1062926485121794060) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 16443547829) (lf 878307491728326696)))) (node (node (node (node (lf 1335429) (lf 1144021519279570988) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 8265042170506912530496) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465167) (lf 792711605111881742) (lf 5436465167) (lf 5436465167)) (lf 8523833435)) (node (node (lf 95118293082253) (lf 1035951072684589152) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 1112518859728715788) (lf 132503030833297) (lf 132503030833297)) (node (lf 8523620443) (lf 8781713118765142343716) (lf 8523620443) (lf 8523620443)) (lf 3473689)) (node (node (lf 50029859676187) (lf 9298023787849274884120) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532059) (lf 1062958375723958342) (lf 1532059) (lf 1532059)) (lf 16175128777) (lf 3227987)) (node (node (lf 55528894308389) (lf 9371954881531346681884) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630403) (lf 8707754990291166740488) (lf 1630403) (lf 1630403)) (lf 9372026984762366017742) (lf 125357412974692))) (node (node (node (lf 4630618117) (lf 131954483036212) (lf 4630618117) (lf 4630618117)) (node (lf 11879686285) (lf 9372081002112122585152) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 129751902421006) (lf 6107603027) (lf 6107603027)) (lf 8658083951)) (node (node (lf 927837190414786694) (lf 139654084452478) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466531) (lf 98416626106394) (lf 1466531) (lf 1466531)) (node (lf 7181475939) (lf 130853695766576) (lf 7181475939) (lf 7181475939)) (lf 3309861)) (node (node (lf 10537361549) (lf 6862945485923151052828) (lf 10537361549) (lf 10537361549)) (node (lf 12953428125) (lf 8590909520) (lf 12953428125) (lf 12953428125)) (lf 1117024664419893416) (lf 3244397)) (node (node (lf 8412526037914533249156) (lf 7379472340983537303592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 78074720927756) (lf 56630687899719) (lf 56630687899719)) (lf 2007251) (lf 1116999920173121560))) (node (node (node (lf 10134560903) (lf 1026927930309902400) (lf 10134560903) (lf 10134560903)) (node (lf 11879702695) (lf 1144050660901109880) (lf 11879702695) (lf 11879702695)) (node (lf 14430134471) (lf 891797393983979546) (lf 14430134471) (lf 14430134471)) (lf 70926889394241)) (node (node (lf 14161207443) (lf 900825488254632000) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 90167940087844) (lf 1466535) (lf 1466535)) (node (lf 13134604253569890156580) (lf 1071965570347958342) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506487)) (node (node (lf 12953313425) (lf 9150368772665060474908) (lf 12953313425) (lf 12953313425)) (node (lf 4362592287) (lf 8707493781512778776584) (lf 4362592287) (lf 4362592287)) (lf 1941613) (lf 3408249)) (node (node (lf 26940786663461) (lf 1144046258022760488) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490512069) (lf 96766418878476) (lf 13490512069) (lf 13490512069)) (lf 8389566549) (lf 878307491057238046))) (node (node (node (lf 110511187435657) (lf 1144024269602144328) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715618958) (lf 135798813491208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16711852185) (lf 107763145932836) (lf 16711852185) (lf 16711852185)) (lf 3326217)) (node (node (lf 10671546515) (lf 8486204919017992585240) (lf 10671546515) (lf 10671546515)) (node (lf 3825541145) (lf 12013928496) (lf 3825541145) (lf 3825541145)) (node (lf 1892455) (lf 15972958318) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 1008911880251736208) (lf 7896071240443822080028) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 70922862583857) (lf 738665111048454152) (lf 70922862583857) (lf 70922862583857)) (lf 9298240007368015970476) (lf 13087408139)) (node (node (lf 101716168319113) (lf 9150593962542034059310) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925325) (lf 130851279847436) (lf 1925325) (lf 1925325)) (lf 974951) (lf 1008913530189774888)))) (node (node (node (node (lf 1597575) (lf 1008913530592428078) (lf 1597575) (lf 1597575)) (node (lf 1450157) (lf 1080981571198697536) (lf 1450157) (lf 1450157)) (node (lf 909391) (lf 7305793436785970806798) (lf 909391) (lf 909391)) (lf 16980598971)) (node (node (lf 918828891648401540) (lf 1144037463741677664) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7084346957107568115856) (lf 76974404853772) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8523620383) (lf 882802289357127728) (lf 8523620383) (lf 8523620383)) (lf 3195163)) (node (node (lf 85232590957988797898440714) (lf 9371954879332323426328) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953542837) (lf 135802974634054) (lf 12953542837) (lf 12953542837)) (lf 16175112393) (lf 3318163)) (node (node (lf 88255274414894044227608610) (lf 1117024659453181980) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 55531042054213) (lf 1062924286098538504) (lf 55531042054213) (lf 55531042054213)) (lf 9372026984762097385646) (lf 138551552508028))) (node (node (node (lf 9463472261) (lf 878307492936286266) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 1144046260170244168) (lf 15906218149) (lf 15906218149)) (node (lf 14430134419) (lf 1062927585975828494) (lf 14430134419) (lf 14430134419)) (lf 140204511772910)) (node (node (lf 9731956877) (lf 864774701003046936) (lf 9731956877) (lf 9731956877)) (node (lf 11363716797751741530148) (lf 10335739930) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15772475619) (lf 8707755023276515573828) (lf 15772475619) (lf 15772475619)) (lf 3522857)) (node (node (lf 2080563215) (lf 8486258964412544385052) (lf 2080563215) (lf 2080563215)) (node (lf 16980025517) (lf 15838666860) (lf 16980025517) (lf 16980025517)) (lf 7315742819) (lf 3211631)) (node (node (lf 2751782947) (lf 9297969753449839362088) (lf 2751782947) (lf 2751782947)) (node (lf 98531217785703672605851654) (lf 6493947545257412608012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023635) (lf 878296495806578716))) (node (node (node (lf 11208351879) (lf 1135014321366990912) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 806222407751811080) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101255893) (lf 1062934181703188506) (lf 15101255893) (lf 15101255893)) (lf 14167680482238152835136)) (node (node (lf 5704458259) (lf 1135017066924834888) (lf 5704458259) (lf 5704458259)) (node (lf 1368215) (lf 16577232932) (lf 1368215) (lf 1368215)) (node (lf 130307497681093) (lf 13288603718) (lf 130307497681093) (lf 130307497681093)) (lf 3440955)) (node (node (lf 12953297049) (lf 8412526031313100505116) (lf 12953297049) (lf 12953297049)) (node (lf 8523341883) (lf 8707502788712033533960) (lf 8523341883) (lf 8523341883)) (lf 1639370194860933164) (lf 3506553)) (node (node (lf 26940786647049) (lf 9297942734051098345516) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512009) (lf 107761535320076) (lf 13490512009) (lf 13490512009)) (lf 16980582645) (lf 1026927928028200990))) (node (node (node (lf 7379454313395251101828) (lf 1035944475614822484) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 16577003528) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711753881) (lf 891802891542118436) (lf 16711753881) (lf 16711753881)) (lf 3260685)) (node (node (lf 14429642887) (lf 6641539518842936737816) (lf 14429642887) (lf 14429642887)) (node (lf 12416622745) (lf 1112497972765573188) (lf 12416622745) (lf 12416622745)) (lf 13208400238163494748198) (lf 3227975)) (node (node (lf 10699552943005363372067) (lf 9298023790048298139676) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1581247) (lf 738665114269679624) (lf 1581247) (lf 1581247)) (lf 69826438324327) (lf 107212988088350)) (node (node (lf 11879653513) (lf 8264979113515059462196) (lf 11879653513) (lf 11879653513)) (node (lf 1794243) (lf 1071933685718958092) (lf 1794243) (lf 1794243)) (lf 2023655) (lf 1116999921246863400))))) (node (node (node (node (node (lf 90119) (lf 900827139401121836) (lf 90119) (lf 90119)) (node (lf 128654538801314) (lf 1080969475765305396) (lf 128654538801314) (lf 128654538801314)) (node (lf 13758931085) (lf 738668409583337486) (lf 13758931085) (lf 13758931085)) (lf 1693419988264583224)) (node (node (lf 122891) (lf 1008923977362178134) (lf 122891) (lf 122891)) (node (lf 1369129474381414440) (lf 882803942651101196) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117015867118911640) (lf 11006509092) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 3244303)) (node (node (lf 10268893321) (lf 6862999526919656341528) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 16577495108) (lf 16711622825) (lf 16711622825)) (lf 15503777959) (lf 3293515)) (node (node (lf 1351717) (lf 9298059818845317169180) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 8707655911099364409352) (lf 12953526449) (lf 12953526449)) (lf 13503584176538181550126) (lf 107214464483380))) (node (node (node (lf 1089541) (lf 878307492533633076) (lf 1089541) (lf 1089541)) (node (lf 15906218149) (lf 1080989267780206656) (lf 15906218149) (lf 15906218149)) (node (lf 16040714383) (lf 8707754993589701623822) (lf 16040714383) (lf 16040714383)) (lf 2072701)) (node (node (lf 9961593105863866925062) (lf 1144039662764933220) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8855301943827363070096) (lf 891811142040076302) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12913153246644708950046) (lf 108863462883376) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3391773)) (node (node (lf 981886983818403986) (lf 6641539521041959993372) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550840477) (lf 129749620490291) (lf 12550840477) (lf 12550840477)) (lf 16712081577) (lf 3457381)) (node (node (lf 99517413531813) (lf 9372080982320913285148) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 9127854088) (lf 125908377247941) (lf 125908377247941)) (lf 16175177905) (lf 878300893584719896))) (node (node (node (lf 13221798021) (lf 131954483085370) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 1117024664016584800) (lf 61026184060967) (lf 61026184060967)) (node (lf 14295916741) (lf 7305703371390492999706) (lf 14295916741) (lf 14295916741)) (lf 70927023841377)) (node (node (lf 9731940489) (lf 131952670801960) (lf 9731940489) (lf 9731940489)) (node (lf 466983) (lf 882795691481915428) (lf 466983) (lf 466983)) (node (lf 55531981545509) (lf 129755526299716) (lf 55531981545509) (lf 55531981545509)) (lf 3391797)) (node (node (lf 10671546511) (lf 1080958479038251036) (lf 10671546511) (lf 10671546511)) (node (lf 1135012671697354908) (lf 1466496) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 16846266603) (lf 3482023)) (node (node (lf 6912598055) (lf 9371810772940340330536) (lf 6912598055) (lf 6912598055)) (node (lf 8486466154191170060422) (lf 7305649320498383061004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224480056518695862450) (lf 1008913529384468508))) (node (node (node (lf 40134926082057) (lf 1026930679290298440) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419407) (lf 882780298319126536) (lf 11745419407) (lf 11745419407)) (node (lf 15101255833) (lf 7231916400593078714404) (lf 15101255833) (lf 15101255833)) (lf 3326211)) (node (node (lf 5704687645) (lf 139654084034686) (lf 5704687645) (lf 5704687645)) (node (lf 4362543157) (lf 882803945067020336) (lf 4362543157) (lf 4362543157)) (node (lf 16443547845) (lf 15972810832) (lf 16443547845) (lf 16443547845)) (lf 3408193)) (node (node (lf 12953264273) (lf 7379535384781250838556) (lf 12953264273) (lf 12953264273)) (node (lf 17114341567) (lf 693629114774667272) (lf 17114341567) (lf 17114341567)) (lf 139104396091597) (lf 3391869)) (node (node (lf 10920724719606218145800) (lf 9371810775139363586092) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646729) (lf 8707754992490189996044) (lf 1646729) (lf 1646729)) (lf 16980549845) (lf 878296496611885096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131954482970668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 9150620987438333214772) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 738668412804562958) (lf 5436465223) (lf 5436465223)) (lf 8523849851)) (node (node (lf 1206988890263601156) (lf 1135024766928781398) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 132503030849681) (lf 12013633548) (lf 132503030849681) (lf 132503030849681)) (node (lf 745499) (lf 129753378816036) (lf 745499) (lf 745499)) (lf 3375385)) (node (node (lf 1515673) (lf 9150422813661565763608) (lf 1515673) (lf 1515673)) (node (lf 11585104751532957909018) (lf 135802974240838) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16711999717) (lf 3244369)) (node (node (lf 55528894275619) (lf 1080987066340999196) (lf 55528894275619) (lf 55528894275619)) (node (lf 680003) (lf 882780302345797640) (lf 680003) (lf 680003)) (lf 140203907735759) (lf 109964250185800))) (node (node (node (lf 4630585349) (lf 1008913530995081268) (lf 4630585349) (lf 4630585349)) (node (lf 11879686309) (lf 1144046259633373248) (lf 11879686309) (lf 11879686309)) (node (lf 184723389923400) (lf 1062927584633421838) (lf 184723389923400) (lf 184723389923400)) (lf 16980549869)) (node (node (lf 113811198713999) (lf 1144040762276560998) (lf 113811198713999) (lf 113811198713999)) (node (lf 417811) (lf 16577052686) (lf 417811) (lf 417811)) (node (lf 1843297) (lf 1062946276331094064) (lf 1843297) (lf 1843297)) (lf 3457315)) (node (node (lf 156132597514252) (lf 8486213928416270598172) (lf 156132597514252) (lf 156132597514252)) (node (lf 16980074653) (lf 130853897093200) (lf 16980074653) (lf 16980074653)) (lf 1117024664420122792) (lf 3539303)) (node (node (lf 6641602578041397330052) (lf 9297969747952281223198) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 7231763265011608305676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 111830139851395718072385586) (lf 1008913529116033048))) (node (node (node (lf 1543626759) (lf 954870336271843392) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 9372063005305799114848) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151175) (lf 7305793443383040573466) (lf 5839151175) (lf 5839151175)) (lf 70927023611969)) (node (node (lf 792713258540826760) (lf 1144008873016803372) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515671) (lf 891811143516471332) (lf 1515671) (lf 1515671)) (node (lf 64328208785445) (lf 1071964472044535876) (lf 64328208785445) (lf 64328208785445)) (lf 3408183)) (node (node (lf 10671595665) (lf 8412499009715336232988) (lf 10671595665) (lf 10671595665)) (node (lf 1564735) (lf 7305541231908302716936) (lf 1564735) (lf 1564735)) (lf 1958123) (lf 3539315)) (node (node (lf 15503581351) (lf 9371954888128416448552) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 738667313292935180) (lf 40136939708425) (lf 40136939708425)) (lf 8121131093) (lf 1135014318951071772))) (node (node (node (lf 9740205152083657170950) (lf 1117002671837872200) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16040452239) (lf 891811141637423112) (lf 16040452239) (lf 16040452239)) (node (lf 16711950549) (lf 8781442902787499622436) (lf 16711950549) (lf 16711950549)) (lf 3178761)) (node (node (lf 1677910023) (lf 6862891440528599253016) (lf 1677910023) (lf 1677910023)) (node (lf 4362543145) (lf 98418102501424) (lf 4362543145) (lf 4362543145)) (node (lf 134706081079461) (lf 130850474541136) (lf 134706081079461) (lf 134706081079461)) (lf 3178821)) (node (node (lf 864778000343957648) (lf 9150422815860589019164) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 17114325167) (lf 6493992579054663139336) (lf 17114325167) (lf 17114325167)) (lf 9298240007368016167116) (lf 3539325)) (node (node (lf 11342766217) (lf 9372080991117006307372) (lf 11342766217) (lf 11342766217)) (node (lf 1695949) (lf 1071933684510752780) (lf 1695949) (lf 1695949)) (lf 16443416757) (lf 900827139132686376)))) (node (node (node (node (lf 1597573) (lf 878307492130979886) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1080973874617188416) (lf 59926403915789) (lf 59926403915789)) (node (lf 647239) (lf 96766553096206) (lf 647239) (lf 647239)) (lf 17114833147)) (node (node (lf 112711552868493) (lf 131956429316192) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751733905) (lf 1071955127001006092) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510305311) (lf 1062939680603734052) (lf 6510305311) (lf 6510305311)) (lf 3490073)) (node (node (lf 32437673615379) (lf 9371810764144247308312) (lf 32437673615379) (lf 32437673615379)) (node (lf 2056379) (lf 1112518863621029958) (lf 2056379) (lf 2056379)) (lf 16175128745) (lf 3490135)) (node (node (lf 55528894341157) (lf 8486529180390187106332) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728707) (lf 8781541966586139164680) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710) (lf 126456924602470))) (node (node (node (lf 303109) (lf 1116999922052169780) (lf 303109) (lf 303109)) (node (lf 15906250925) (lf 9298167929425630068808) (lf 15906250925) (lf 15906250925)) (node (lf 102157552558725185994768402) (lf 130851414065166) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 8658083903)) (node (node (lf 927837191354318991) (lf 1135043458626453624) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1466515) (lf 135800021450778) (lf 1466515) (lf 1466515)) (node (lf 6778806307) (lf 11812208688) (lf 6778806307) (lf 6778806307)) (lf 3375401)) (node (node (lf 1286285) (lf 7084306414808068325404) (lf 1286285) (lf 1286285)) (node (lf 16980123821) (lf 16576938064) (lf 16980123821) (lf 16980123821)) (lf 1117024664285675688) (lf 3309933)) (node (node (lf 8412526040113556504708) (lf 9371720700947792756776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56629748359175) (lf 8707502790911056789516) (lf 56629748359175) (lf 56629748359175)) (lf 2007219) (lf 1135014318682636312))) (node (node (node (lf 11208302727) (lf 1035935129564659776) (lf 11208302727) (lf 11208302727)) (node (lf 12819243183) (lf 1144052859924365436) (lf 12819243183) (lf 12819243183)) (node (lf 14430134423) (lf 108861986488346) (lf 14430134423) (lf 14430134423)) (lf 70926620958785)) (node (node (lf 14161240211) (lf 131954281414720) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 135800692539428) (lf 1564839) (lf 1564839)) (node (lf 15906676963) (lf 108860241739846) (lf 15906676963) (lf 15906676963)) (lf 3522871)) (node (node (lf 15100797073) (lf 9297942725255005323292) (lf 15100797073) (lf 15100797073)) (node (lf 8523358271) (lf 630578723212591112) (lf 8523358271) (lf 8523358271)) (lf 68726792478821) (lf 3424633)) (node (node (lf 22542605918217) (lf 9298275998224501112872) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512069) (lf 8707655913298387664908) (lf 13490512069) (lf 13490512069)) (lf 8389566517) (lf 954870333990141982))) (node (node (node (lf 110512261177481) (lf 963886881576763476) (lf 110512261177481) (lf 110512261177481)) (node (lf 1450033) (lf 9127223304) (lf 1450033) (lf 1450033)) (node (lf 16711950537) (lf 8707745998485074772004) (lf 16711950537) (lf 16711950537)) (lf 3178765)) (node (node (lf 14429642899) (lf 1080949682676662296) (lf 14429642899) (lf 14429642899)) (node (lf 8120639529) (lf 11812134960) (lf 8120639529) (lf 8120639529)) (lf 61029808365639) (lf 3342661)) (node (node (lf 1008911880251703440) (lf 8265006121918684200988) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1441187619047669808) (lf 90169080578056) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 9298226494919463764140) (lf 107215269134347)) (node (node (lf 12416524453) (lf 1144046258425413678) (lf 12416524453) (lf 12416524453)) (node (lf 1695939) (lf 9396289548) (lf 1695939) (lf 1695939)) (lf 974935) (lf 1026927928699289640)))) (node (node (node (node (lf 1335443) (lf 1026927929101942830) (lf 1335443) (lf 1335443)) (node (lf 11879686285) (lf 1080987068756918336) (lf 11879686285) (lf 11879686285)) (node (lf 647183) (lf 882783597659455502) (lf 647183) (lf 647183)) (lf 17114816747)) (node (node (lf 918828892453732493) (lf 1035953271707844708) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8855301943827497320616) (lf 135799082319884) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107619359) (lf 107763951239216) (lf 6107619359) (lf 6107619359)) (lf 3244315)) (node (node (lf 85232590957989897410068490) (lf 1144046256949018648) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542829) (lf 655411) (lf 12953542829) (lf 12953542829)) (lf 16175112361) (lf 3342687)) (node (node (lf 88255274378863047984037892) (lf 1135039057962696732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953868501719538221060) (lf 1071931485487497224) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9372022478413690945710) (lf 139651064135806))) (node (node (node (lf 11074084997) (lf 900827140340645946) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 9298276015816687157320) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 6493992588950267789338) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1148555360443678910)) (node (node (lf 97316511015053) (lf 900803498022076440) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622757) (lf 16577151002) (lf 12416622757) (lf 12416622757)) (node (lf 8634112179769926238370) (lf 8781541999571487998020) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391789)) (node (node (lf 4228112399) (lf 1080956280014962716) (lf 4228112399) (lf 4228112399)) (node (lf 16980025501) (lf 16577822828) (lf 16980025501) (lf 16980025501)) (lf 7449960547) (lf 3260783)) (node (node (lf 3154452519) (lf 9371756729744811786280) (lf 3154452519) (lf 3154452519)) (node (lf 98531217821735768159698950) (lf 7231817308207136849932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056419) (lf 878300893853155356))) (node (node (node (lf 13355835527) (lf 1144021520621748288) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 1112467182413004808) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711868629) (lf 1071941381092147226) (lf 16711868629) (lf 16711868629)) (lf 3162371)) (node (node (lf 5704491027) (lf 1144024266179592264) (lf 5704491027) (lf 5704491027)) (node (lf 2023591) (lf 1062947929356861476) (lf 2023591) (lf 2023591)) (node (lf 130307497681061) (lf 8781713137456840015942) (lf 130307497681061) (lf 130307497681061)) (lf 3506491)) (node (node (lf 15100780697) (lf 8486313007608072929308) (lf 15100780697) (lf 15100780697)) (node (lf 4228243487) (lf 639585922467348488) (lf 4228243487) (lf 4228243487)) (lf 1639378441399517228) (lf 3539321)) (node (node (lf 31338833158153) (lf 7379508371979579588652) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512009) (lf 8707745985290935238668) (lf 13490512009) (lf 13490512009)) (lf 16712114405) (lf 131954482855966))) (node (node (node (lf 7379454317793297612932) (lf 131955624009812) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 35737416605737) (lf 98415418540040) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008923978503880856) (lf 108862657576996) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3293453)) (node (node (lf 7895918115861830975622) (lf 6862900447727854010392) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622837) (lf 135802840023108) (lf 16711622837) (lf 16711622837)) (lf 16040911075) (lf 3162443)) (node (node (lf 1351843) (lf 9371810766343270563868) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 7231916385199915925512) (lf 12953575601) (lf 12953575601)) (lf 61030076833839) (lf 107213659177000)) (node (node (lf 12416524425) (lf 8412553066105004310580) (lf 12416524425) (lf 12416524425)) (node (lf 1925315) (lf 84671925010446) (lf 1925315) (lf 1925315)) (lf 2023639) (lf 1135014319756378152))))) (node (node (node (node (node (lf 155655) (lf 954870334929666092) (lf 155655) (lf 155655)) (node (lf 128655344124076) (lf 9298023803242437673012) (lf 128655344124076) (lf 128655344124076)) (node (lf 15906480269) (lf 90169483231246) (lf 15906480269) (lf 15906480269)) (lf 2040053)) (node (node (lf 221195) (lf 1026938375871692886) (lf 221195) (lf 221195)) (node (lf 106114751783085) (lf 1112496869495832588) (lf 106114751783085) (lf 106114751783085)) (node (lf 1794139) (lf 1062939679261327396) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 1253527) (lf 7822257240352062128152) (lf 1253527) (lf 1253527)) (node (lf 9150449853405299277976) (lf 1112519962998456388) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 131407143297191) (lf 3342667)) (node (node (lf 24741763391523) (lf 1080980469271134236) (lf 24741763391523) (lf 24741763391523)) (node (lf 1597507) (lf 8781442887394336833544) (lf 1597507) (lf 1597507)) (lf 140203907735787) (lf 107214867136570))) (node (node (node (lf 872488965) (lf 900827139937992756) (lf 872488965) (lf 872488965)) (node (lf 1417357) (lf 1080990367291850816) (lf 1417357) (lf 1417357)) (node (lf 130855776862350) (lf 8781541969884674048014) (lf 130855776862350) (lf 130855776862350)) (lf 1711438235534573684)) (node (node (lf 9961593105864873598986) (lf 131956831969382) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 434227) (lf 98415820800014) (lf 434227) (lf 434227)) (node (lf 12913288357932333383710) (lf 8707755012281399296048) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3490077)) (node (node (lf 981886983952621714) (lf 6862900449926877265948) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16980074677) (lf 129754385449040) (lf 16980074677) (lf 16980074677)) (lf 16174882985) (lf 3359079)) (node (node (lf 99517145063557) (lf 6862999530218191224862) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172896167502018) (lf 1062924287440945160) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507124990128) (lf 878307490654584856))) (node (node (node (lf 1105927) (lf 1116999922454822970) (lf 1105927) (lf 1105927)) (node (lf 34637904994319) (lf 1135039062526099552) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443416773) (lf 792718202181648410) (lf 16443416773) (lf 16443416773)) (lf 70927023841345)) (node (node (lf 97316510998665) (lf 864785696119324716) (lf 97316510998665) (lf 97316510998665)) (node (lf 417831) (lf 882803944261713956) (lf 417831) (lf 417831)) (node (lf 64328745918533) (lf 130855037943876) (lf 64328745918533) (lf 64328745918533)) (lf 3473717)) (node (node (lf 12819095695) (lf 6641611578635998052380) (lf 12819095695) (lf 12819095695)) (node (lf 1135012671697289372) (lf 1048695) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 1941739) (lf 3359091)) (node (node (lf 11342766243) (lf 1080987067146305576) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 738667310071709708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007157) (lf 1026927927893983260))) (node (node (node (lf 9740061028098481635332) (lf 1035937878545055816) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452263) (lf 882803942382665736) (lf 16040452263) (lf 16040452263)) (node (lf 16711868617) (lf 7305703376888051138596) (lf 16711868617) (lf 16711868617)) (lf 3514795)) (node (node (lf 10182981046451145162756) (lf 5829873772398985314328) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 3825639465) (lf 1112496871911751728) (lf 3825639465) (lf 3825639465)) (node (lf 16443547813) (lf 1048656) (lf 16443547813) (lf 16443547813)) (lf 3440961)) (node (node (lf 15100747921) (lf 8264979100320919928860) (lf 15100747921) (lf 15100747921)) (node (lf 12819325103) (lf 84671522357256) (lf 12819325103) (lf 12819325103)) (lf 139104396091565) (lf 3416479)) (node (node (lf 97318121824421) (lf 1144046258291195948) (lf 97318121824421) (lf 97318121824421)) (node (lf 876623) (lf 891789700623810572) (lf 876623) (lf 876623)) (lf 16980549813) (lf 878300894658461736)))) (node (node (node (node (lf 1106053) (lf 1116999921515298860) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 9298276004821570879540) (lf 26941055082509) (lf 26941055082509)) (node (lf 663631) (lf 7231916388498450808846) (lf 663631) (lf 663631)) (lf 8389615707)) (node (node (lf 1206988891270258698) (lf 1144031966183538774) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 106114751766673) (lf 9396215820) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569883) (lf 130852890460196) (lf 14698569883) (lf 14698569883)) (lf 3408153)) (node (node (lf 17044376608787) (lf 9297996766251510611992) (lf 17044376608787) (lf 17044376608787)) (node (lf 1564859) (lf 13288128563) (lf 1564859) (lf 1564859)) (lf 15504023721) (lf 3293521)) (node (node (lf 29140078370853) (lf 9150593952646429409308) (lf 29140078370853) (lf 29140078370853)) (node (lf 811075) (lf 891787498379329544) (lf 811075) (lf 811075)) (lf 140203907735727) (lf 116561319952468))) (node (node (node (lf 106501) (lf 1026927929504596020) (lf 106501) (lf 106501)) (node (lf 97318390243469) (lf 9298276011418640646208) (lf 97318390243469) (lf 97318390243469)) (node (lf 184724396580942) (lf 1071934784022380558) (lf 184724396580942) (lf 184724396580942)) (lf 139105000128748)) (node (node (lf 783713206245908614) (lf 136355549569144) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1482931) (lf 98415821193230) (lf 1482931) (lf 1482931)) (node (lf 8657838161) (lf 1071953475720052784) (lf 8657838161) (lf 8657838161)) (lf 3522851)) (node (node (lf 10537361549) (lf 6420223628153316507676) (lf 10537361549) (lf 10537361549)) (node (lf 12953493677) (lf 8590590003) (lf 12953493677) (lf 12953493677)) (lf 1080990369708572840) (lf 3178861)) (node (node (lf 8412526040113757855906) (lf 1080973872335487006) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 7305550241306580729868) (lf 1630279) (lf 1630279)) (lf 2023669) (lf 1026927927625547800))) (node (node (node (lf 4764852231) (lf 963877535526600768) (lf 4764852231) (lf 4764852231)) (node (lf 61027123585039) (lf 9372081019704308629600) (lf 61027123585039) (lf 61027123585039)) (node (lf 5839052823) (lf 882790194729222170) (lf 5839052823) (lf 5839052823)) (lf 70926889590881)) (node (node (lf 221203) (lf 131953073455150) (lf 221203) (lf 221203)) (node (lf 2023609) (lf 90165322604580) (lf 2023609) (lf 2023609)) (node (lf 13134604257418382426180) (lf 13288210502) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424567)) (node (node (lf 10671562897) (lf 8486285986010308657180) (lf 10671562897) (lf 10671562897)) (node (lf 4362592315) (lf 630578719991365640) (lf 4362592315) (lf 4362592315)) (lf 1925347) (lf 3252619)) (node (node (lf 8486285992611741450374) (lf 9371972902526925963304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 7231916387398939181068) (lf 44535120453641) (lf 44535120453641)) (lf 8121131061) (lf 1144021518205829148))) (node (node (node (lf 9740205152083657170948) (lf 1135017070347386952) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403384938639) (lf 1112497968739041288) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101239449) (lf 7305793448880598712356) (lf 15101239449) (lf 15101239449)) (lf 3211529)) (node (node (lf 5838675991) (lf 7084252369413516525592) (lf 5838675991) (lf 5838675991)) (node (lf 4362543129) (lf 135801497845808) (lf 4362543129) (lf 4362543129)) (node (lf 130307497435301) (lf 130857722298476) (lf 130307497435301) (lf 130307497435301)) (lf 3195205)) (node (node (lf 1008893188419813520) (lf 9297996768450533867548) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 17114325151) (lf 7231862342004387381256) (lf 17114325151) (lf 17114325151)) (lf 9298240007368016167084) (lf 3383707)) (node (node (lf 101716705222821) (lf 9150395804158429397038) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679555) (lf 76974404534284) (lf 1679555) (lf 1679555)) (lf 991351) (lf 954870334661230632)))) (node (node (node (node (lf 1204359) (lf 900827139535339566) (lf 1204359) (lf 1204359)) (node (lf 1351139265060642852) (lf 9298059838636526469184) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 7449731143) (lf 8707655914397899292686) (lf 7449731143) (lf 7449731143)) (lf 16980599019)) (node (node (lf 774704907479523460) (lf 1117015865977405536) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132503030800529) (lf 76974404296716) (lf 132503030800529) (lf 132503030800529)) (node (lf 8523620439) (lf 1071946879858491428) (lf 8523620439) (lf 8523620439)) (lf 3522841)) (node (node (lf 50031738740763) (lf 9371846792941266337816) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 1071965574978715718) (lf 16845856923) (lf 16845856923)) (lf 16711999657) (lf 3162463)) (node (node (lf 55528894275589) (lf 9298185919634883772444) (lf 55528894275589) (lf 55528894275589)) (node (lf 1859779) (lf 891787501600555016) (lf 1859779) (lf 1859779)) (lf 8855513644349823500462) (lf 16107724944))) (node (node (node (lf 565253) (lf 1135014320561684532) (lf 565253) (lf 565253)) (node (lf 130304007577741) (lf 9371954905720602493000) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 9530507278) (lf 14430150867) (lf 14430150867)) (lf 8523833455)) (node (node (lf 927837191354310790) (lf 1144050657881211000) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 10335182874) (lf 1482805) (lf 1482805)) (node (lf 7181492323) (lf 8781713125362212110384) (lf 7181492323) (lf 7181492323)) (lf 3408169)) (node (node (lf 1302559) (lf 7379454319987958022172) (lf 1302559) (lf 1302559)) (node (lf 16980123805) (lf 15838576691) (lf 16980123805) (lf 16980123805)) (lf 1925227) (lf 3342701)) (node (node (lf 8412526040113757855876) (lf 6862999535715749363752) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 8781289767206029213708) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2056439) (lf 1144021517937393688))) (node (node (node (lf 13355786375) (lf 131954483134528) (lf 13355786375) (lf 13355786375)) (node (lf 11879702671) (lf 9372081032898448162936) (lf 11879702671) (lf 11879702671)) (node (lf 14430036119) (lf 8707755000186771390490) (lf 14430036119) (lf 14430036119)) (lf 14167680482238421467232)) (node (node (lf 945853788618670227) (lf 131954818285640) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1564823) (lf 11006271524) (lf 1564823) (lf 1564823)) (node (lf 15369789637) (lf 129755660517446) (lf 15369789637) (lf 15369789637)) (lf 3359035)) (node (node (lf 15101075615) (lf 9371729701549977747484) (lf 15101075615) (lf 15101075615)) (node (lf 4228341807) (lf 6493893499862860808200) (lf 4228341807) (lf 4228341807)) (lf 59930565189677) (lf 3449251)) (node (node (lf 26940786663433) (lf 9372062974519473537064) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 7305793435686459179020) (lf 110514274869385) (lf 110514274869385)) (lf 7852564565) (lf 963877533244899358))) (node (node (node (lf 6198790635083801870468) (lf 1008922877850550356) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189365801) (lf 12013600776) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101141145) (lf 8781532974780047196196) (lf 15101141145) (lf 15101141145)) (lf 3195149)) (node (node (lf 10671546503) (lf 9150287705672744402968) (lf 10671546503) (lf 10671546503)) (node (lf 8120639513) (lf 16577331248) (lf 8120639513) (lf 8120639513)) (lf 61029808136231) (lf 3162439)) (node (node (lf 1008911880117485712) (lf 1080969474154692636) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1441222253865320504) (lf 8707601867903835865096) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 9298240007367613317292) (lf 107212585435160)) (node (node (lf 11342749833) (lf 9298276001523035996206) (lf 11342749833) (lf 11342749833)) (node (lf 1794255) (lf 8781713105571002810380) (lf 1794255) (lf 1794255)) (lf 2040055) (lf 1035935127954047016)))) (node (node (node (node (lf 1597587) (lf 131954482987054) (lf 1597587) (lf 1597587)) (node (lf 15906250925) (lf 9150593972437638709312) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 107761669537806) (lf 7449731087) (lf 7449731087)) (lf 17114816731)) (node (node (lf 918828892453707908) (lf 131956697751652) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8855234388183685070992) (lf 806234502782550030) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8523571231) (lf 8707746005082144538672) (lf 8523571231) (lf 8523571231)) (lf 3277083)) (node (node (lf 837756402579759250) (lf 9298275989428408090648) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953542813) (lf 1466448) (lf 12953542813) (lf 12953542813)) (lf 16711983305) (lf 3514795)) (node (node (lf 88255274414894044227608580) (lf 1144046257217454108) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11953940559313576148996) (lf 74775381278728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16175194349) (lf 878287699444989976))) (node (node (node (lf 13221568645) (lf 954870335869190202) (lf 13221568645) (lf 13221568645)) (node (lf 15906218125) (lf 9372062992111659581512) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 7231862351899992031258) (lf 1744981) (lf 1744981)) (lf 140204511772862)) (node (node (lf 9731956873) (lf 131951865495580) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025317) (lf 1062947928685772826) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876069) (lf 891820486949388356) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 10671579287) (lf 9150341751067296202780) (lf 10671579287) (lf 10671579287)) (node (lf 16979959965) (lf 15972810803) (lf 16979959965) (lf 16979959965)) (lf 8255299691) (lf 3285391)) (node (node (lf 6912548903) (lf 8265006128515753967656) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 84671790792716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 2056403) (lf 878307490923020316))) (node (node (node (lf 13355901063) (lf 954873085252239432) (lf 13355901063) (lf 13355901063)) (node (lf 105015240155279) (lf 806229004821676040) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150809) (lf 129752707727386) (lf 14430150809) (lf 14430150809)) (lf 3195139)) (node (node (lf 3557007385) (lf 131956428898400) (lf 3557007385) (lf 3557007385)) (node (lf 2023575) (lf 1071946879254511652) (lf 2023575) (lf 2023575)) (node (lf 16443613413) (lf 1062958372301406278) (lf 16443613413) (lf 16443613413)) (lf 3522875)) (node (node (lf 12953297041) (lf 1080962877084827676) (lf 12953297041) (lf 12953297041)) (node (lf 8523341855) (lf 6493947543058389352456) (lf 8523341855) (lf 8523341855)) (lf 139104396091627) (lf 3187075)) (node (node (lf 31339370061833) (lf 1080969475228434476) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646789) (lf 8781532961585907662860) (lf 1646789) (lf 1646789)) (lf 16712114389) (lf 1116999920575774750))) (node (node (node (lf 7379454317793767399558) (lf 1117009268907638868) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11215908654132681343016) (lf 806222408020246540) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1117015867253227672) (lf 8707755005684329529380) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3326221)) (node (node (lf 1253401) (lf 8264852997332330070040) (lf 1253401) (lf 1253401)) (node (lf 12953526441) (lf 13153894451) (lf 12953526441) (lf 12953526441)) (lf 15504007367) (lf 3195211)) (node (node (lf 15235063971) (lf 8265042150715703230492) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 7305703361494888349704) (lf 12953526449) (lf 12953526449)) (lf 13503584176538450182222) (lf 107213927612460)) (node (node (lf 6789194545579406164104) (lf 8486340042399976734772) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925339) (lf 6493992582353198022670) (lf 1925339) (lf 1925339)) (lf 2039929) (lf 1144021519011135528))))))
set_option maxRecDepth 524288 in
private def p26320 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e37e83ea85931b4c16446cd8da20b22357c6cf05911ab636682c882f71ab40bd46a98d5205ea355c6af02f5197e355817a801b197c00646658cca0032330c6610019197632e800c9a3310640428d189b3300fc1d54d4b8bf2352a6a4c3911b3135062fc8d40878f0e4c1e343bf87260efa31ec5f90c7910f61ca843c87530e441d446418bf2190206bc2b501ad33f62fd8cfc8a1317ec2844cfb8bb233ea1e2c39307890f061c983c0897b0e5c25e43a787220e9a1d6c39107590eae1c883aa9a37108468d44598bfa1162137c42504dd34061128d488e7f0e44680473d818601742118d208e33160c253873d0e7e1c6234cc0830d3138de10c8d469c6b1bbc3374e33843206c2714c3891c520e72718c1f1036138be21084008e831c6c3a044e589ae13942e24e2d8c66160a715c2410b0138a607080689c23032c1f28e10814b013c042838b0cde1a0c37c806900d6028c05283b901de0d740de86be9c4f00cc10a84cb0cc53896042866f0d0601a405180ff026e05ba70fc0531c3d388e1be8261054538860e884f30a5d38660418e189c3f01541704e1d8a72160a35fcdb700d20bcc68e425185921b3c3ab86bf04a135366a681e08e671ccc2ad4e1b8076026270bc3cb0066385c21646738dc219ca70cc02f1c2a385e3858677011538561e7842c9c2712bc2174e11821602060fd807f80fe003c0404e0f8a9a09641024e0d809636da0dbc1f505c106be0db8013035d09be02d826f0165379620a8de49c1707f417046d585921bac36a469b8ec21a6a6efc54f1bbd3826170805b04ca02da703c66f0cef1d8433b4e05872201141d54e0390a2217432488589c03163c6e64dff8c3e341269acd35050927564ea89cb0c9227626fec26905c137ee136854d040937e62a885c49bef05f41044df58a9a081a6dac54d1b691d263a485ac9bd700640d8473184da15346f5406f8e621d84385406d80de0004036468b8e9e1a2a6f9c17d036537c62a8854f0b8937be1368dce9bdb152c2a485c49bd7082c00c80b69bd30e4401f83e10755379e00c820a9bcb103c20d8cd29bc7007c2004de1861208226efc18304151ee63dc81530f7d37460208dd09bbb0e5c2e24ddb8a9a37661118d469baf04bc04c83f10241375600881249b9701040be8dca8cff1b8433f4dd3803202ca6e8c223013d373e2a685989b9b153410580210801372e11181ac9b9309b42a68d469b8f014405c80b09b8b0e44202804309d20eaa6e1c051017e02c26e0c54d041536fe013808c9b7b0f9c6d24dbb87e609940c082049b730fcc1f685010b46165a6c1c0c304c602ca34cc08d0cea1d7c34c812b1b0536de013806a8d3f1cfc34f4db582fa082a6d9c05707ae0f0a6d8c5c5062a188a6d7c2211b5b05f40d84da59b4a02326d5c22d053536a61f78da7856a0acc0114da59a1215726d1c50107aa0f0a6d0c26d01651b0e38d86c29afb00cc6be4d9f828a051c1704cf5837e33d26cec02f012234242ad47358e361cd26cdc405013d366602283ac8c7717e431d4d978b1a161c2004d618bf20da46b04d9580d21a06340875f0cd91c1e38383ea9b271bbc3854d918066363e046842b1b1b19fc37087108ce31d3c3384d8b8d0636263b087309b0f1494241430d855204441864d85891a04e408c4d83819e04626c0cd7b01191bbe3b086ee9aff343433a4d7d81160e746bdc67f0dc21bd26bcc6fb0e9e1a126bbc7170ebe1c223b6c5f319e91ba637486eb0ed91b5e3b786d69aeb1b941ba4d7389aa171231fc5f90c7e0b5c22c4d71821601e26b7c10b02e135b62f185610c5d358e2f782eb1ac535ae1b685969a3b07841648d1d0d691b262f382c08cd319a43644d698bf2185431d46cb85921814365876f0ea11ae63a286b89acf1b9c3aac7570ea9359635c87450eb1358e30282bb0d8a1d4a3a3c3750d231a44081472b8e8a1caa335c66b0e8e16b2362c7670d893586310863e9abf19ac36582c88e4f1dbc3934d5d8592347434646918d221d5c373469385e6079408186b90e8a1a4a6adc5eb05811b8e37183749ab30f946abc10b00f91a561e58a6c8ccf199c34a4b6f96e60f2c5b74d55856217e431085c485830abc1604d538c220c2a6a8c3e500f5353e0c881e09a9b1c9c3b786b49a97185431e4b4f969e2d2c1e58b4c9a93151c6a3c17d040935165148a510c8e294a6a1c043013135061b2863e9a7f08f4203804101351cce39986f18e9e1bc2680c0431a010f0e1c983c29a7b010c202809a9a7708bc04d4d398062083c0468d37850234d633b87610d81340e05880b300f601e407c836b0606340a699c2590b2d198e04686790cc61bc41cf4d318712132c1cf4d2f8712132c01c839e9a5b08ac2b84d2b8de61ace38d86b286230c440a1811e9a53092c691408d81060232693c03903b60f34692c04b00d5348e04280a49a43095c0594d1f8032004c0fd807a8def1d7c37b4d1d8ede1b2a68dc021003214041e14d19809e029268bc1f700f534561b78d138c2a3412688c6751a1f1d7c3404105820a0b82686c75f0d31342e34d87610d05342639a871b0cf9341e1a7830b85520c2a682c5f90c7d340e2fd81cb05c106ae21280b68347068c0d580229a0310141d54cff8bf2164467ec1cd0a1133ee1728cf9854e065415d4cf783f207ac1704cf5896213e2300c5ef0c01) (q (ReplayFast.packedGroup 6 0x19cc38846fb8df61c32684c0270ab634240464f4b9b1a0232742c0cf1d091b7e36f872c9e93005c03e4edb8d121c1a726c54d1db51b4672686d09e8f00240354f4587d6046a71ac3cd005a38d279ec2111e793d0e27083df0e7d3d062038eac9e7b14e479e8f229a5734ac0ce4f3f817a087412b809b01660fcc00c82049c6b349c2658e349e7b1cd436843a38072132c1d14f3b809e10640514f3988ae0f0279bc6d706153cd60e88f3387ca01fa753c3e31d4d3cc612580a68eaf108c02b83c30eae0f02694c41f1a513cbe1758602823304dc08c4f2d87b23aaa334c669057508de11b809a89d7124424784db89b613ac2e24f2b8b021d043434f2989d206ca793c21d01353c9620d85809e47132c7804f2183a20662705c1ed1c153c7e1cd88529e3b169c29a4dfd84ca37f278dc66f0cee392a78cc25704153c5e2748d489e2b14e42c04f13882a0eea788c05900b60b826a6c1bf1a9a1c7a787c01903653c366af86b503c93c2e2cc850b0b3938be1c98e2e9e1313841d34f0780c20b82782c547043e16942b84f03814634440454f018a72156a719c17d1c653bfe02480689dfb35ec0454efb840a08240e4836704e53bce2038ef29df300ec06280989def14042974ef5880e08f4020809e9de708ac04f4ef184560272777c20f01193bb60c184bc8d3304e434c4ee19dc23462040c0cb010139d601e8e749dd7094c1024ee9883a04e40534ee79abe1a340814ee5817e10941378d9f1b853b8e05f80511b4310946d0416f895a05ba6c1c4251b0535ee6bd839e9dc31a0c33b808c8e4b033c09587249dbf0eec12084f30b2d3b762a2854302113b6e136820a9db312fc1cf4ed789220c640924ed583a201aa769c21f0ae113be20184ee9da30904722c5410842167c7224eb1883a3ac2767c41d1c7105fe0bf84ff09793b3600e81b09c5f150471744ef89de3812759c20f03b63acc7064d799af23462765c22503613b2610781db1d8f36fc7038db6870b151c10f820482ef017421180c30ee202cc12d8d9f070a04340bb4ec5841a0232761c141016d3b0624785c49c77030c71d826304de051c0a28d9f19ee0e141514ebf84da340275ec04b004e19d433c86f70ce21bc41dd8e0d073e0e7475dc4b1037e13e42eb8eb98e521c4c2684eb78256397275ac20f1a4e3ace7038dbe9d6304e40514e57841e36fc6888e569d5f101c01d80c51d5b08ac04d4dc7884a371a755c4211a053aa61128e7f82fa07dc73f4ea7880613846cc4ea59a223462751c5471d43087c73c4e9f8cee0242739c03f1ce53a761208d389d3719d40484e9983b634e274bc0b3029a02da74ac3690c4218f26b9c4df1ae51bfe26887230dfd1cae1f683f90ae11b3639586cc9d2702c402c82e09d23107c72b4e8f819e3a36341869b0e490fae34f83ea9d1715042cf85709d13123408d4e8784ae3402742c48d0e0e1a8408c4109888a111c2e2410582120412741c3c91ae13a060c8839e9cff00f473ec4e3036139ee1208d009cf3100c2d284e10ae139de020822f012d39d60fb80769ce70f5c02b807881ef07d418340f385c203cc07b80229ce3343c0514e6f83a20a8a736c0c9043a39b4009809682f713040bd4e6d843a383a735cd610b3939a628083be9ccf0eac1d484450bd2135c2e24e659a46398e34386c30501398606b80228d3b081410381790612198434e811a9cbf19943834e359c6a0e7a72ec0cf0231396e0208e5a9cb3032472c4e5b8446025a6a1c4051a85396610e8d3c9caf01246944e3d82fe38f272ac0570dc1394e1208e369ca3004c1024e4f82761b52726c7410b01392e013808a9c931534723c4211c8b14042cb4e438092028a720c2131b7d38fe1098e189c7b136427e84bc9c77030c1318425016938e60248d229c4f0fe410246e98dd2189a281c42300ba02da0e7c503039d3866017808c9c2b02340008d229bdf3584280859c9b4707dc03e417b82f61b326cec24b1a31361609c8725000e028a6bec5390496160a6b1c3d90785340e28083c299eb0174370477188460174058476f809219d46878d228ecf123434c476586121cc621287308ec305ec37f475f819e04a439246bf804e1afa3abc0511a051d3e0418d7c8e9b020c6ce46638066198a34cc02f0d311d2e2068e188e93103470a47458b9e358a39cc3891c4d1c960438d848e3f17cc67a44fb8be613ea27cc5f309f10e761c4839c87430e241d043a387120e8a1cfc389073d180e2f786028c0b17bc30244518bea11421dec38b07790476043811c8237021c08d43b787160eda1ddc38b077504660438118814f021405342bb854e0aea051c08501450ee61c583b88117020c045408f8106023a048c08301211bae2128dee8dc310846d146ab8dd61aaa36fc6eb0dbd1aee37586ba8d2f1bac34b46af8eae1aba332c6e10cc91a8637086a08d131b8434446d38ec21b4a006c76100191ac63b086b08e2b1c7c38a46a78e3e1a9a0bdc74502f51c8e3a287248e371d9c3a4465f8ece197a38bc7670ec91c4e3b387228db31d9c36c46bd8ece1af2352c7670d491aa63b786a88e0b1c6c3b844358e9e10d2330c74f0cc11bee3a786fa8d9f1d7c367465d8ebe1972381c75f0e711c063af87168b5b1d342d646ff8e9616b221ac71308690fae38183ea8dfb1c041f546d38dfe0faa368c70507d5) (ReplayFast.packedGroup 6 0x35ac2c950b7805e022a6a3c2411a8d42d62098389010a0ab4155804907a200b421686650e21366e0218d9a9b330f5c6cc4fcb80963f2a859c40d079e3fea791c2111e450c460988310a1630c84196816ca15f086c1878255040542b62a390ab861e081a854c24b1a71429e082807c9ae3014405f8d70a14b051c70550a38e163eda850c3cb1a5d427e09083f7016142767da8d2ea137090471c509988361b4284bce0700d938960248e24a12b19dc045870d212719c47f3c04b1fcd4246095808a8ec7017479646278cd61d8c3134ddd872a37726e2c3df1b89423e015908d83b63d32845ce270cd934ce2a685a31a65422668d8e0ea10f13cc7fd508588060f4c78450838a8e0812840c03f07ae0ea2695cd2b073d0ee61e683b88b37107405145958b360fe42ca507f819234fa83ec6411ac20d941a34e3784b238da83dc6110c4d41e60958bf0a0ef172c7b4c2f50c05052607c81488d2303ac17786911ed141d603281e4a0e70db432050718c0641be31387170ea540de20f9036a0db0db46894f1b804e012478d806a83530be42f581a905813a7e34180271d3d389e20c8e26a0d712b42174d679ace0dd237ec6f10df941a63c880229baf05040978dd70132005c1f680b0a0cf0734139471d8d121c720f9c03d057a07cc0d6506585020bb4141407780f2149c03b506380623bba830c08d20bf08346e4505d85c237f41878202a0b7076c1078284a0b3076c1404fe19fc2133a82bc05d004541560da851d0359414e15e81f503594146120904f8a9a406a826c2411bb5398e748824b1cc539ae7358dc09f7f104c6878fbe9fab10747ea504b844e027a824c3fd0b39411e2c785a686070c0c0ff4f4d80960f3c7a68748a08b076c81550438cee1c2c80850418a9a167281fc1fd00fd129e02e870f094e1d041f4857ea06f40dc691503d87e608227a7cf4f085139c67388068a0770e0c14d503986ca190205ec2330179237631988dc9bd7003c6f550378d0e1d042c15035882e3fea819c057078540c600e8124a05f04dc07f902d895a05d2815c413009210b47a6cf4d00d540a61e787491e9a3832813cd9f015d40961258d37011d408e09a8233012d4086068813f0241407e113901d826a025a80dc2211a8d406602e8eaa89db08ec2a38ffe89bb13b426e85c4a02f0c9c0d74719816202cc09b82410e31129e211870f0e121d0438084a7094604dc22580b7078e09042798584a02b02dc0aa80b2a027103c2175011881e10b27aec3f11eb9403e01f83aca01b0aa41ac86d4a01706fc804c4b109f5401e208842ea00b0c4c1034de389220c5c6f14f3f844a37da37fc5390a7e1bfa76fc4e3080e08f47454e27809e343c37b8edf1a4502f605e82571e7e026c00780131c4e02ca79fc25707da0fcc7288f3e9de3101c7785003805a0f441ce500180660e727ffc17d1ffb0c4c1044ffb80960eea7fcc21301193fde271856e9feb0dfc0f782a49c0b0f547024f0780be3c1a7f9c40507513fc6017808b1fdf10347dd4d318092104c03486711a613fb63ae86049c53104c0248e2908593fae02583cd00d135966b286049fd305f40da4ec58cee3b127f3c0e11f953f9602484131c861a047e54fe380ba108c1e04e69884239a27f0c6050e261d4a6f1cde302493f7e1e8842a9fbb003c7874fdb882210b27ecc41907713f5e209842a9fab04e47214fd38bca18ba7e8c36f0c811abe2f782f701d61aba7e7c0491ce201aa33dc0cf005e19ec08d4fcd821603327e5c3d1005a01a27e4c03301193f1e2098d229f8b104c6cac0491b2a348a7e1c26704d60b827e0c4d709fa3bb27dfc70908593ef6384842e9b0b3434687841d1b093eee33b870b08593cde79b87509dfb00cc77e469f81ea008a33dc69f0cf602427dcc5ed05813ede209842c9f6b364c2164fb3806e0e72797c5cf1e5d36060198d8107393ec6206842c9f5f17ec2fc85929f5b00ac7d5c04900d53ea61ff83f1013e004c1044fa780be0f0a7d2c0490df1198e1c486629f47343c68c4fa19c3e01f27cfc011001e03f27cec67501193e6e29c84110d9d3e660988f84895304dc22584a89f2f084c2ae4f958076031403c4f9388ba0f027c8c04f07753e3e31984a69f1b0e0c15043b9809e0ee23abc03f07ae1d5a7c5c54704113e266c6842e9f0f009c0248e39014636dc034835d01d609dc0de86be9f0b0fcc1f883131f0704947c0c01d04113dfe02583b89efb364c1ce4f7b8066022a2bbc313024915be2b783f30aed186630b861908013de6138814701693dde1ee80571d553dd61e5842a9c6f153471b4f738c2a18ba7b8c5cf0c093dbe0a4814d1edb017421180b29a970db42c78d4a86ab191c1aa83769ed716243204f6986a60dda7b3c40f085235dc2514edb87ce34c6386842c8df3104c2168f511a451af60428139091a3b6c051409d8192027235bc6790cee1bc469886f9073d085e0f082170d7a1ada718c04502fa13a47184f65806208540464f638b4210942cb46fb8df61d2269dc0411a753d867aa81b08df3012c33786f900d201ac1dd82f31a993d7e35c86c69eb707847ad84d09c77168c71d4f5d87fe15c27adc7130d6d38a6016870b0e1a19dc37786711c52022a7acc10d020e0b82738ce710cd93d5e2fb852c9eab05e40064f5389c23a2a7a8c6890e213d3e36787089e9b))) (q (q (ReplayFast.packedGroup 6 0x12342598cd70ee23db409b82411cba025c72d820d20b2323272ec1291cb93aee0168f4d0e92076c75d4ded869a3ea45c18ded0699407e01d901ea03b08e480e4fa99f5237b481f9143008244428a1c0bb203d3d160678f44a2232e8c8888b74a07f02ec6d0800f203d3ffe05d8da09f5337b45d04e2b801e36826f6c03b07ca35c21a6cded06993876705810500fd37b61e883cb07922f8c5a8842300ba0f0422b90e3017e042c6e1807f028e2a3470549af8a723ea237ec0bf02161bf2434cfff1c390d361a68bd28dfb40fc772465b8dfa34ba1a6c40f135e01745f1886917e20d3432d49af881e21a45f88389085a1c3c3848741135e196c5f9853921aa2f8c5df86ff028213cc715465b805a10b438586ef073e12fc38486f70e1e1c143a0804b1e9a0eec2798bf30a7207445fa85a7095e38b4319852d04f617fc32d49af869a1d8c5f1434d884a15e4016842d0e161bbc1cf84c12006175c38486f700963d347bf83bb03be075c2fa8431089e13cc38f87290e5a2a2c36a871b069a182c4d74d639bda35aa37fc4231ac512ce207802d071210b47a6870b0e12076c37786d30dee3aec801839f09663dfc2eb844d0dfd450629e86fe90d321a45a8513f8a9a39aa4d7cd05208108061a58201068921a65468a912276042c5f880bf07120f9403f81fd03da3b946cf840f227e0dec2d3864110d226bc51d849b093e10a438587090dde3e6c6978bcaa27f05d425684290e161bbc6978bc8a27b07b41f28e0b20fa39d62fb848284df3bb413781051ce944ee05f80512273042c73a411b8236082289bc76319c944d6891839e82370c2408d51338a72105c3674f478a72105c3694d2b805a34bc265821103b61bd469586731e8d1d9609b8764a21f0f6488751318a9a3c827fdd0d518913aee025840d005a1c2c384870d0dde1bdc3389003073e3fec75d806aa25f00b47a6512d8daa10cc2d64c958c663252895c3f3040944a6378870d1fb5449e28083c6a24b14e42ae5123897e36b276cc1d11b5b01041118dac81b7036c32e4eb989623ae427c402583ea0af482981af004a3b62890c08721ad447e38d87290e3d447639387510c09446e0be8221057a06d288cc2490c6e160a88bc4250bf217ec820c26d2081445619c81b29b4700f41f28da2a22314e48884e85810e3a12889c4cb2209444601c84cb04221cca887c5a711ad4436208840d19b944262799108a21734bc378870d1d1110d62448434a213169c29750a787ca429a883d0d70e1137261108dc89db734bc01c84cb04221bc476d8732a20b14e43994e2b9c56140a537c3d1079629ba871c42321c5440e88183cd19a63c8c63d510396e63c8c5ce510199a20f345cd50ff999e0f345cc4b8197020f3465150fd810e43ee2468f3c839f06040e74f3d87123cf287cc0131b8143d60be90f4a1ef3e6c38441b783d206da87ac3130442080a730c04102fa3982877c08721dd43ce24684a4a1e3106c29c838916e62d947918fa9a1aa1cba6eac227062604cc7c28fa91baa027a36cc6d90d5943be24686d0a1db18cc51650d5810e4352875c313068d43a66c48f229ec715047b150e780a200f46d34ecd80223b3276ac0471daa37aa872c4af172d438e2fd85fd00ba0f1a870c1410245437e2578cf2a1bb170468250db80663d2e7a5842c9da7151c76950d98bf60f1a161c3ed0585435e20790d5891a1b3a869c5a51fed42ee0f790baa1a30abc1588348a19f0f2c2164e8987963ec210bc2291d12085a760c4911d8143360da83270ae93a2686682ad055200cc55b812b011619d46868e88a19b04c40a090bd8a8e42f2864c01d023d2aa61f883ff0ae9085e10b8aa8a18b3e2404550c3802a00840d650bb857a06ba856c3ed07f215d2749cd9f1d2541f62fe80f905c13d5e2fd8f569ec714047b150239ac21baa7ffc7030e1138b620d8e2c9fe718cc4724fc180660f2c6c98fb09a5700e469546bd883a1af2733c3df1ccd3ee66b4907c9c2b104c70a4699891a1a6233dc12b0cf50ee620c83b89f23172c3024f6384c63d8a355c2ab0d551aa615586a88cbf0aac32f4435871a10d23a2c2a70e893de611490ac9baf02ec6eb4f718192408a79fc4191f213c861108ffe8a9f153c7e04e31843238c2777c2eb1ee13bb62128f788e671ccc1cf4e3d8a8e3cfa59fc0431fe52c3e2a78eec8a930bec7dc42c78a9238f2161c3f90ae5085e10b8b0f0452151c0198389010a0ab41558af114ea012485d865d167e19d4336859f1dde3c8456b806b09c63cfc0e890170add085e13a8b0f0aa600cc1c4808505860ab416382ab14ea012432e86750cda1bb46df8f21073e01ac10b819100d63c861e88b1c9cff342c08e4b0f845239fc864803315e23c848618b0f1eee2cfc56b8eef049619d46878ee8a18700cc1c48085055a0aac02784190cba431433a82411dde430a790d0c915e208a42a38033156e3ffc8028ad704823bbc33a8d0f1a323c82865cd930859432611485a503f6032c1c182a4a18f1974336806a9b27364c1cf50c5810a0ab415586610d0a348a790cf21161d430e6808ad69e430f747088057156e042c01982ab054e2bc42a382291ffe0c4c56b82091dde083c009867d00fa1acc79050c186c609ca85fc1f700fd42f61898f81023d42ee04282ad0556012474886610d0942e612c90049ad7) (ReplayFast.packedGroup 6 0x2fc0858dc300263db403f8137028e05040e68af9081e07f47058ac115612be657c8e0a95d7102c0128ae98796329237ec763081600941e583c915d62ba437e4b138bc613c2566c43708b1102e08c802507960f441e480330106102c566805d08460f0c2798b131ff219f433a86770e821c2c58b840f085e12bc5b584af0e02108c02e83c309e60f04225838916bd2dae12084b317512d7e281813702822d7c2498f9b17512d7e25583e9091a15fc5b5416f82de401a58bc423079201746814b1387920f2c20583d10066103c58b8b771626418a58bc40f18ae2c4e33b870b085e12bc5d34acd823200cc01283d107920f2c2058b931ff219dc385840f21ca10ba205c03300a2375c05f810b00fe0744205842321c60f043b88f6d08ae051c1208d39159a084c56ecd371ff12b3656e8e0a8817074408580bf00a200cc58982131ff219f433b87350d861c2c1408241016602bc2058425028e051421784ad03fa44f458b8f2315992c4e0e880bf00a231fc5898b151a7207b40fe8241204d12ce2088f1482df124c2bf4025881e04640128cb102de2d7c56184b30e7200cc1c4842d0e161c3c38486ef0e8240041cf843f18d6155c25f90e308460174106808318961bfc1ec84f30a0a0f0478a84570482140c7b69015028e053c24286090a2e0b8415781ae9897311c86b8c4a89671ce4259842d0e161c3433b86ef0ce2392c8008fe718ce311c622c12b18892d7e39c8579158630f43b18b5e987b1d2c7e08fb1187a1c34849900096bf417c633416f823205bc0128cb118da1d8c5c384110a72345c10a8b6d188e2d7c0418389220e10b268bc763170e325620890da98db05bc012811919622dfc5c0821516da311c5af840d010604ac70b4c3d8dda1bd437b8673216638347e582f30322353255fcd9f0a05009608c803316ca04640b78025157e108c02e8c3d1586083c64984111fb61c3c38487410e021bfc1ec84f30782112c64a85850afe09041f48503026e12aa61ec763157f30f48868abf21b631b41078c7e987b15e455f8ebb18fe083c5614abf97262ddc7d88d8d20c5009608c8c3d00662b0c821808b2022083438586ef02fa438c211805d188e1bfc1ec80250a0a0f0422b905d02562afa62bcb69011530f608c816f187a4434019842d0e1619dc0458b6918da04ac6238c5698db10b438586ef200200cc84a4b6982562da4623c14116c530f608c905f1587103c86d48bda08602320b7c8bd188e042c05f81190712103c89d8ee307ca35c403f801303da07f40b78ac18106083410a8c6d15862b0429c8d9f1b860fe41048309062630f4246812b1e8905be08580bf07ca01fc0fe81ed073205bc09b8147028a05045588caf9c1641f42d785bb0bee3fea558c767156105be0198c6b1a5e1bd4378867f0e1a0244214812902dd311e08580bf00a2046401988bd04263fe433e86770d861c2c216840b0166090479a8280917b042c05f8051117a108c1ed83c300fe145446b48bd82323b8c886810b017e00cc216870b0cee1bbc045900107ca038445e4b818066196a5b2d0431ff12cee0198fc11f6212fc3858ec503612cde15882b31b8126be01e8d168cb73fbc04641199bda2cdc05d865b079204641c48b3b1c5626bc6568b81188e32bc02e842307863db429c84f3048239724d7ce2b0cb60f246f68b3b166e02ec08c89af18b62d9462e83cd0a72314c1c9805d08460f041e18f6d08ae114c2798241083639842c08c4121d21cea4d7ce2b0cb60f246f68b3b017604641c48f1d1cb60f348a1800f008226bc21183c31eda13cc1208ce50a723976043848d2131396e59b80bb026a396c72e49af8712334c6f289af22053ffe020901c9cbb43c45ce4e2b9bda02ec7158e5c9ff711242404dd7807a35c259bcb371bad31a629c86f38836435232dc1191bda02ec78e8c690cb639740078041166e02c46208c47084a34bc265821118ba1bcc7d4c7351e013cf60db8dac98d3046432d814118b1196e6f68e5d0082021c78e811918d2196c6428ce5091a3cf232dc3890cb531a60078fff1bd9196e6348caf0836196a79ec41b1e793c7608c8ce29cbb450c6f6c11917d132a60db86091e392d8e7908313168704c41ff81228da30c4c870434d8c1214ca08cc389069a04641e483d107962d0c05d8b63001e00ec59b8b7f170a2d7c37f87631eda021c207848d09e62e1c12086d096c735c45c146d18a721b425a1cb4307960f441e480bb0712450c007803b00822cdc2078ded16c6108c7b683c3048213cc6544b63972a2d8c87e8b709bdb0f445d04ca997462d9c29c90ee96870f441e583c9017638ac6b8876317212cee01d8d7082330d3408c8dec8cb7021c24685390cb512ce208840d1951046681f81190966450c0208b37167614e46594b3b881e0e247fd8c6b0dda34ba259c119207e0e2476d84b300822cdc207842d0e12323c29c90d5188512ce08c8edb207e00b41c4840f085a1c2c384870d0dde19c41cf84bf1bae02ec59d853921aa310c55c8abd09652cee05d8c8f16862d04259c2231b5a026c6dd8ed503ea0fb46cf80b0823332c42598041166e103c05d842d0e161c3434d86ef0ce2400c6468c5f03b6349c24680cf00da335c07081190ee12cde007801101760504097909e8967103c216870f0d861c2c34d8dd701762cec59b8c5f010e)) (q (ReplayFast.packedGroup 6 0x1d82463c8c7042a26be7088b74918f044c10a83d1190921a619382088ec313fc58746bf83ce094c14d4487809239c2089c7390226121c60346b7a1ee3f6a243c487081e044c2438033085a1c2c33b808b02561adc35f82410ec230da35fd0f517f91ade0898e371869121e0898c2a87cf090471641138d6e0f9c39c80cb0066044c24388c7082621a22abc6c118f5121e39c8b7482271adc1f386bf1c52104c0f8820d019600cc04183891f6e1c2c33b86ef01160e7c25f85571d9a1b4c089828d025643d45b341138706121c094829d04822cb409b81128d7f07c41f386b7041a032c13a8383173226bc14e85a30e7200cc87a8ce516422c7462c86bf212126be5cc8241083a00cc5994869870626bc2d18fb7216a1c2c38787090e1a1bbc3a08d0f0ce20e7c7c385570cbe2b7a3a6c66f0d063e1a35bc033117a30ac1f38033011a19e43388663097e1ce406582750e9a2bac5b98acf15a601246db8b250d7e07442d18b270d6e31ea3a6c3e7019607c41168033011a1ce413a8aeb0e9a21a42d18ce516422c7435f486980660e0c04686751a1e198c25f829d0482346471c841f19ca2c9c667474d80662bac5cc43e78e9a08541f38b291c222d7c4348b7496bf08546424b2987ce1d347088b290b4607c4106803301060e241c1829b04822d7c20988691f6e2cb438581370cee1bbc045839f025212fc2ab8ecd0da6121c089c11302422d9a5afc2410066339420f8b991667365471c86830cee1bbc0458b2f81c20e72596c4131f6e3d440534af98e72325a531c21b05351d361f3874d00662bac463c73919091d360f8818507ce09d40198b290b462bac7088af9070608b414d824100662bac6728539173201243a688c70c8e40da35bc0330d6d0f9e59683e7042a301a1f3cb2d00660f9c60284cb220a30bc2d1825914c50f9e5968033165e168c1f387330996046c6054b2f965a00cc59784cb07ce1cca597cb2f07b2235a597cb8118052cb65968b290b4630ac10681f1186e0e0c14d8241186a1d863198760965b2ca42d18c2b006608b408d865b11920f646134b2983e22ac2593c3d91ded0f9e1f390da90d300cc434820d1f4a090481d4b25806636fc39c8acf15a61afc6444a638706298a35bc4190d6d2c5e6df8e071dfd1d366df8dbd0cfa19d439a8d0f0e9a157257ccb9f165e2ccc67686bf1b7d2ac61c18ab095d7104c7a546bf883e012433a86791a1e19c40518d230d7e01a2566cec1024d2b067be842c956308b41524a6384360a824d7c20d00663e94120829d10d3074481547619fb61044434474d8a6e394c71c46fd826e05c235fc0eb06ba093435f46c18842140469946a989ce13642e2465f8be217cc2bf4433a1c62c42137c20b1bbe37e208dc4111e95046609586f31d3503de0ed909720c5039e02880bf04dd00960be842300ba1bfc1ec85050782115c07b4007804a32ac08c803302363fe433e87410e6a19d4109800700ba00941c484330a723c8c78084bf0cbe0904073465fa1c601742818137028e05140a086ff07b2141435486f30af22acc65482e08867009489b80068237009408c8433041e321c6238c5b02fa0834003876319d200cc1c4812b019e022c33a8d0d0de6123429b811a88670464019808d0cfa1d0401280070ec6017421986ff09e633a420d82410b0a18cc67544338a0604dc0a0876718b5039e37f84f31e49001e0128ccf01ce04641098007079a198c26084c700663fe433c8671082a075c6c08e350cea0e2432f8ff90cf219c402586750dee19f439a80830a7244cc7cb90350866183c2f980db05561d8232fc119079a3604019804b0dee020c1c480db0cbe1ca427c8f128d531d9c6204007800e00945cc468b8c120c1a2bdcacd090910d6246867a882b0f3470640db81b601a2205c41521a9039e0038025023244045cd8cd11d6a321c0738ce9188e316c15cc04b0066020c1c4812b019e3bf4045874f0bae19d437b865d206a070c25a827f8d521c8426840e799a23ad464380330af2418420a8ebc800f009408c839900a202fc085800708460f6c1e087711bae01fc22b8137028e050413f82130ec6039c2058b2d1566132c29c812b0e9909fe6438c5b041e1d9a003c10b017e0144012811901060e6400383e5135e01fc0e88ee31bca09fc0a381450282039c2058b2d21f62aca13fc213021602fc0288033015e0904672827f012219f439a82b884ff04a40b6837104fe1b046c482b99e463212073c1fd03da0f940858cae800f042c05f805100c6009408c803301060e245928b29164e2cac668841507ca26bc6b8807f190e00440e881ed03fa083c6cf8ee51b8602bc67483f7048237f40748f9f08961bf4048867d0cea19e436186b30dee073400380e718b604c481040e78e02123486a857b04fe128c1b8902c800f1a2c20a83b7077a0024003819d03321334262839b0572039c081868d086a19aa37ec1290256048462d453f83ee36ba245cf0119c9102e5688ad51c15073629f848b0d9d009608c8033071200941e483d10796102c0e68b7f170a017421183c107861d8c282845709e62e1c20786fd02df14e4041808d0cfa19d433b87411f361c2c0b746fd94c2298c106821516da05f407bd05d057a0e04086860901ed07362058025079204641c480510dfa2bac21190e307820f0c22b8dd71ae2) (ReplayFast.packedGroup 6 0x392c7f39002985b13a41ef85348313062406d4c27962e3b7473c4c0b804e3d2a602c3df0a5d300e1d383ad07e63942596c313200a080c1fc8dd2962f100c1ef8f089557085432d4237880e08da531c2f503c1155e10c855693bb00fc1f08d7090170e4401f8da6900320040c9880a93670e0c38c48dd805e00d45e1406f80de3c023a7c1fb1aa11d368948d2e8e33095c53146f59ab60d0a060c3e504ae03040288d1f01660fe425a467383261d1225ac21b0409079e7c4808c838307bc0f382e0837726cc0c989dc827f10347ba40ff9c2203fa080c313068103fe0808b99037600cc07f808d0cf21bc41cf8d8102260e2413a813e837730ac080c0ff170203fc080413f8bae023433c8671096a19d2080c0330dea023207fc0ff037604fc2d2827502262e64080812b18b204a4590820d042e00cc2a38f85217215c467284bf083e19cc1cf410180660e2408040ff837604fc106838301fe00cc38c8547025204ac5b39005217a090409b8b2c81ff08342d280330712020c02481c1025203fc1ce80e101ba3bfc7e2866f048200340bc9082827f30ac5ac813f1c961bd633b870b186e09fe20788dc827f0834094812b17fa2ab455583830b4a151c85e8f85217215cc0a1813f186a344c67b8c37095e18cc1528155149107062098f1b1c96074433a829d1a1e426a0ddce11038209fc08980330712020c13a808d1b0219d433c86710de20e7c2eb8b8103762e6a25ac08303772c5c0248fab05e6036c0c481ba84ff07040898ac31859070660181131742338c0898033071209d40808113070604a420980330712020c02480ff073e0e742eb80e101ba3bfc6ca866f001a12d40c581c104fd040677e874f011619e433886750bae020c0248f1b1dfe036c0c881008ce70124019838901061bd437786730e9a3bfc7d5818701b21992080c101037503fe02486ed0dea1bc468786730e1a03fa601c11318652cbe2d28b2e973b12bc5d24b95843e15ca5c3c4af186d2e060198aea837706ec25a8f5a96ef06041054b3383e238ca597c4bf1da51bf67ae848f1ae503fe77f84131fae028c07f84ad0df92c362d2872a95f3343c71c4ad5883e123409c8f8e8e673f6424c8f3a84bb0974399437986f2387a537c5fb0bee14ca536c2af056606b2463c6f10e1a3eda399c26105c11c66045867721450ffe189900504060ffc81846598dde2cba2adc2591b9d098e37b86748227384408980c30cb23db4131855b0b33166466a83cd173d16661e583d1172d098e70881130e3210942d188c70186098c776855b0b32152c68285950bf638ec5618b308e33044c06186590e66156c57c81130186196438c873383e22dda38cc7190e65297e15882b304151cce2ad8033222632546454719842a08342ad8113018619647b68383053607440f88b7b191640a4641465984ae044a2adce11022619642ad871914be0f3439e873294bf2e745388a731c751cce6698b0d161638ea38cc55b0cb23844089873d07a20f2c5ca8a6f14da38ea2adc6591c22044c2ad87190e7a43fa38cc5391c22044c1e583d108221ccc31984af15aa1cbc78084bf1722030c21190e30ee23db402e87190282051c12d848d14be3a4c11690ba8e6707c45c0455b8a721964708811301861ccc5998c850996156c39787031c5a09047b690fe96db2c2c1e68a70966714e4708811307a22b543978f0109962dd256ac3d10796030c3818e2d04823db45c847338cb238440898215190a0f2c1e8873d16e1196632c821903e2155c0894659822600cc32c8b3316da10942d185990a6e2b54265873295ab2db432c8b3302262b0c56a4b6d8cb22ccc5b680330e722e1a599cb6d022609d410a88c71912320461e8b32970f322432d8c808cb300cc32c910509962b0c642465996da15e46f2853904ea00cc10a8633190a2374257870b0e1e1bbc3a08705073e38b426385590cb2195c1a882f11ace18125c2c1d120512e06106855696ef0e0c6d545998186098c7768faf16ee16625bccd830032098c88b8e3b056237025bbd0dd1c752b5656a8ad11c752db639e81128aaf030c2ab48dd895e10a2463c20d1b06006470745578706095c14d448b9f7223721f5c6c51ae90f9e1a386c90681067620e86ce82270f9c71b855702260f9c2458e11118e0fac0198b6d0cfa1acc5bb81d1033a05e435e4b7787ce168c1c18b6f84b2086c14e4b6d87d63f222abce1109160f9c0898b73079a155a463c5a3079212fc2658b7315aa2b441e68c7b0a0210847348b271f4e14ac2298cf70c0e358a35ec21b1c1d122e08983d107960f9c70886c117210f9e24583e7118d122e35e848a96d702342098b5f8cee1c2c70943e78916044c1e883e6966738445bc448b891638441f58033011a19f439a89af09963c045d14b299f5219f2245c3eb0066023408983d10cfa1cd464284cb09152b7e00c8b2887d70854106811315be0faa594c01300f12b7e71b8adf07920e647088b6f21122dc256fc3cd07a20f2471b908918f50fae56f83eb118f38445cc43eb95be231c1f3ce1116b22e8c20983890a720fac5d28539095e401c5b3870f21ea1d041f343eb810612341f58724964b015c1e24adf918e1af608983d115be339402483d10d7a339c29c8633206e316412090f48d7b14e41c486bc95bf044c1e88c2a95a716fc3174acf89b2)))) (q (q (ReplayFast.packedGroup 6 0x2a66125841f1cc9105670c8e07082929f62b3864310b51c0e1e8902a800b104439787030009127e20880059a1e092c6548d29014e127c002472989621ca438984d294e3154c2d34a61a0de3cba03bc0771aea169a52dc79d14b3192c3cc40b99b56347a03bc5a300ee02e46d58d4c894b104c732414b881e12bc2178d77094902e66d580b9151229c45538dbf009219d4687841d05660ac46578d22817302e454c8a7f14b2104c024814b1a1e202e3848e1282970acc158814a817302e465a8aa114c2104c5af8dbe829732bc7e340b985660ac46e082410172296c53e84131b4e384a05ccdbf017219f433a86c31a1e0a040e881db1cc22a8c4058a9e81730f44561407780ee00f40fb82b3055e08840d640778b462a9401d8d4d00a2371c05c8da900ee052c70d4aa58b463ddc15982b11b8236ac1208ad1151a386433b870b155e2c6455284131c252abe20686750cee343c3858d19085e12bc5574ad195da2a245858ad11d4a2a9a2a5c36f01f234142df8458886f1b8400783d51cd20fcc2a583a9075610dc27250f587a200b40248413085a1be4698902b0e1206f41798d0f1a9e028c35a90f186ba03ac6af50c787a234c284dc3950722112283dc98d2136266a4abc64312ad262686385c91311250e4a0864312851da63b4907a8c03173430050ef969e2fa41e88bda890f104c1e88486a1d32fc45ed84cb179143967928c6aa07b004c81e5079a0f2317a86ec007193d3c967928bf104222f2286dc5350a6213f42d350d787de0ff42ba50d587a2436a186c35906191da63b487550c051f1e3e38022a0930fd482450d380a202ba863c5cd0ba6268285fc2f51a9d42f63278645134542ee203856ca17319244d24991931e26443218992a13f2674321899ea137193c4ce4d65984203fc5dc4a63837a298c17a85cd1ac9426632189cca12f00841054f3382163cca84ac3ed0b2d3e56085805707b63e52849c519090942466b58d129af700b46bd8dbea0b3084482c5089807602e404d506188261bb43788d0f0dee1c3479d8fd9093210aa82fc2591be9187630e863aa0af0724139503f8bda06d20cfc2ab055a19920cdc547040d019e01580668007067c001819aa07716c42de84f0827f3cec7a8813e9a171c946858fd4a06b02ec728406f80de401a005c4cb0015385e20980831c2d3c3e00e812680ff01fc03d8055020909c613881aa9a9f06f413b8d4e9aa70d646a94d45863209ba510ca211a8a3c3c5164e7380ae0f5c01f8e7300f6117c2878b249feb0e2c02583cf218d349601581db1a493c4e01f83d700ae01f2510c6311e251afe3258a208433086435f440b8716102a0e7c267039d35f611490bc845b08b47fa4ca9883e35f2405c04519510afe0fa82be8eaf202c3ab46ff80ba1bfa7afc54d1ebd40c611890d2814b1064052469d810e1a72253c41b094d40b630e8400a04f1a0c33b90628e67343c37b8732831306240354b27897e07445934e498482392280ecc2f0e9140461c591329fdb0f2c5c0465b8066196a7f3c0c502160f9485f4fcb9c5202e469f4fc58056076c03540438086374a7d6c3d309dd3ea60ed8fac9f4b074437791349b731b842d18db9001e391c2a58e669f3f1be47cbc2411bb13e4e1098aea9f1f044c0034e81805a19c43788e811f553e2e370800f1ba5362e7808d8b1b393e162c98d6b1bfd3df61e6908a9eeb116c7f1434d8a723e5a12eceab0a02391c02f8289069a0972798c41f1e613d7e10d90b89bef08846fb4f5d855e0be46cf4f458062023279ad11503613ca62c7836d0c793a9675290629e4b083c1098c8c9e133c24662417586c60dac0ba4f1d86ce082278acf0f1a893c4e6a28f131e1f192c7874f138c8628aa787c65114a92886321864914410f9e165837b06ce0f9a784c2150426319277fccc5179e08445e14d9b844e366a6bfc02f1d6e35fc84840db8052036a77ec00701993bde06080fe9de303ac15dd00d1fd9078e15d8f5f03c53bb62f984b1223d3b162a184bc9d7b11c47c94ebb84da391207ac03d1e1e01f206bc43b01ea035a2cdc0490b351bee37d90b29d5b0acc158821904053a7631783429d37017421183c29cf304d477a4e71848239862098e389b270f446c98fde9cbb08c40f88e5b89c606ba729c3d90a0214ca728c1351de138ae1e88fdb1ea23a4215ac2b3056a0e4c82b465b8796196a59ccd75167138a606080069c1b031420281351c35374e2018dd29bf30f7c2774ded817604d46a14ddf87be0eaa6e9c4e107aa0eaa6e7c27314bd36f615882b5028204c408f4db783b63a72602c4e118092a0615982af041a0844540804509d206d26d5c2b3056239326d3c70b0e1219dc6878e149b2b100c270856c9b1b08346b34d758452359e15982b11f15358e2068e169aa30f2c76d4d4d844e347a69bc3d11db534ce1118d1f85a60b4415982b1040608242a6827294db08bc0208a6c9a2f0f2c07f4d0385660ac410f8f8a995f09046e04ca985660abc7944c9787a203fa34ac3d10d29202e028880a992b101c01d8eac990338c463e400b842a2ca47b24005800a002c7cd4c6d8bd61712633c3d1082210b43878741022614e402e86ff09e615fc3198bf4857f0afc27381ae98b700c432d4c57804e046a625ce87174130f610a811a94db07c45364c2f8e161c3433b86ef0ce2) (q (ReplayFast.packedGroup 6 0x265c28c89a08d1f0d9419783330c7a054c0b582a902ca1a8c478892b12b21c5c07582e9129623fc03181030d1a1a3c7b5898a91ff0a6418e8153121240e46cb80950e620332351c6a30c7a23fc088831d06660cd40a9812302d6059448c86dd9aee1a9e36e86a7014604b2486cd9720711a8e1978333066a18f40b58153063a048c47f81110146037c0968a090d461b5c6bb48ff865e054c0b58165135223fa484c9092071242e07187c292130fbc1fa8e00920f039407087a4920b037c3e548fd8bb2064c0f1463d82a618f2476c01d1b8118f6199831d065e243c476863d12da280238bc2990b1e08a42d3468f8be6259a31ec8ed066a0ccc18e832f11fa18f407589a701be249a31ec5230a4a146414c8365120a26dc50189f913fa0bcc03285d102061a3434787270e2e1c7c2bc863d0c1629c43144905920e242448285d90baa2842484c0df12c9241e06f8932920b0ba40df806503c6064c06f896891fb14444b589fe91db0c740b2890f121a05ac485832f120a23f419988ed0932242422e80e5120d243e1b28165121e34124b3c1c521e1243e0b5831d06660cd419789670c16243c4b789fb11d9243e3058aa5120a243c2e7864f14c12a9606f8a0313f7193c552496793f6259c06f890a92db037c4b6490181be24026d4c0eb201926a606f89a896cb00e4560496b81be25aa55ec351037a0bb47864abb8a82167c2c94ab99d22092c20f8f2a93cb073c85349e193c2279255bc5fd1ce9293e71b8ebf000d293620981e69447263c26e49ed948a291c3288a1c93d7059c03e4637882618da4f4cf8920c522f62078637895e15267c48ff8893f3ccc095c1452149028e09580a3093e3122051c12b014638445b3449f825604a404480a316ce31641f28abd157200bc2a4907904263fe433e86750cee1cd436187411a1e1c2c31b8c43117a314401f849f18aa103421784ad021627745fe8f3b026e35bc1b8838106f60a140e88fa0893f3ddc3ab8c61093e2ff245ec2130cb63c8c62a8f7718c118de1098dd7007a07dc5fe8daf097e13a433f8c5118c2196c7bb8c548a9315247548c428a933a9c6289063041e19dc32d870b18aa3ddc6309007095e318a1c7c22921050e362fe85fb077d05de7fc8d111a51028e051812b18b1028e0518177046a04ac55e8ab9071a04ac0178177071e31541e8873d13d22ff21c7c0a302ee08d40958abd15721d24617838d984e31420bbc12b071a31440bb901d18a905de207812b071a3144624817717fa2af455c90d5041a083c0128c42871b04ac62480a308062af455c84e1071a31548428e051886076c69c82411dba08a44c9438d9b8e37e46214177814604ac1c68c5107be13bc0bb8c431b8e31521c6c02f1b5105de7c584ef18c2310c1258e98814704ac55e8ab90112018c017812920f227ac62888bd07920f3c62a817718923fe433a86771a1e1c2c1c68bfd019a104c02480a31c723a442178137048231842568d1b086e37040b9831d04090e367fc86770e1619f43a0873504262adc55d8e9b203213cc630840f02de0d3480385391e0212bc1c7838d0ba215fc31b862682ef288c1c18abd1572023433e86750cee1cd4687870b13da31842089125200e3c0431284ad097e05dc5fe8049014638e409b824102e2086c718834b0a92300a4f6cabd15721d8c6dc8e7117f922f6095802f011241e44f689eb18a222f4511c2151c62310a4f6c12b005e2d9462449eb87a23e3c0898bfd1f2631224f4cd8d2006038469849e3949a293c3288a2293c327a44f1864313c127a6325864713d127964f689e50ca227aa7dac20d1e953e7625f90ca9efb391c2b94f2f9c8e08fc86b4eb387fa0084756c32504113a96723823b21ad3a764c785c49d1f1124273903e9cff159c42b4e478c5618b46ee4e23830209948414b25837a09ec0f04737826235f2397c6331c5a16141f484f30946112c59240538b4607ec0658e2300a519fe1098f010e5e1cdc687867f1a5200047fc4e1d80ae0f7403e4e1b8422381e0ed8e629b8f0f3c7594067a05e019a6d5c4371c8d36a66c6900301c2431a6c6c41307a23ed23abc0bf0ead35de308830c9a9b04e47ea848d1cfd347e7468fd49a0713a41ef8d48995f3a3c7ea4993840a081c0c183150211263e2a883151bed25d64c7897912fa19244ba498f9326268c326898e9327192c32a899285730f3415c4b5f87a2012474086851f8d2b0e0198ac29653107412586330b092c2e16582728a0f018428383c295db08ac8414ad19fb63ae48594ac39c4e3e72557cf7d1f5514f61cf84bf04563a2a128c53d09f50776203822b211100160028f0083ab40ac37c842d1a6207540ee87091a1e028c1ae80eb04a12a9e10a8dbe80d7012c845806a833b02140ce4aa585ee172483846e986ca37fa1aac6e906a917362e684310e3503ce1b580f28d3f03bc08141058bc20bf416040fb81f61a7a03cc61d1ad215ca029c07900aa014c70e407980f201ec0f681048e0f104c2088bb68b6b14e420f870685672bcc1c18b390aa62a92158c2571d5902e61ef88d68163055c058407785620acc03b820d0172169a159cd8d00ed0ac66818077041a17042da82b305620abc101828b1d3901de59c80770aa60e0c552c21b0b8216d415882af1d391dbe3b78dbe9547190c42e4aa1965236fa54fc1bf03c5) (ReplayFast.packedGroup 6 0x12fc07b8f0517f103de6978b33179903b687886b503c1002611b819f0726002405080ed0196166407f40ed99ce03dc0cf8237001203b470b81030112028406683cb025232d41fd801f0146039407081250f4a1ea418d832300ea1e9c3d1827d0f41040e1e5841900662b0207bc089001202847e6819e81db022400480a1033e033408580ed01120024050819f0a260332076c00907260224050819f019a018c65a8237002a006c641820f20c619f433c86b30de203dc1e4810b00fa0744076812902c205340af81032136121429083a30736000c2e6c0e30f5d0e8e3d587d50d222132081c20f07fa0fbc1c98607090a10fc2f485e50746337c2b6859f204a3382076c39301120024050819f019a005407b83c90036335411b810b00fa104c58d8b1900c600cc1fd801f0b9a37742e3860701da028c18890211c1503b63cf87cb05ee180c3ad8667020603ac0768f028b9b022400480a1033e033400a80f70792006c085807d03fa0e441ca85b1058217343cf87bd0cc7038c22487c28b9b0ff41f783f51bc6028a07bc39319aa32d411b80091906083c5c04009846e00cc0cf83930b9a1a3c65a8663190630a4831820f017e19f433c8599172e1acc3388d8103b603dc7e2800901c60662331c68f196a173411b8033033e0e4c41180bf000e16642a988e719162b8c5708b7b081a198c1068e471f3a435a473c237033e208c05f868f196a3ad4107865b173d208e3478cb50b9a08dc0198c31181a208620683cb0ee7083c7a5468f811208dc0cf839107261a3a331cfc90cc6360420a86750cee175c0eb86f70e162b422e6c2370112067c2e68b31186202fc06188211df9173611b8089033e0e441c985cd0d1f032c06185991ac9173611b8089033e0e4c2e68fc90cee1c2c3478773017e293c2cc8fdb0cb633823b9cea901991a3e003865b1851173665a8237042617340038c3a8b9b08341fe80210412138c1fe83ef0042005486645138036368a11bc3911991067e1c882371986208c0cf8cb50a2631e40f8878d002a38cc28d8ab08a270e4411b8b09033e0acc65a8513199616943474513872208dc66188230b9a2e342898be1004e0e4c65f819f196a0ff400d83f5187a08547a28ccd0cea168c6c18e27184117360cf8e11196908de0cf8cb50b9a1dcc41188e701fe005411b8bf48d1f0ff41f782351ef917360cf8cb507de0054793819f196a1dcc41188e701fe0acc5fc8e11072632d407f8be71772013c54e8021002a2d54016878d0c020e74850839f0b9a2f3425f860b03e206cc6ee88eb0ef918061c9906117cd173665a84cb179a07c43be84c1072617343cc85230f2d173654b8a9b0c02298c3a985cd0d1d23ae2f685e10f1e1e6453186f891cf067c65a801b07ea3482345cf590d151dce0cf8cb500360fd41c9851317de1dcc69080fe8ee738442cc4513833e32d41f780151e4d067e1f780150a26067c4758bee833f144c0cf877316aa208c473477387de0054475471187de0e4c5f38b97026a3be20cfc51307de00541c9819f11d62f9a0cfc8f3005a208c3c68773070e1034025879721961d247a686fb1582148c38487110be612c42eb87990dee067c7b48f7f0ea21d4c39385cd039a1c7a479c51307de0e4400a8be111d704d404c48e983b63fd2411c3910726208c475451387220e4c4748ce70a2623ae2cc8cbf079e2e32289c8e919ce1e345d288eb0f261e5c29185130a4e1e643ca877d20ee172c25881db0ea21d6439387232016407426948eb8f1a146c3cb48e99046239e1f2878c9047005400d8e8290432cd41ca8a231d491da66888dbe8e2f04dc39b46e98a8e0c4c1148f0f04111b7e09886a68dbb007c0908329024d1a9e0a08d7c8d470c4c1148f828d2f3d447ed468f97722f9c5aa8d79077118f61098a990496000456e458d87aa39a22c3c0a317a507ce0be822103e515a6411865110410c2e07583531abd03a67dd808e812b1ba438b8299063a054c4848095070203a406683650bf201dc174858d2071025611f80950b4d0bae0518bbe81d317e41b2838100ee03a43478299063a0ccc19a863d02a624240b2830b05d614942918fa1121a15a487c85a685d7048c17585870b9e037c48f45cf82221b722c3c90105d70bac2e780df0b0e240c32787688b0f161c186860b1a09161e36d87551ddd0c2e1b2832f063a0cd41c085f900ee387c199812307ca24342b485a721f215e42c4807d0a4a1474682860b0616161c346c1110d4e0c322c3c8fb13f626b21abc2f71f210c2e4f78a0f141a26ac5058d53038a1b7c3b642e99e2202da074c32f063a0ccc31e8153121240e404a858f0b1215e40b28d410c1603a449288eb128e257417482f705e62584292893085d317cc0e28da90e5a13e43b685ab12b60c2c28c896081d33504305858f0b12054c31e8165066a0ccc35180e9125a253c47982e90616266428c85250a46265449d8981037a019447e430b86b23cdc30240e986660cd435182991a82182c2c3858f0b120e040a9863d06ca059418e85f900ee082c3988b770032004c06682e100c603a4853852511ce0ba4081868d0d2e1b5c3ae830b0c0a0d5c47f48e78be60aa447c88e911ce23dc6a98357038a0bac36c48ff92a61464292852311fd025604a8d9691ff0ba44a6892f1292253c0c98065153d1a8e2ec85d50b9e))) (q (q (ReplayFast.packedGroup 6 0x1dae0f38331058a0e444068833031e2b1c3b548e7866a079a2eac5e50891078e1c8839305ce17540c98c6f18e20f3c0f141e78452079c16280091006215c03b81d107fa0e440108801041223cc42988e703222b2a479c397072a14642b084df10b2216c6aa8aa29003008400a8e7c8e271bb41b6c36d0b1e190228fc3970726162c67e44cf9002063c0c8882e882f212c389851f0dd9079e16281d10c0600241b88629099e079c434839119360e441c98c99079e105a434c7130dda147c43547138a36146438844178fd22df20f3c0090c52180c26790d7041a0ff41f7856d0722167c6508c9b07220e4c64c841715ce2b947978ea5179e3194257803103cd133e162827d0c52154c00488f30c0221a449785230a22146426786ad8d5a22e432688988d5b194c323889a899f1ab40aa84ce8d5b1e6c323879c899f0dcc17681d10722005400d84cf0f3622e443788ab0fc2059c2f881bf0f6a01f403280eb14ca3b9a267c37305da07441c880150036191c3ce8873115a22943f181670be606fc2e884b10f6e01f4267806501d61c4c53286ac91e70b14314837103a200241fe83fb07de0e5c1c88015072a006c00f88f30ada1bb4458879709be147c3298d5510d62254422816102aa059c3e481210fba1ec403e811100ca2d82479c629058a167c479890f8a3208a486b48f3801209ec1b888a9a0e615a2445c6530caa22d23fdc8ff116a195444c46298ff618a2434c64b124e204a3fdc3fd0042199e19d88688c530b140e886030c52199c0e887e88ccf0e443338e4715ce29a40ed8aca8fd3005400d8d588ccf2b9453381db158d18a6010801509c606ca162c8f3058a17dc2b5cd751c8d0b1647988f720da15ac16288f311ee154c0048397072618a403b859f19fa199c3fd88a90a4e21b47238391072617f457d83b31115199e178864b114a22b42e584b11fc118a61fe83ef0ae2249c457456b858a23cc00485610cce23cc2b584df07fa0e5c01083951aaa0822162c8f311ee18a400483fd07de0e543f5890f0fd20b142fc8d4b0c2a15c46b38d72858b21642a9885d10ae19242b085270a2a2144429884b10aa172c25884cf0e421c4c39387530b96181416282f720121e9c1d98465109d243e3148e7f11e723dc314800911e6243c49286ed0b3e24b4839892a925b00244798925121e24b4493892f916e191c45a492d91ee23cc0048629124a24b437648f391ee18a400487eb11e61fe4496c59f20e524ae42c885d14fa215a493c6510c9622e42b388b2924b0ff41f785250a4215b2314c629121a08a4487c3fd07de15cc28e90d6921b0ff401089098642240e19a82088fd30ff41f785250a4215c2314c3910042005431487f900ee159c2b087e50fea06c419887e7032a1dae5658e468c5300243fe87f90b3e18a43fd864320721ffa314c7f90ffa154c1fe83ef0a2214643fb85750fea12c42e884cf0e461dac18e87e90c2218a2480c1610f3123fe3288653112d23ee3d986510f4d02ce0598153016d23de1fe802104520812479c7fd0c8e1ffa475c5f90c2a3772473c3fd07de391c1148574902b057c1a445698ad22052411c75b0ff91e8629081ac8e3f1c7c455475b8fd619443fd471f9152194442a4711909621b4328886e8de322cc457864b10ad180e2d2800907fa0e441fa86030bf23ebc583863311651bb645888af0ca2215a348c3910d222e2a347c68f1129180e2d283fd07de180c5ca46dd8f36058444c469187220e4c66083cf19711a3e458864f115d180e13a82b30c05199e459864b115d180e30183fd0042087c10446038b4a0fbc1ca861b1ae63b4a300c8b30c8e22c22f4c0831ac514f61fd86dc87771b3427c43a3865a082211bcead0359078678f884c833f090437c410387de005404d8333013103de1f78015209500260cf83a301760e4c11b800903c2040c61480f7196a30c40628b5d005a10347a690cb03a2076c25f8dad18190e8e1c9819f046e00240f0810301ee008400a8bb9000e0e8c27183bb03a23b2a1ddc009046e0e4c0cf81e102062ee45f38bef017e44bc5aa43a3846e00240cf839303c2040c5dc80bf16aa00b407b8bef17ce32d48468bcc83c316640628bef07962f9a081c39300120e8c5f3804f02062fec0f0841307f60fbc1fa842d0df21c2412086f71b9a0eec2798d6120910e8e29e804f0746067c06281e107fa17a47cf8b7a8bd314f411b81e1020603dc65a802d2056075c0ef802d1b1a0e7c02784130e9242d437d86f90e1217cc38f82471a1e1cb47278e428a7b0e8c11b81e100120e4c3888c83005a36341cf8513897e3b6481543a383c203dc65a8009046e00e41d185130e210e8e07b8cb5033e078411b8edb007203141d19045174d0e8e1d182370072067c06281e1020603dc65a8ba90a27076c38143a3846e00e41fe83ef07ea167c71386ed0a79078608180f7196a002411b819f07fa0fd41c98cd517de33b40628b9f005a07846458e3503b633ac2cf8aae83c308dc0cf800917de03145cf802d072633541fe83a30d061a143778671073e3eac25f81d103c10e8e7cb8d1883c300246d68bee820703dc65a81031d22343c3848fdb19cd040e20f80f7196a002411b819f0e2236746878709219e2e7c0628bee81ef002411b819f07de00541c980c90196030c5f7859916aa2ee4300802d073e) (ReplayFast.packedGroup 6 0x1f0a349c7db07361f520aec1610f0605843bd80df0dba11d40ae81610f1a1ddc07585250efa01940de827b0d251c8e43385150fd91b7600486510f9624043fd41b9837200241cb83930a121c7c0e288a88d8f0dbc682469180f6002420b88770a32198e1cd88908bd701ec29085250763227c1cd887c81bf04a4004865300f60ff41f783f50726037c15785eb0bee040c2f083b11bba378c0518603082e14942918be30fd2218c1e68b508c070fbc09483b107fa0fd42fb82af0bc237746f180a3020a01ec1c8801b072611e423a8da317d2180c070885f07a22d3a301c391072643bc3d445eb801219441b8846f10fe038447d87fb02ce1e62237c391072a17b422440df8012194c06f81030bb211e441680e510ed037e32883710ff620d406f80e511f611bc43f45d9920e20a406f87aa8b9b21f407288328b931ab442e885b0c8a21422aac11710ad14f647584e785a2344a232c0e51101105e458865311290ec66e881048747179c475418d831a380a1c3c3fd0042180a1b1c92f0ca2192c45c42c58bf2185403b8ddc80f701ec09483ef07220054162807b02520fec00f8576858b412c0f3423781c21eca0dac021002a1e840da4197912a1954457418d831a226c3258896831b195432688b6822f22cc3268894822b038c23c87b08163173443c407b858a08dc1fe807b01620e8c42d40b1872202c41b18c7300f604542ec8853022e1fac0c9819109cd045e2928856822b0e4400480b106c631cc2f5862500f61dd41c3839310b21bb43218cc510ba105c28a85270a3a2154425885307660ec41da85590aaa213c401854b06720ca429e87d3104a20ec6288197031a045408b8e5e882f01ec00488590c86217405883910c4a1bb4662875b0b92214c20b850b08ca21522e4c5590326139e4018339104911961e4807b01620e441ca839309e60ecc298884f207618fa1b1c0090bd6189403d8397004200541ca839306c6216437685ef0c861724327885d10a2198c79a875b082e139c28582f51aaa215441d81bf0766213c2a584650fa63bc43d346638a4e07dc348884a86c70d8c269c021002a14642928f3486c701ec42b4237858a134c11b83390cc608841b146638012194448088fe86c70e4400480b118e617ac32985d906c6225444f883308c622240c987f908ea145c43583b3114d17ae1c8839319710d8e05885d90012194c1c88393197231cc29283630a22148c2f581930fe61fdc3f683b308c61fc22f5c82d1062209c1d9846310550d8e1c98391197222442888523113a21941d98463110d08de05882370bd6198c29285d9101a227c2ac83628cc702c42ec8391198a31cc3318eb30ab2133c3fa4663872231cc05885d90fca0414267423787fa008400a823707fa008400a85eb0a423ab40da45eb80121944312807b07fa008437685eb125d134e1fe84d3058a0e8e19f80210745134e2698663058917ae3638204831f0e5c1c8818f032220dc45185eb09e11b1e1fe80211e52188410446638012222c36e45cf85261e6a269c2c50b9e134c19c86c70cc620dc05885d911460e443fe819318e517661cb83910bb11b1e3148021002a0ce433181b289a7173c010801509a618a40d886638a4a22c2314c5191161134e16280b1072e0e4475984d30bb3177427844d38b9e228c40883fd004220dc2ec8cfb032a1b1c39188b1040a147c45584b109a5173e16280b107fa00842ed862f0c360cfc104436387223312162c07b016200243df82c50f960d8c329864d0f9a1f3c2ed8f7286c70d8c3de82c50f9617dc15785e11bba263c08243638f8a0b143e58391072a0d8c3cf85cf0f9a176c33145cf856e0b143e5807b0f7e00241cb83950c4a191c3e783451aaa177c4854363858a11e43e542c580f61efc05880090ca2195432587cd0f9e3dcc2f285e70f861ef4071879f0f8a059c3bc42918c9222ba081c5df213501ee03d81030522057c3cb429181360fec00f82910242054c3cb410380f60fec00f8333063a0cd43e48125108a22c4148810302a6173c3ee429186c61f220f1c0211c1d01ee31485230a4a01ec0f18227058901ee00a801b00f6059403e41e3858a02c43148291063a0ff40108519002a149419781b304160cd428885230b4e078c13680cd0ef9078e05885a704da03340f18792858b02c431485230a4a026c1fd8391002a006c00f8383058a1f94402877f02be054c0b287bb02421e8c03e806501462d2a314c0b10c52026c1c182c5100205ac3bf42c587220ff40108015058a37dc18d905490030dec004880f1012192432788131a26204204dc3ef002a026a314c2910162002419783330b4e18a40b58169100118a618e833507fa008448786038b1e082a1b1c39103cd0b167848efe85170a441fe8021051608120f3c0a317b502c60f38603072a0b1403b859f0c5202c447b836304e608a449282dd124e435a058c62911ce079c0048397072a249418e90d709be3554058890e924f0c546b9492587fa00841148208921f243c492889b0c862262492c6490c9e22e2487c8b5116e191444b40b180360fd40b580b091e70c6c10448e7858a01dc2fb8e4711cd078e3cd87850f1a1e540df81e291cf243c16248018f0a1ddc06f8778858b0ff41f782c5045215ca3b5c8330f62037c3e442c5858a074447388010ed5026e04f815f0135)) (q (ReplayFast.packedGroup 6 0x100c7a9425d8842141a00fc625003d029601380a483c7168c12e41cd87962cea012d0e30049046601781188373084c54041b5806230f20c9c41b039905a61c58f4682c7007c3cd415b8b6211220abc4cf0fea1f9c0ca87e482a31e4c3c6839b0f1d02663318876803f037c00f809910ae1464429807b020621341cd85231095045608a87a50f7a038441441158bb21f0c071879e813712644474099822a026c00f8103063a146404c80b107fa008410582290a4601ec823854a8137007c04c809b0a32435c05883fd0042082418d81b9036a204c41c88a5032a439208ac3fd00420454104831f07fa008447980b1116635841a44115803e0ccc19781030b9a1f2204cc0b1051622cc1be864107fa078c143909701620a2c6b088b2803f02c406f811510ba358400480990c9e037c08a8851003e05543c4401f81be045400480990c9e214400f81610f11007e00f83fb024e037c3e9883b0c221a343df41158012026432780b10042005400d801f02220454487868f20d20d940a981650fb21eb40dc884105520d646bb86db0d5e40e47b5858f1126071440d41158012193c088815702d605a43cb877b0f3a1ddc08a81b90f0d04561b28797055218441ac830d0db61abc81c8f6b0b1e1e540e28782822304440b1816b0ef1044601080150036007c3e2815f20d1026606f83fd0042216404c832f11e5026606f8859106a064c04c81150f650266004868f01be216405888b707f60fbc00a801f02ca05440ad87df02421f2c04c81b9108e044417541b987fa0084310831d03673ca410241158f32057c48240b181be002431880b1121e04543218859032705ac3cc418f81c21f320aec7cd110203843da41158c62002405880df10b6243c0b5879a816318c40ae80b1055e06e2058c0090162063c236887d022a20ca0c7c8b10c8a2252058c5230a3202c4451807b10de0e6c440819308ba226424b888c8163146403b815d0c620024322818f112206e423c8519105e11b4058418f8a46002432285f1002a006c1c9818f03ca064c43b847308ba1eb429288850a221fcc03e80ef1126019417983b3037e402c535872d0c6a1b520c9c07702ba18c40dc847908da20a40d98193054d06ce236846310ea14640d982a78a4a1fba0d9c7ab0042005400d839303a201940d9807d16e20ecc288887a83cb218c236885e831f0024322807702ba18c403d839b10c6144429288670fda06e4413818f08c621820c7c19305ce01ec1cd85d10c1a10c4334818e837317dc1fe83fb0bc2377418d8622831f12c42f885ad054e0aa4413831b1079057631880df00f600242e4846d10ae213428c847510a60e6c42540df80f600241b880df0c62191c2e483630c0211d4236851910de22041cd88a281bf037c45c800902ba0dc445a82f1031e228c2e581b9223a07920dcc0df117200240ae87fb06e222d4178818f114606e43888461111a172c2f78fd11d2a1f844248353055203c436580090dda0c2c2938822837322d403d8009073622047c887510eba1c9c0f28fd10fc23a5442481b908b622320dcc5ef01e206e480641e58dda15e42c785890ad21c7c0e2876c831f063c004837102ba037c38988b8831f00241b8815d01be22e4376850b0e3e22d417882c905da208c185871100f615a413d818f10220d440f2836d0af20d3a1b6c6bb0eba1ad439384f90b5618121a8c39307a20f343cd82931945063e13d82f107260d440f28b2507a20f340c2818f0b4a328a1a8c2f10d6a1aec36b875d0c0a0e5c1ca85a90b8e341c6aa8848869f158c2e785a686171bb40df81bd0e3e147c2b442ed8012147437642c982ba00241b8851b0dd9057606f862901be01ec00488a302ba105c23a886f073611b4440415d81be22e428888ab114601ec1cb83950a4a148c3fe886f073622042ef8d55109206fc2f9834f055211cc3da82ef00ca117444680ef1aba1a7a06fc009072e0e4c32980df0dba057416487c50d5a105c67f8f290a32224c2d888910a4a1fcc17681bf0a46218c34884730f5a019447e882d05fa134c16042c982ba037c36e807b08da0b24185847506da152a185c2c900f60ec43ad42c980120dc41cb83950a42177428684790a32180443e87f90f62229c2318d5505da17cc0df8889108a10c407782a9069e0b2438a8451076621a20aec0df0dba002403d815d06a211b42f5830b0c0211d428c854a861701ec1fe83f508c635847e886c70c1611e423a830b0a1a14642cb430b8af20c2c43587ed10be2194430883d0b12174c21882a90dc73bb4433430b87621624371839b103a1fd444e87af110e0c2c42146e390321fbc43d87ab10ea20fc185c27b0be60194077830a8bd711d429285eb10d5152e43988a50736220a1a8c0090ca60e4c35684171036152c44285250012105c3f982ed037a09ec28885190a46224c44888630d220ecc23990090f5a1cb435d907482bb037c36e80090ca6057420b881b0fb214943f9827b0012105c3568397072a1444291889310c617cc34884730bbe1eb46aa80eb00ca2104185c2a91579057606f815d0dba00241cb83950c02207c3ee846d08c60d4443e88890bea1dd444f85210bba1fe423c8d5505da06f413d87b1108a0aa418586e28eeb01ec1cd875b88ea21aa0aec0df0dba01ec01080150036007c23a815d0f8214643e3839b08da) (ReplayFast.packedGroup 6 0x1f3a03ec16307261664058808101ca149428c851100fa054c04d845d0d26152c24d809880fb01f40b88469013501f6072814f01f201f43d688851082224c3f9889b00ca0bcc2fa80ef0d3e0aa41ad81bf1ab901f61c984af069e0df432687b7111e22b403284728037020400a801b021601f429285210196054404040cb8102005400d810b00fa14941fe83f50a2e164c07280cb017e176c2fb81e11bba186c010839503da00242aa90c104dd0786040816301ca0e4c15982f1017e042c13a807705a60b441fe801500360fd403e85170b26373a0aec0b10102040c2ed85f702c60e4c30a88eb051a0bc408580770ed502c604081030bb6058c072801500360e4c0af815902c2002405885210a3201f42aa82f111d502c600480e502c205340ac815f0102040c2ed8163002a006c1c9815d00fa0bc4475809b08ba026405881e082bb002404085db0a4a14f42aa410381be03940af816501020e441ca801f02061784224801f02b9040e3e68081106e040c232415188da0aba099c5d90f9102c6326854a812b04cc7794081812a039400480810de205ac0d9408182a2025405885e30012058c07283ef07220e4c2b083fb0a3a0d240c6833d1ba20d4c0b38081058a044c5a783d117d10d4e0728015003627ac77e433d867e0cf486143518f9e1f2c32587be86930cd419890c28637092c148c0331dc106ce14888b282a305441b181b281370c6c44d809b0fc50c6e18d87d9092e1f5a18dc49b09422212181c8a5110e12843ed42f5873621d20d9c0950161054604a80b102c602542a5815107fa00840d9890903c106ce3258008812b02540d980e502d6037a178c69516d9025604a81b303790b1616283cd07962e6a162cb9307a23342157c3b102c50a5e0cb8008851b0e5c1ca82ae836706cc04a816309ce0d641d841b38366139c14b407180e20c0a102ccff040906f634780088367007c45880958bf203941fe83ef07ea01dc0de801f051a0a5c04a883706360d24424860b02a6057c6f187e10d1a1f3204ac0e500ee0a5c04a83fd00420b1431081b2858b0adc072809510290a360de801f01ca059404a828d10221ed445a88a305ee0d5c2e587530d8a0b1467c8836858b039404a83fd004223ca146c0e5037a02540f2c3fd0042352c10241bd80ee058c07281bd01be352c4758359052e34542e385e70d2605440f082f106a60794414887910320a3440382930ace169c2bc858910f6071488e876c851b09e41f58cfa83cb058c072839b0746038c0b384ce837b01dc0de829701bd06f60de816300ee214c1cd81e5109906f603b8163037a0a3400487fb052f178c475428d80ee22441cd887703cb0d6406f41bd80ee00243fd865511d617942f1815082c721ac03b81bd02c60794146836501bd0a360b181bd1096218c20b886c83cb212c43188730c9a00220dec16301ca06f40f2816510d601dc47585e50bb612120f2c1bd02c6218c1cb839510e621ac03b80090c9221b42fb85db0b8a186c1fe80211205058e0b1886a837b007c437416382c61fb40de886d05ea002400f886f058a21942e586050eb21ae40f2828d0ace169c298858910e6192c19a884a851b21b43f68865100a42fc40b851f0a610796072828d0526205c6a78804837b1fb40728077095a0e5c1ca85f708f2146423181e5003e1ea443288610bae21bc17980ef0bea10c42ed88eb0b8a21cc305861b107a0aa41ad829710960d441468817037a1b646834351803e21bc2fb80771c8e007c43785f700ee0e5c1ca85db0b8a186c41e82a90c16146443285a70af21444371429782d603920b1c1630a4a21b20b1c0e5003e21bc162886502c6172c00f886f0012074439180e5052e01dc178864b0c0a21cc3a887531a9623ac39386c5102e179c0e288270eda33ec2bc88050ace169a162c0e500ee178c00488eb10e6192c0b1c16b109505460a8887e81cb1e5c1b682c501ca1e3c3cb807702c61794475845114b60022162c46d06a10546436839b1141039621f807b01ca0db42698479058a0542269c0e506da134c23184d9058a10fc228807b00121e4c2a5839b0c9621b226cc163072a0e4c30a863e858b11440048a590f2e058c2f182c489a7039421f879706da0d4424044cf8f520e6c3d740e588a20db423a847701ca0bbc17887b281cb058c07284cf0bc61e4a267c4510f2e0024267864b0a362282267c79700ee058c475851b11490e8e2f185e7105d03962eb845102c60e8c07280e30f3e1ecc19f86050f461d4c3628cfa8747058c1d188350f66038419e87ca87471144004864b099e1e5c03b81630f4a0e8c3db44cf82c603843bc833d0f0911ce1d98b8e855f0abc2f385c4882f1954004436d86da00221fdc39707221584278436d86da105c3c483fb0f21065e0cb8856882f058c2ed84170f2111461b68788882f0db43c481630c9a1e5c162c2c50f390fee32a879886fb213c24b885c869f0d3c3ff436d921a058a148c29111290d962ed88ea86c7179484d43598bca23aa1a8c07b0a3211d40a8434f869e126c3e8434f892e03e43f84349872e0e541578c6c81f30e541c980f908b10c761b38e3c861b303c1e58c1281bf037c00f885a8163007c05888b88617151c35142ed805a3faa173c5ff13110b261b88f14837306e415942a780660e7a0bfc4d902fd0a2e2748e04850f))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc73c8c72827f327401488e900ea05e43368aed1a1e090468c9035183d04ce0648e50822304d46cd4103826a3bca076c0c5203d037e29d83ba806f044407680df02660e6c1c582f5010e0324536822f0082103401b80cf2196040c25f835703a904ce07680df009e032469d83f3045e04ca06fc0ed0222154c1cc80df18920d6c0c7804f0df2413463040df827e3f9c06f40ed822203b40c68c4281db04441c580ed02ae0bd629c8fdb22421c220abc15704ea0acc0c68c07191e2b6c71d41d594f62e8c71d8b5881db04440ab827503aa063485a8ad901d907560888157031a26ba0abc553000e04fc17a8c06827f013c74487091a1e3ac2099cd470df10446099811120fe317c0ab8ba1027e0e5a0abd07f019e032473b81291f960714619411182ae04440038cb106c60d4a088c13302ae34fc05d811118922ff40c78edf18c1044611e802d008204420abc13302ae3f9c5d0415782663bd469f8129017603145ac81d516cd04ce09983930722055c1cdc0bd17f9055e0ab8c42872f02f46194393826600b41c88c49211a310a1c8c13300960e2c0438393072232321c9c133027e0e4c81a8c0685db0bb46934393810e012c1c5839182a23a2209fc0cf005a07148308139200603842434133827e38445ba81331741071602781c4827f04fc81a8006827f04fc5ac80c51ca230ca09fc39302720e4409f8407072b12bc678439396ce00ec0628f4118bd0e4602781391d6204fc341869b173a1d7c77c42ed8cde1bbc17643879c6e331a1bec3cb079e2e2a1b6cd51211e2e2a1b2c4ad1c4903b6016804b079e103421686f901da1c24399813e86c70f3c7ed87091a1e36746194353805a1bec7a681db06a5037e2a9840d000e2d6401680de86b72ff40038c5086b3001c662435783ee37ac89c4353805a0f3c2068f4d037e03e21a8cea916a10d3e0c78539081a0f2c7ed870f0e82197c3a6802d216a0c0a099c13303110d2632388e4867b3cec68c8137048223b40934337981238a463a43318be617d41db4303809e3f6c38486f91a1e03b479d42f5800e30cc6a88c1485e300447a442ed873e12fc162c4070a8e34b2157c4fd1d890ab66478c6b031e301a155cbdb16a20f7c1e788d685532f4c5e48d2716a10a9e18a820881e717ec2fb85308013002407940fb801203ea14cc00921cd0a5e0048618834700240d1429580121002011c00900450a4e08486390c450a3e01f84e90a7d0a361878269040d098e3858e88846f08ec7fb420581a613720f2c6ef054d07862a083cb081a3a248658709097e1cac71341d5809e033c0e2ce8d1d6106f61e5840d07163a24865870b031600320d9c24b0df1065e6c2880a831f36747a88e88831b0f2c8854189881a0f2c01c90ca82c7424455d415d825232ba0abc40d0716012c042842d02a300ac38587090e1a1bbc338839f03120e72099c407165d03b637d81c5079e3d3469882f301d9045e20683cf21962b0474486fb1e9a12c42eb870d037e19c47ad82f305d9045623e852308fd044604380cf0207012c20683cf07161d247a690cb0e16074425f8f6081f3432c56085d71d71037e06f8f4c81ef0124209802b03a903be1e890ca81cb08ac14340df83a2448c86540b182621b4204dc0bf21a5026615582ad0cb902462f682f90581020618c8e6680fb14e455c407b801237fc8168d0480eb0f3c6924073805e028c048406b862604c4010d0c90415007e85982631b7d0056013806a801301ec004801501bd006e01690c6802b007c00a8009003622d423880090205006e00a85ff0102006c293851b08de00243fe88a30ce620da00dc5ff00360054236846b0101006e00481bc802b002400f888101ca05940af818f0f69002600d807300ea00540778008802b0cdc07b807500e6006c0728009002a059423d818c802b002403a8073003603e400a81b308ce026a00ac01b00fa01d403980b101f205c41e480e500420054293851b05323bf42b381b10662426c0ab8099190903e600480e502a603be2aa8523031902c6072807500e600242ed81b3031a0a6400d862d022101d600d807301de02c407c847708d60cc423a800906a201d408a864b046d045607087b681f303bc00d833100e62174230884f0662039425081550fa503be0728161003611dc235811480eb220c43f864b109901ce072807502d6185403985f9051a03bc6b0834081df01d4058c16101c901d600d80f90a52039403a80ef00e602c408b8295052d045e07283ef002a3bf409a809e81f302c430a809301f104461f28efc81f301cc2fc8615051a02c486180f901de0ff41cb80210726081429640f9872e0e4458940ef83ca01ce05880e500e60a4c2d3832b070d032e01b90e9073d01ce058861500e6024e2ed862e80e702c42fc8615051a006c072809300e60cfc3e48fd30bb1024e05880cb000e185407280cd0126350400d80e5001217e430a828d032e1f2423581670bb1032e00485f90c2a0a3400d80e504ea0a3c159819706b211dc19f8132816317e42b540998726176463e8ff1179101f61f2801b82ba02040b180e5003611e4236815508c601f428c86930a960c0c25082f480fb02c404087c908da180c2ec401b8102176c2fb81e11bba186c1c98163003602c42cc80e500fa155408b816502a6026c22e83310bb203943dc81110936) (q (ReplayFast.packedGroup 6 0x1d401b840d031e433c0c4870d097e19c407c816f041a065415483cb006e2ecc156c0bf07ca3ccc46881fd03da0b0436485af215a3d746e1416f806e008403a840d219e1c3433882a9006e008403a83cb1db6063c07c840d219e1c3c36183cb031e043601b8bf5176602fc1f28f3311ae23240e885250ace0a1446c865111b503e60038bb480eb043407c8075081a00841e5803306b20d4c5ba40f980ea00840b782ad081a0f2c019835901f10ab62068021079600cc1ac807502de2ce46478adb0762301a0b7c033104103e61e5840d1d121c2468786f71a323cfc12180f8821b103401083cb00661dca03ac40d00420f2c01990cf1e96083c03a8c2f16e901d62068021079600cc7a5820f041a17a4094802107ca15e41e582ad192202fc245402180ea008404dc03717a5008603a8021196601d46358075021a026c0b7803119620f7c20184e10756004c58b8af317062bdc76e83cf006e10343a58f4b0b0e0cf61068ffc82df06d41e78b82821b01d4635809b00ea3a9c65889dd0062020c206838b042a3d9429c86750d9e30546878f3b092a293204dcc9d00eb043403a83b720c619dc38583f5200e083c20680311e960f2433a8d0f1b3a0fbc0b78b39095a12bc0858ab7184202fc79981d103fa07b469c8d9f013505be1db8075041e418c33e873507ea3c0426484c3224a0e2c33a80831f36183c20687410a72197c33b870b200e00c47a584af02de12241da80990c4d026e120809a821b01d41db83f507de418c6e386770e160cf48034107821a041c70443f587de008403a83b720c619dc385840d085e12bc66643ef80ea0edc01083ef20c619d46878d9d08923a9c1fa820f081a00c47a583c920c619f439a8f01097e449433a87410a723a9c01f86770e16401c6878d9d0d86083c6b883fd186d11266e39063082f19dc3858b9d200d10065d283fd8b4e194c32282851c4215fa1f7c075076e00841f78ea719de00c420690df0a910fbe6e38ba2876f31cc03a8021191e0edc1f789dd005e2dd401b840d079e1d2c7a580a30dbe43921f7c3fd07de2dd21fec2ab180d0fee0178548876f0fec4ee83b687f7301c0b4c5390426020c206804f1b3a092c6c586830d0e40dc6d38d8902d21b0c21791250c260a0c83286450ba20d5203ac075077700dc5ed407580ea0eec1ad43bd895e2fd21ddc037211e27745a843a384d2051c04d407586b6008401b83a317e62fc45d98d9d1d4e1a145a8867100e90e8e01b8bf3176614e46ce824b010a013c3418d0f206e05a43848493200d037e246867b0eca1d9a010c02101be0e8c1dd8c1f160a2c041d843bb993a31cc6e38b8a8747037c01083bb16720ef41ef8af7182a0e8c65843bd8042037c1dd83bd1d4e0fd64ee8c3287df3a9c64643bd8042037c1dd8b3907be0ef46e38ba114f60e8c5ac43bd87be323456d8c07074715042cf8b17080613846ca842507450eee1dd83bd13ba30521dec40d18d62e0c0188215079e363c2578cb487770eec1de840d006215244ee8b8687d7153c08443bd93ba301a1ddc3b7081a00c42a4839b17390ede5ba839b881a0f3c013835881bf008401b839b175a2f0c5428bcf150e037c1d8c0bf1dca07f4799439b806e0e6c5e943a3852e0eac0848013055d0e7601b8bf0873700dc1ad908f072227745d9419d895e2f8206fd08f1695008601080df033a32741b2cc73041e00c45268363895e33220cecea7033a32c46358215006209be5b58cb4833b00dc7538f2504de418c01886751a1e2934085840d009e348c1208eb107c612b42578ab7168a318c2a6854f02ae04248079093033909be7538f25192212bc0178a4c82af12440ab419d87c600fc80783a9090a143484a4173806203561078a4c8043037c01b8bdb006e153c2a683e315222a34027840d17ea12bc21787091a1e348c79d8eb1048204dc5df813100420c64084803f0752403c1f880d509c9037e0b98b83033a05cc06f8b39009e10345ba8a7b17162e848318031041e100c27085410b3e19d42b68d0f0dee348c79d82410a9e0d8c1e483a70756179422281090026186c1374363881a363c24c8fd886af042458b4173833a05cc094874a82e7067401383cf01be00dc05080cd081a0aac6588c9d050e08340b942ab804e0f3c20690290e923d2c38482771f45067606f8037014203345f8859f0555037e06f819d1706037c0ce839102521034109808f0cee1c2c5ce842e833b04a43a5836282e70d5c6df40df806e0284066836507222e0c2068037014203345ba8f650cfa1b0c10980310a9212b433a8d0f1e7604dc0b98371050a07640278d230486091c042838b013215e453c86f7009e0e2c24a84990276067406f83bc872f04241d34393805e0d621c8c03716a10db610a8c6a86cb0f3c206802906c60d64635821506ae3d921b1c03706b6423c5e9435b806e2f221acc2131e950d5e6c7867706c90cf62578b8c81ab035409042f586b230ca0e1c0c9025e39da0c6c0d9001900de088803707960f3c0768b8a82af0c6419e40379baa00da09fc1511fb5021e86e8c16806f04440768037171604fc043804b017a087460f8f71026a004c04e83f3033e12d2043c037171600a40258c51010e033c1c58c9d06da1d2438587090df6003425c81c307161aac3968c6909f104fe01b8cc5026600dc6288087019e) (ReplayFast.packedGroup 6 0x376133804f031e003401e81f701b9099e1338c9d04ce003413883c91bae307a138c18d006e10341c94267831a098e2a98037081a0f2c019800706b230520c7c037031e385c64e818f031a103401b8213011e19dc385842f1c2e0d8a0c7c00d031e0f241318dd70619098e0c783cb079200340c68037081a084c04786770e1610bc6eb84af1841063e7f8803681d3084c074418d801a0a3c0c6818f198907ce2f48036839b311c051405583ee00f41f2810b1b463e8402a8381057a1a2a0c7c00d03ee003401e803702fa073208bc54d03ee00f40f98df720360c3c70f8267214d037601b80330796020c006840d07163ec456081cd0e1603747aa40758c72167201bc18f022e003401b807517b63a243848d0f20a2346203ac117001a0b1c0c7804f006e10346818445088e2a4454685c517ea12bc03a842e83c30eac1f9901a831f00dc0c78bb283ab263c084418f822e37240064117806e2fcc08b818f03aa0e7401b8e1103c20e445d9834f17b50786718800c83ab00340dec1f10aad063e08b8037037a0f2c5ed803717a600340c78037037a0f3c1e4839d072207dc2748bb31b3a092c3438741221212ca0dec037031e2f4c7ed87091a1e00dc6ce8bb2831f003401b818f07920f3c6eb8b50831f00dc0038bdb001a064401b8a8d031d066609883170245063e01b8b51001a13a401b818f0df613cc587817d008a3f6c384853907160f7c68183ab07e20fcc54881090de600a45df8f4d0632074410490e1067237ca0c7c037000e00345ee818f16a606461f18dd6831f1bec279800d09d200dc5498b391a0611142238b0f1d39045e01b811717e50636754800c822f045c0c5c00d2062061e72e816f864e38f208bc117030e012c1e7803702de06cc5e94187806e0d440064117806e045c5f941579bf2003208bc1570aa6061c01683cf001a061401b840d0e921bec08b8f4d1582432c387870915162a3c27a84f703be175c3a086f709a23dfc390844f089a19ac6af91412231061e0068df90775055e006913b0721043e2a380b98452401203ac7091a1e3ac40ab8bbe803f0dbc138400d806e003400f8bc8801b043c05c8075001a09d4042802b00960f3c1c586fb0e9217cc384809901ed043e05c8075010a0f3c206838b0df61d243848d0f0dee346479d8f7f0afa126424e8f4e817301d400f800d006e02e40b7818b01960f3c3a6839c817301d400f800d021e061c1e78037031a02e20c5c27505662a4471d8bf28173062c06185a50171062e13a82b30315063601580c30b4a3a8c2bc803717c218cc4728f4d20e640e47374187806e3a8c5d6410f803e00dc5f88075079e003413a801f056600dc087818702de030c46b83df03172a1c71d8bde830f00dc2d18bf2821f01d400f800d079e10347ed87090dee3dfc01b8bb3018614e47ed87090716448401b8bdb177e0f7c0a0878b1182127435b40cb8b4a026e10f80ca80df12bc0374075801a00dc00f8e1116a1007e03a800d003e0f2c0c580fe80eb003400f83cb01fe044c77b80751ef604a405181411afa2e8203ac01f0cee098a00fc09b021e06340068275056626bc01383cf003e063c1068aea803f003413a801f041a154c05083af030e01d200fc027079e013c041838b1b7e007c33a86770be60264052418d801a026c0c6418f95b6309c646418d935e062c603410f813631ca06cc2351f19026e00680d90136043c1e78c5b042a3a8c10683af079e1034050818718be3f546878709072a10aa0c3c3831ebe3e640988313084e0d1c1a082970bce18ba087c0d9001a043c10a8e110219043e04d800d006229347088b9c81b3026c006818d079e316c10a83cf0062020c2068cc50b4a0e0c06c8cc71ebe1af45b78c5102f2074478d8fcf021e3fd206cc3cf009e00c4041838b1e9a3f6c0c3874b1a621c2406c865c831b00347088b8a8317030c1c18b850e3104367518ba08137003404d810d031600c47a681d1018626ca0c5c04b079e09d41598031081a2ab40c58c350b4606346198c27041a0234763867503a21bdc8438c04831b0f3c0188aaa83172ab413a82b3006206d46198fb5184d043604d800d1d46384413a82b30219062688b8e3a821b2e840ea84171ec903e60fd85a5043e09641c2905f053a0064009836113c9026e00680f9013608342d280cb183d03e604d82151989032e12b80c31f19026e7088b8b079e316a03ac0a30e95014e2d18275056607ec01f8a6f00a501a60c680688043028c862400d80ea026c006807518d500360108075001a196c7e0819120522e0a006c021001a385c7f6804f0066020c1e580ca801b003403a80210796196c7e0820d097e06541568c14801b00841e5873900ea0e64043800d1fd9032e2068b6501ba06f2006c39907961ce40438e17009e00cc041838b0312428c0c586ef001a0374800407580ea0d6c0108075006e3a243868671055200840c4810d032a08340658039097e03e403a8037031e2ecc5f9859f03c1063e1e582ac821b032c0108e890e121bdc687870f0d861c2c35883cb0072062426280f907160434042804f1a323cec79f8fd90132090412182470be603c427c872d0daa076414282e5033205e41c7410d8196008403a8e890e1e1b0c1e5810c82df00dc5d940cb80423a2438586ef079601d41cc8037019503e601083cb1db6))) (q (q (ReplayFast.packedGroup 6 0xa5e4bb893d04f62542143c9d521322722142cebf006909c64c890bd21722682133c9e30d7e292c3238a1e84c717f486c421f940e26ec13d89f082433b0409041f3949229143258a1c806b00d400a81f3199d013e024841d1f561a046914035802a00d40f98c7c806b013c00a803503e62e4201ac035047e101c00a802b03e6336c20784af050e3a2c65c84bf1b2508666ea8c4c83e700d42038e2f084215042cf85011f0907be02e8e9b08c20f1a0eec1dd137d00d601a8c85006a0054667803503de2a242cf84210a8214046b58faf1e5a0f6400c8f071cd21824229852b031635ca0f7cebb006a013c36080cd03de083c65541ef8b3e08a446541e59282194c49c41dd9396191c4e641c580ba3b0a0cbc05d1b0500d6027803516ea00d400a8c7d032e301c7228f8b048231cc73083d11f7d065e01a80151d7631f201ac04f006a07740cb8a7b0842154c59c85411c8a167c28082411ad6103c0e283c904ba40641e18fa705c22d6402386091a46394c34181f90cee418c5c141c5881e3e2c5c58031038a1dcc5c141c59ec603fa0cbc1dd006a154c59c81c503ca07bc0cb8e451f16090464e90271cc1065e21083c9071a16840cb41ef83ca087c2578f8b19910796722824103dd071601a81c51d7608620e2c1dd006a0f440f981c5182a0794764421f9fae1c246878ed11cc108667c58c1e83e73d8c64b4197832e39120f7ce6116be1da20f2c0471e59077601a804f16a200ac0e28bb3009239142cf8f8b04822f6c7e383d10d061a143778671073e2c9c7d54037880600dc2488396839b112c25141c59d7600d20dec01307510256796805f0129065e2808eab04c23e9c04acf0719ee18247294035832e005401a8095194a418c33b870b202606c62578cda806b154c59c804f002a15040d88be320c619d433c8d0f1a1a19c45c88c231622104c7d48e4307a204dc2cf8cb91b2a00d43928c548363013c00a8be3002a06c45c88c97194906c600a8541194a3a8465c404f9dc6013a0cbc01517c5013e7578f77009d06462098196809f0054667801518fa0054753804f17c632e46118ca519b6083c0c6c03316d5062e11482a682d309042ce415b8c96267a07cc4910df903960678d4c802b005405cc383046a168412c905f16de35842ad85950a1e2c3204ac5a1043e408c82f404f84ea0acc2d081fb07ca29bc07c403589c2100c58b83df0756004400982af0bca042430d8acc802b003400a8095198100560068cab006a02242cf854101ca30ac0278b99019a0f3475a8c8509c6089471e8ff70e562b0c00a827d06422352027c00d006a32ac0728c2b005e15047548c85041e418c77086750482343c05c804f001a3ac462c40e5806a003465580e517323ad475f8c8481cb00345918b1f0761029622084430e3502561148286806b00340528cab17d200d40728cc0806b003476f8c85012a2e6401a859f0a82349c1e6866f0cda1bbc68786f71c4e0b1468c83b91e7e0fdc11584bf09aa137c120844b09e60e845768df50b2a10fc00e843d1aa90256006803b012a316406781c502523bca074c131061502962cf800d19562fa46158edf190a3d0c01a8cc103ba2e641e682ec812b00ec04a408f8b7e056a034cd611c7900de2758294801b029400684e9006e023c013804b079e00340528045010610341c590290e9610b47a581d10e161c3410681b10ce205e4034408f814a023c01b800d031603a40c68ba302d238c45c1418d814a023c0068d0314f629dc16381d481d30034052818d1c6200dc006808f014a03a4017818b174614e41e484e909de10345c182131ff215246d2867d0d861d04200418fa23637f480d418d801a023c6e48b588317023c00680a501d20f242778ba081d303a47d8415796c6028a074c70b0cee055c01b8e19041a03a20abc157001a38c405241579fde055c01b818b1c32023c01b800d042607345ab4157811e00dc006818b02ae2da45ad415782ae02920c5d0b7006d03a601b802f0e161c2433b8d0f0116346409480e8824b0e0c0be8257215e155c10c84b503de0fe474940e984820ffc05140a5811e00dc006818501d204941e78027014a2bfc581818b198a0e6c0c78303070d062e0c580e9024a029401b82ab193902960c680370142345c1e7800d030a2bd45788fed014a43d40f2418d855600da092c0e90142023c01b8b8b06fa03fc01b8e170066023c2068b8306b204945d040e9801a03a40c681bd183d06360748275056600dc1e58113031a064468b8b3d03e638ec7ed8cee83e730bc01b419181d20f2c01b80ff1d0e00320c6c0e9006e044c047800d18962d62074c08f006e03a40c6818f993a0e6c5c5418d84c603a607482f5024b003401b80f589da028a074c1f3011e00dc3a58b8a811f384404740dd83ee042c02a82f10621023e047812901ba00dc00683e309d237a41f880a303ee042c6d182f101ea37ac1918124811f103406e83e3001a13a4047804f006e00bc04586770e163c0c09b906b04cd023e06e800d011e064460a408f81ba06340068037081a084c074808f079219d433b8d0f0e1610bc256818f1e7604dc274826783ee042c6d180f51bd60ce41978d6e831f03742068037031a084c04786770e1600340c88b87085d037606e8c9d04ce063c0c68037001a084c0518e190cea343c79d813716c5) (ReplayFast.packedGroup 6 0x1e404d80a700721b7c31980150a8e08a4146864113ce083c6428e3d0146267c06c831f065a28b43298a5481b329240b088e4813700e4053809b19550356211805d095e106c319870f0e12129c3a0870109e638b41e383e90399029e00a827901aa029c03c84af0c6600e40e080d90c6612bc52481a3083640d4524800d11ca2d340aa89e9006643140ab8b708347068c80341c1883600b41e881ef1581035600a827900f200e425786331492003480381a31971029e0538039002a03540e0864120e6061c0a38503001a2dfa0e0c0d5014e01e4319803901b22e0a053c0a700f212bc20d86330072005401580d503820f4413f870b0dde400c1cf84bf040a07ba116c3e91ecd0816320861d1ad241cc0a390bb0ade140c106800d01f22f420f7ca491476239423b8161123a03844cf41c1807201e431984af01aa00540e0864120e6051c281800d19310706524841b001a10bc64c81a3894e13cc0f74187817e061a06cc0bf11c9029e01c9035014e036404d8bc081b300e481a8bd300f218cc01c8015046203620c3c64120e6051c86940d98186239481c90730541029e0538039013631aa053c0a700f200e406c8e8722762e0a06cc23b042e00cc257841b0c6600541e8827f21962b04862870f0e1a12fc2eb81290e821c14338856f0e563b547dc8625149228ec32b8461202a17bc5218241086245042c140a780f218cc01c8015014e319406180d920e62392053c23b00f212bc2a98b39083618cc01c8015014e44ec5be8a69030d029e01390c502523ee447280c3193901e603c80a70072005481a81a3081e12bc4f48bf28347005401c84af081e331c81a8bf3191e00cc6238020830f030c06c825f04b608d41c182a5045a070474980590e560b0c0d1862b040904b624f877081f30f446c840d5813600e2053c039002a026c65940398072029c07c80d5025a18cc0c3824115da004c0814187802a39e4728823f026a03147dc89f5173232141f381db20ae274a07cc18701aa04b43198039002a03e45d8820f0452279c13cc64120e63de207cc18701f204b406a803917d204ee125841b0c66085c107906321520a4433e867503b2074c36187411a1e0a0c59485831e620dcc2f984b709f604ec36641878072061c64240f981aa04b401c8bd9183a061c1258c7120c62bf42a98b390cea343c77480f9189d04b605380391955035601c8079802a339201cc0d50c6612bc01c8187014e005409684071ca208fc17780791492279c0b5827914590bbe2038e51047e04d403c8a4913ce27d40b583e7145a415c13e89d2825b029c60a803901aa103c257842f0e121c0456a8633095e101c04480151ca208fc09a80791492267c0b3815502d624744d88a2d027a0bbc1ba86e50d4a04b206ac039030e005461a8c8f198e3944062830f174500e6257840f014e0c7401c8c1513d22eca01cc31d062e00e405385531672061c18c840f095e0d3c12580d5085e1c246878ee9177e2a4407c434f863a0c5c01c80a7030e0c6431984af002a0cbc541840f095e154c59c842f0e121c0456a80f917750cbe20790c5149a04a41068fb9149223940aa816b019a059c4d88a2d00c6247409e813b05de1d1a18ec187180e029c0c383170632103c2578c6b049610bc3848d0f1dd2154c59c8c4315b603e218cc015191e005461a8bf3007212bc06a8cb2861f021420784af061d0c5e2578187081e154c59c88dd160a03e40f38317218a06445d640f9845203e218bc1e7218a2ef2053c133014d0c3e1c483d11fbe01240a840a79c22029a0cdce9520e6066a053c0a717d2029c5cc80a7046a09d41598c2b164603e46858c5881f304c407c430b9faa089638e8ad481f303e418540a7844a061c11a830f062e029c5a88039082200541e890cb097e15bc6b483d11fb61c3400686331476279c74083d9175d029e01c8411192e2e7421790c50e1204a468780a3046a09d41598f991afa0c2c1ff8ed3026e124424782411ae6029c52e43179792325c5ba430f802a2fcc00a8c971745089620784af085e1c24687822516962eb47ea859b0e2e2ef2112c187095e103c21787091a1e31cc01890c5183e2e2c11a81291cc209041ff81e683e707cc11286550c9a294a112c1f3145a19245144187830e005411b8e3d1a020d9c82b82251c7a138c80b430d88a60efa091c1310245061e0c382368607009c0198b8882b7266c0ad897685db231446a827b119d0a1684f899a81a70c7482b4015850a005201ac0d31eb20c5a00ac035002a0bb418141638ca6058a05cc5bf01710a66008830e80a70f8c02940e78532039a0f7c42303dd062e2a8818a8553106c39741e394be264a0d7c3d903c50096110802482c718341aa40b98b6e3512034c0850b69005601a8ea90b3e00d400a830d1dbe02e4066816319b601a4154416f81462f8a0b1c59f006a08dc271823b0e56058c28b816e82c7167c2a0816282df167c01a84e3047608dc0b781ae862f115407e4311895e328a187c43b01f61162186c3030b3e10842a0850102c50c0e2cf823700690bc602b83db1aad0aae52282ab148d0bb61908e3c84bb108412e82ad871a0ab2172c9d50c8a193c4eb42c5895e32aa157ca49148e191c50e42ad9e0e3ce417042ab8c862922154c8d511c2192c47242a791c6238432888d4853b25f44bd864312f1)) (q (ReplayFast.packedGroup 6 0x2c2d38f77006603146718c2b199e3fe4148854d0cea09046878f3b026e01ac09c8c5881cf19f41aa8674818b096c1078c8680df002c03b812c8017002c753806e814f418c642406f801600e409e403d8a8e08a477d400b801600f4658400b827a01bc00580a7007a03140f783d70eae12bc7bb8117081e039c5da4117991a05cc4f484111871029e037803d061d01be671803d80160a3c0058e0d0016029c3ab813d00de00f41628bd301bb31ac018c2150062293460a40a780de00f4043c00d194901be655803d807a04f400589dd07c201bc0438bab001a2f147bb8380810f01bc00589dd021600f409e8211010e3c4c0e8840f176612bc217870f0d860a04125831c810f01bc154803c80df00f409e802f117900f600589dd17d230ac5908b1d190a418c33e86750d861d0468781bf19ca39546868d0f17d230ac6678d191e761534120813700d6085a005c0ed03a601bc0058c9f010e00346538e2917aa00cc09e84af1eee32dc319832e801701bc053800b007a074c085800d065a3262053c06f0016029c01e81d302160cb41b040a783a6029c714803d02160cb40068c10814f00cc0068413007a04f4579810b07ca07dc1968a6f014e431406e8c44814f042c01e832d001a0c42005c06f193a01bc5e98e2903a604f4037800d014e30445ff8f7700163062053c033095e0db4526406f80de074c08580a7007a045c006832d1975045e0378e29014e00f40858b3903a604f41968116840b3f0c8274117801a042c6128da3008e12bc209800d162a10bc3848d0f022e34a466e40a780de074c09e80a717ba081463a40a780de074c09e8e29001a029c5da8be508260f6c7bb84af01cf0df45fb40a780de38a40e9813d07ca039c7bb80a7066e081620781cd895e27a2053c413095e27a421780a71925039e0068c25039a31fa037c06f01ce2f6a053c24b014d039e0e9800d00de04f4085820504a200f419680e684a3237445e42058216081401e832d046108161f2820504a23ddc0e68c7684a3003463781cd895e05ca073cafb183602fc07381871fe632f2037c25103a604f4085836f00ae3ddc6d18e29039a2eac5db8211099601ba1c0c40f179612bc1bec24b06eb029c21741cd979207345f9436f84a20aa40e94251827a074c01988bc83a732ac07681d31856001c66041d399c6074c1288be886371a6462c42518426015c5908b1d19823f2433e86750d861d0468781bf1e5a33920e9c1d319c5085e3928c5883a702845f48cc1199e084c0198ff90d32074c148867518b233941208d0f0a9a0a0c79d41d987020dec17041d3999e0c6c615413d86ce3abc1b38ea706de32d41b38bf500ae042c6d180150aa6339c59c813d025b438c096413d875e3324026c21719e60e2464884110106418c1b989e90cfa19d40ec81d30e82343c5a38c371a523cc4125804d027a125424d86d50d9e1614396825086e742a461b412d817e04b21b7c2c319cd0d9e0028cb486c300345e8435f8bf60f121adc3c909e63a6a1aac6c30e82343c0df4353a1c62bea1a8c21104262f0a0d1c48d0272068a1a7c02d0e050cb60fb8e1c82c73a447a89006800b33c40b1800519910c660068cbe854b416463b4005854a001c67380051fce30dc2078ba5060700b406c83d10a250bbe2109126854b001c67382a505de003463e8b75180e0f440248e2b0df2392464742ef9a6e2e92152cce7000a00347ca8cda82af0e240ab8e90809f376c1208d23009e3e94341425d9bb609ac12e4231801a32e2002cce7058608c415281630606001c177831921d22ecc7928005063b3ddc5f9431983de08c2177c303000e08c4152840f042600cc7a583c903de3ddc679800b05dd08c61528303000e0c645a88bb307a238ac024823117e50c6620782130066435418bcb9d0a910c0e0b18cc8854b0a940b1830319823ddc5f4825b1f9219f439a8c851e463392181c1ef054b058c661800717de0c0c7fc86751a1e2e6461582a5083a38e47248ce4861f003466b416399e204440b142a9801a2f8a0b1cce702c60aa45fa42ef980e081464742a985520b0e0068cda855327741f08f7719e6081461b416397ea339c0068cdb0552339c207816316f62e744f44163804e390433a87010cfa1b0c39a83d319222d245a281db1a72416c1208163186e08146d58cf282c7103c2a48b4504261bfc3b184231fc60714281850519e6112c6318137028e41f41a68f01091a12ac17184c902c50aa65fa8ce7001a336c5d282131c8219f433a87411a1e2d245a28d030516111c1f9817f02120aa461b86991cc2318c120817d01710aa614583ed1a062d145a486ff0ec60174279850519e63af42598c2d048207d455f42a59a1e3a446154299867e22fa141c13700d5097e00e829884b708441098bc6838304246a440c5880a03140e0423588723a3a118ce490df1081631e81d10496084c33f84bf0a5e13cc259873b0e8619dc3448e1483df00f40fb82f0839b08442658004838337a47399080837f084c29c824b083e19fc31e8d291952367479890650b0206fc805804d06be1b320d1cf3102af1a2403440ef8a8615141ab40d9805a03ba06ac61d0c76187c14a40a78e1e1c243a087010551026e803807988460174319840f095e1c2406a84a70e020904279850309520f1a01cc079014e00e481a8be880f3) (ReplayFast.packedGroup 6 0xc41e880ff17e600c41e880ff006200dc5d98bf100a2012420883d11cf61a5c6914051976601240428bc907a20e2409f4037806200dc08982a8806f00c401b8c6702262fca01bc03102262fcc01881130e0e14e41e88fdb0e1e1d0432f87091a1e1c2c6c4802d219613042638ac107122a2c5d9808500920d3c00d90f51c863f1c35b82f30aba0d74075824d0c1e44b2018c031006e2e0a018c0370062327201fc17d131e0884028905c806300fc6f68030807f00c401b800d194a33d401b803f008a00346528af700620a2c1ea84e907e63f8c22b82b3031d00fe01b8cb3006231ac01f8cb1080632cc5e9800d194a108c0138af705660f548428e9b09fe03bc0848295092232d42c382c5022d00fe2088031006e2f4c0068ca5084614e40da8f65079219f433b810b1d361d04385824109e6401c0e285030afe312409b84931afd00c60888037001a03341598af7182a3294018803f18d601d621086e107aa163421b850109d20b1c78b805f08b6117422f81090a6206dc0ba8074807f00546588bd3004e08541374031806e2f4c60a803f00620034652817d15ee0acc1ea828b159e3c5c1f9833d1b7e19d46878ecf0212111c12080b8806300c400e8cb0806331ac01882c5196900fe5e98d0b189100de01f8037171500fe01b803f009901be0618124809b00345c8403f9cb200dc0868b51007e01347188b74809b154c10a80a50d322d9a01fc73d16b100de01b80bd006e396460f803f1baa314201fc0cf0192087468f8d4d02520c2404e903d012d00de1598037031200fc01b806f0d82003460d8413009a19dc3858e130631013600a800d19763d94026406f807e00dc159800d002a01bc6118cd7010200340138b6b19b5020610a8e3718f900fe01b8081007d049e67a8be281030acc03782a8806f00dc040800d0e7a32e2040c037183e2f6c04085a500723322040cd0b014a314201bc2b3006e049c751830f0102003466c8c81001a3d9433b870b0362401a040cbe3079e2fcc095853901862a44384840b177e095c040412b84fe2fd2093c73d006d045e20890c4821719f433b87410e1612cc1ad8fda806f00dc154800d18463a8c66b8c81004e2a9c10a8126806f0acc01b8553081e042c0138117186e12bc86280a50145045e085840f0256085409684af085e1c246878116825b38c46484117804e154c08b8fd5218a0294175412b804e36fc093ca4d0cea343c08bc553095e3f540528c628217154c5d98bf317ea12bc18580a5177d03ce2fe835e806f00dc7518bf101d330cc6858c5e806f029410d83130a8e082400c803701d20fdc13140ed87be13941d3403787a600da052c1310706086c18980a70682179c3178551014900de2a3831301d208241fb8183006d03761ea908509c2117429a40a7826243aa040c141015e02d400b800f07da0fdc0408126812b37c40f140878186095c10d8b2c80df10841e9838d0b46140421b8d6b012901562108f2d07b2003c1c6809f012e0fcc0d74051857e1712026ce37001a31ba01fc00d0d822f5a00ecd750452151c0878313041200740c0818304e6430416c82cb06d61ba456683f10c5a1bd42ba400b809a0f8c753800b00ee042c01f81f71b4613a478b80f31bd63f746f4805506760c8c1f883f30b4e0b1c149403f809a3834753803f13ba0144154840f027632d465882c501b901460268ea70016169c0268e0d17d232ac01f8ccf0a9a013475389dd1c1a014461580a70cea343c68c8f3b048204dc035831a80af04141a5403f809a00fc00582f10a2a14746d983ed1b310136026806f025a021c57380bf001601dc08583e51e662b7c28e805680df04b404380bf192a045c0968015010e02fc026800b00ee01bc7998cb50a4a0b141b080bf02160f94799840f15d210a4385870f0dde1d04800843f0902112c2fe812b21a609046598633045a38b2037c06f010f021c0268c9c810f03b4026812d022e2f4c65a80150066021c1628c1507ca104c862813d014504b608b804d001a002c0f68ca4822f013465540c588264272052cf811dad014612d80c517d501360768117001601dc0268051001a04b465c4051809a01bc0268007002a045c02880bf0016061c20783890216368c79983e50a4a147409d8be3151e2a2c5f98bf517920f2c319827f10e228e451f89170e161c2426684c505ee1bbc0c986051f6602943a9413b801a336c0e68c7c80af08a41d1854703a60822026c117009a2f6c60f805702763aa41b2413b998e2bfc5818cc501ce38fa02bc117009a00347bb8cb8809b045c006804d17c62ecc20983db00ae2fcc1258bf5095e0dd202bc00d1eee2f8a026c117001a085c0268c35184630dc20880570216368c0f7404d83fa3aa408b81fd042e0034026813b07ba04ec0c6820f027a028c0c88c428277003466c813b18f907f60fe82178066045c00680151eee308c66b863719b5013600a804d022d023610980e7011907f62d3800a83df073460341ed9eee169a08bc0ed1982002c08b80070a8e0e8c05f807702160f947998adf0a4a1474114820903a617f42d785bb1ff5074e0fe81ed017e04ac74990b12159045e08b8be8828708947744117822e3aa408b801519ce3394615813b190904f639b80e9021e050c1fb90672065045e00585a71eee045c6718c2b199e084c8288290822f)))) (q (q (ReplayFast.packedGroup 6 0x2840668005198a2fc41ea80a1167200f459e8cef01d2346c03a8313191a36dc6e0403d80920284694824b0d063a6433b8dbf041a32340748f990515001659c803d000a2f6a019c48d0295001600a8275014200746638027009234a434186770146022a001c001000600546628cf51865000e59c80331866026c59c803317e20f5474d84ff21c62ce40528cef07aa3a6c64680010062103c282842321c62ce413a81db20c6083c74c89e90cfa090412484af0d861acc7b68503038a001482d8147028a367c0a98f6f029e145428882e3060e0ddc15b86e700061d547c89079127d02964c784e90381026e59c8033009b00046624033806600f61ea8dd309c2421400780130ec203cc01bc18b021100ce0008bdb000200c401380330e1619dc0458037007900ce0008032807b36fc1078c72806f13b40f34033998e401c00083628037410c6df4001807a104c00d8037001a2e8c5c8800107922e74010c42f0e12343c0404001803629dc53d803d009a00345c880371746008401984131db610b45ba870b0082376c0be86ef048209ac37c804700020bbc1cf80fb097e3cf204bcd0f07920206210854d1e5a140468d80471f8e01561208e6a8067008401e8413003601345a88033062d0086010801b174100f600d8021009a09d40038b588037006c01e804908260f4421687091a1e3f1c120834f03b603ac006803701022f8c02a80968103104c1e8842d0e12343c721813700923f1c120834f03b60744075802d1b1a0e7c0408097166e12fc6ed8adb1faa0f642808f2d0ec2310c2988017025e181c090409788260312040c24117e610845e480798a9a37bc6da40559bb631f201ec01b007a34dc0108275000e003401683d1006e30d46118c07081e0d6421690cb17661c3425f8f2d0ce208e476a403d804200f400d4037806e37540268079010201541c481a316cd01e602682750042001c03c4081804201545d0407996b2015601b8021003609d40038e2b007a375429c83d11fb61c2471583890de62ff201ec27507320bd201bc021009a09d477e803716a2008402682751dfa00dc003841100662d64125803d00422e8201ecff90cfa19d436187411a1e015453a81be806f003413a800707a238ac01b8c25175e084c62b403787a209d42bc910e8043008401e80151745008601b8021007a40d45ac824b173a2e940a18078806f00f41cc8097006d01e66ea8b668043005401e8021174501b6257809a804300f45a8804d00da00cc2088275007a0054010801d89da0072036c033082200f436f8021973a008201ec06d007a003400a8cd880db006c01e806d206a00347158c2280db00f405282a8807b029400d801500f2020403c80c9041a029400d8275005a0f4400a84111fb638ac06c8ac10e1a19c45d981030026010460381db032a01b407083d90a8e00f41048937064a26e2064c0a50036005403c808100f2029400d827507a200542088e2b01b212fc5d9823f080e040c2a38013008215d401e8667180e0f640dd4081986a02045f98015069e076c062c303191d01e603c80a5002a40d45f94079814a0f447ed903500f22fd2052c01b014a031406440eb882603ac86a40c9801a005406480eb18450326006802d07a2046c66c40c5814a003400a8cd9011200341e88fdb0e1619dc72581290d4e05ba052c01b002a029406280c9186a03ae1e884131f6e0d3c384827715f1032601683d1002a2bac61a40c5805a0f447ed8e2b02361c2c10786771c9603d460340a5814a006c2a98b39002a103c86a820f004a323a052c3d100363f6c016811b041e154c59c8079004a324202ac5f10be61612026c0550036013202ac037003600c415980a51baa3dc40078233026a02741f6805507920f041e1826301923ffc1c180bd0a0a03141f382a10a2a0a6a062c1491eb205b202ac233026a03247ff81331742031402a8ba2818b1d345ba40a5806e006c01880a5006e006c0188399012d02965a881131741025e2d28039174900de5c1801b806e103c57a8af1012e00c41e880c5000e32c460a801b0149031601b809700620f441c48015196640d460a808500920314624812f1dea04fc63540c5805a0f447ea80cf02721a0c68f86591fc9029606c834f01ee12fc0e88dad18d5025e01b8bd3006e32d41628031005a0f445788af5081e03e47ef870b0dde0e7c04b8cb5058a103c7ef870d0ce21c2468780f9001a329457a8af107a200546598079182a3a047c34097800e43d460a405187f202d200dc53908220f447ed870f0e82197c3848d0f0e9a01241a7801b216a1be472180eb05e6093c1268d1c806f00dc05e8051006e00c404b800d0d82308a04bc0150192025c06280a51919031600a8049010a0f441c48151072a3f5a04bc0c900920f4404b80c5045e168c0f8819f053d031600686c118f9025e1e880c480a300dc018805107a230d404b81331865025e1c4874d0a723f6c6038709038644845fe4051806200dc0648051012e41fc052c1c31cee057462f40978266012404283d1071233bc09f8c8c80a303240408051012e0f647ff83d115b22b5c06c90f5043a232204bc081001a308c1818c7c8103104c2088c3480a30f443a68d2f118e30d201bc0370062014400683d1002a03fc089819719ad014601b86c1055100de02880370196003439e8cd680a3) (q (ReplayFast.packedGroup 6 0x45f640e580022c82070c001163903660008cac81a7000465540cd80022bba064c00117d103160008ce28173000458f40a58002339a04fc0011981026e0008afc812f000467240818002317203ec001188101e60008ab280eb000462c406d8002314a033c00119a501860008c7a80bf0004667405d80022e6202ac00118e101360008b72808f000464240438002322201fc001185500f671e8d0102fa0c9406981ac806716c4160403180763dc2015c5af0b7213c47ab40018002006e708800a801b04c4080400586fe0de2001c18b062a078c0c090c10685000600080051716000c0028b9c8007103c000803100060fec0888b51000b006c015800d17c600ac00283df007a00040188275019a00cc28084210b1a0e3401f84e91e2e1174295807700e900fe019802b000a1b8402383df08420e3468d85010036000401880030aa6010c5468f25179210dc01f40438056006c01e8bb2807f076c02a84a4807b003400d802b0066049c00240338056006c154802b000200c413a8033019a006c207800500060f5401e828b1e2e0fb41f9838d02fe00fc29c8043010a0124748807d02c6092c81b868309e612b424986d307860efc3c0806108be05d4139404394fe075201fc02b000a00f414583f302fe0f541f6838d1e2e006c54a81d4807b000c0008031003600ac0198553007a006c0158bf2807b3c945e48e07176500de0ed8e648067006c015800d17c600ac00d83bd005600141ea8e9b09e63f8c22584230036103c001842f0e1e1c243a0870117e612cc1208503038a04dc8798bbe805700040068033022200ac60d840f197e12bc21787091a1e3f5410c402b822200cc000803104ea0f640158041006e14042108d1b061a088c699825d0c1207d46e582fb183e3a3c2098081090a343c2568fbc806f00040188033022200dc01e836302c500f60008cc680570f640888033007a3cb468d800f005600041ec84130102343c3848363085d00ae000803100063004610821103b6103c257842f0e1e1b0c1408241005500f6088803d000600040188c730422076c7318cc6807b00cc08880378002307a019cded0002003465c803307b23f8c22b84530dfe37b400084ff0a0a00341a98041056a00fa019c6ff09e61d8c00080311bda000c13a855301763db412080330e1e00f480384af006d00ce3a086c3000200c400184b3054900ae09a82272256027a010cd03058e042200dc0270112006c1618001006222f4001401b800600040188e410cfa1b0c109800504ea0f5400d80cd00560084274828b1e2e0fb41f9838d02fe00cc37085010b1a017c22e852b0a6201dc0e881b702120a0431c81688067390433a8d0f186a3984223824116823f54084817d01723182010ce410cf219c433a8d0f0cfa1b0c10980270066008445e8c908067009c45e8c368057000401882750036000c72086770e1619f43a08735042600342a98579082214e4550834d200e1744015818500ce091404b80328057000401880031c8219dc38590070cfa1cd41a686751a1e3a443618c0703b6416c32983728043076c82d83710099006e0028003000200c40138cf50aa609d42d388bd06cd00160008031001a000c0158005000200c4021801b175a012402e83c9004201b45ef402188262f84257802080db2eb40ce816280bb06cc37c8bdf0482108403c401b800600040188e410cea343c10980270086006c1e4806d01020172036c0010062000c04d802700d9026e72086751a1e009c748805c80cf084c5508e410cfa1cd41a685d10e821b0c00684b30502075c04b404380860004033876317bd019e00180010062084c0138043081e026c60540438002019c02140978e524022033c0030a7210442bc80010062154c13a80271c82084c62b85491b4a19f41e487411d3613cc019c57f0c8a00da002c00100620034001800500572f5c01388bd197d001600280010062000c1a88275006603340158bc3180231dc0138e4115d6025c33a402b8056076c0338bdf175a10842808413009240ac73283c90482346c89f406783b600ac720867d0cea19e43618d0f0ce2416c1b8804d00bb22f4610404d8056104c0248e4300ce2932019c005000200cc3b18c76806701742118005000201345ef82ef089609b428181c5026e2ef40198be0809b00ac00280010062000c026809b87924064036c8bd199901368218e40807b1d8c6634005800614e4208800100620d44006800517ae31bc0138e410a92369433e86c320b6194c65f4005800614e4208800100620d4401e80050056076c7318bad1c8215246d2867d0d86416c3298c20807b000c000803106a2108c01e8bc31c82042c1208503038a04dc3b38c3e807b000401e804380da2f8201ec02b000614e42088579000200c41a8855304ea39042a48da50cfa1b0c82d8653006f169c1b34005978630045648ac501ce3902001c00d0006335c000800500063d0c1184005800a37e40018001006200345f180151bca04ea002c003000208c2001c003174200dc0218003000900de00180371f5a001201bc003006e00040188b5916a22dd45ce8172806f2ce40018ba1000a0f4c74d90e31ba6421427f8013006d00160008b8a8007000c088804d00060014000822b0086151c6ea8103002608241848c1f01ca3142002d0350007000401882750006) (ReplayFast.packedGroup 6 0x32a088cd610139043e17c8062821b057c0214073940a1d14514406f85f2069403140699382194c4e8406380c601ca02ec06f00b900d6034803480ab0154156410b811a3c2a010c06b0041041e03581228207016c0e740fd80b203f2080c08d0b2d03ee04685928097023402540e180d6038207cc08116ed03de03e8df481eb35f4030810e81e7151c11485708053001c04f400580520772001c0050005037e06f8002807700ec00140ef8dbe000a004c00906cd007e00f8002816702cc00140eb820e000a072cdc90005036e1468002816302c40014071801201c206cce090005034e7118002819f0ba400140cd8012436a065ce9b0005031e6de8002804b009400140c3988e000a060cfe30005001e0018009000d02fe8718002817b1bfc00140bb8ec6000a05bcda1000502d62818002815f406400140ada0ba000a055d015000502a674b800281471bac00140a19b76000a04ec7310005026e0d58002813302dc00140958152000a02dc05b0005016602c8002811b109400140878012034a042c0090b4d0206132800280fb09b4001407984d2000a039c00903fd01be05f800280db02ec001406b8282000a034c14500050186055800280ab108c0014053815a000a028c8bb11a60194461404ba082000a01ec03d0096248c3298914809719143268912809337ec001404384ce010c32786490caa28ca021c0430c9a194c52b4043945e1914518400980062de4001873d001100fe2468074801300fc00180cb00060e0c0618275056603ac12b871903d607e46cf80b5015e0fe402c8008807f00fc1c5805e807f000c6f2804900a6018401f80ef00de01f201fc003007e044c0218055013601ba021c003091a030402e804b007e030c0138089009200dc12b8e31008614e408c80cf1d0a083409b80510d390186001843300de0182029c03f00920854029806d00ce14e408c4053807e085402480530a72046403a4053800600fc02480730cf219d4060805d0096009c0418081019e10d42058661061214dc0bc8f18809f445c001403f807e0322026c00308d63dd2024c087000501064f680410ca6193c514404194561954528403f817a000a01ec91b1232191c488403b9bf60cac726403781460322014c0290ca619344ec403189d201146ef402fa06a000a016c039014900a64e286451385007647a898300ca24f2006c2350045002e18980748013086c072800905c1001600c8e4c800700fc005801d01a6000c018805c8007002c0698003000a00ec04f4005805201240178075019e123409c800d000a025c29c801d0016034c20e808507123a14034821d02521a84332809d023a05e41f98de0801700bc00e800d000a09d4005809700ba01d42468157005900be6ea801c805b003402e809f1c363714023402b8ca628da006c00d003b000c064400d801a031409985470456002c6ea8075019e04d4002809701a6017407a801304120c24016400d808e031400180c9000a028411e8d3f1dea01042a38dd91c7a00f419282891b95002612a90aa8007007400480031d460312001c009003a000c0628df9008d000e004800d083e006c0018e5701b1000e00d800d030a00741ef80050092028458b8101000634a41078e9e8007033400140098036003420f8553003a002433a8d0f1c720904017804902ee0acc29c83df0056085468484bf01ee03a410d8c03088e111404a402b801a107c00d8553003a002433a8d0f1c8604dc71c824107be0084015804509d20782015c0990035007600e809f005603dc006401d8036342c03a80050142029401c85a50039003600280968013006c024802f02ee3864553808b0566083409480a3011a0e0c074804707fe0034022817d16c6094c15e800880430c4c5a1806a800735d41148547088a0084001810909b62c3c0c180f8800708a42a384470c56062c001818116160b02010c2290a8e100c84181e30379006e00d805c800b0054062804f006e0014029802100f2085402680999a1601f203cc04f0d3200dc03a4021806e013c0028053013201e44c78020813303cc68580ee80f302240dc869900f101fe45f833f11c5013e0648111000900ee72c80c8806f00540628f5f0076002c02e80d3006e107471f876f0cea0904687854d0506390a01dcdd5019100de1098215226231aa016c0751a9a0172002c015013e0314016800502261074069821300761dbc02f824100fd00b60028099006e34ac20e802d009203240278046806f10741e683c904ea012407480b900be10842808f2d1a363e9c007913f048203ec0818037008d026600280d3005a01247af8389019201d4067848d0a9a096410e8e6d02521a7201dc02d1ff219e433886750dee343c1098049010a10641488f3b0772091c12180f1007501fe21085011e5a006489f403b805a0e2404c86f704260f3475a84151af6360419880db03be05ea002c05d013e0014005802b82260312002c00b1c6e0324063803b04ea0acc2d181fb07ca1d3c015807f04c20014151410381a608440234101803a028a029c053001503fe2d98ad281f705f41109053040903e678e906681ef00bc046403585be00d2037c2b100dd03960c08eea81c312440cc408d81c20394069808d018903d670d8ef3018900060008ce881e7000453940ef80022ad2075c001165503a60008b2281cf))) (q (q (ReplayFast.packedGroup 6 0x14840d48a21006a3a540b08344806b14840d4808703a200d41208d3900e500d6046803507520fcc2878100806b003c0554031942a007e1ef8028803b0b540e481010c81005e035813101c2005a002c00300da0014028801d003e01dc1ef8031006e038401a816b02ca121455b84450212139429880cd0976100c2ba40358062000c0368037003a029a018c0510006007c1ef80050062021404680bb006a057c0ac816100861214241858f088a116402c80a8806b00740018087000a00d4034827100ca05ac13e89e0806b007c0188085003a358407b401f803a01440018087000a007c040816102d60f7c14282970a6616447dc401f80a2000c02e806d000a04a401b806b01c2005c510816b02ca012415583df0069005e6b0863b1a0a047c00b801e803b08a4028800507be014c00e804f00ee021403c808d014602c42c486390a620e9403d40b1800a000c08682708147000c0428087000a05840aa811100d2019413d80a30a62162c4a9895712a9028e285804a809f01441ef8003010e001429985350102135c0b0816b009a0a1467f8296803b0014028822900a60f7c001805d009e02040b081670039020600280030082057c83d404f80a20f7c001800500ee0214081804f010212140ac8f59029e09c41b4809c8103153403e808d00060554055809d001e358408583ac80a70f7c001806d006e038406380a10042123c03e808500a501e61ef844500a6021407483ea80a729bc272853480630144201800300ba021c029806903b600c40234053802a014400290731fa2190431d80b505aa16f428483df09c214c2028c02900a208a4001801500da066c0298069800600140248161128624fa02bc1290aee00da028c00300da00a4028805381de00da028c051000a000c02b806502be014a032c00500060a740b5827080af014402b85ef0006017404381d703be00a400a80051d2a41cc81c8fd10c8218ec05a82d70b7e023c22c806112c625cc49482e701e20aea030c15902c211fa02bc003005600a400a800500ae41cc81c8fd10c8218ec05a897905ae16fc047815902c2116408a4057800a000c02b816b02be09c202bc005000625e4029c16100850146001805d010e076c002837104fa09ec02b80510c62191c325804302c22682028c3710006021c02b8029002a001402886510e8a014c839804302c22692029c9db12aa0ce410f405186e20014028805320e6194c4fb4057800601b4014812901ea00da029c00500060144839895302c227ca028c0050006010c0b089a2806b00d403280511246193c49040518c8a192448f4035806a19143278a3e806b28f43248a40800b000c002815300060014030808700ba053c0368155029a01ac01b82970a4600d4028806503ca24d2028c8f911de194c4784035930a25c4329897e800b001401a801504f100d60028d61013a000c014805d000a021c320863b20e6021481c82d507be16f405a85090a5e13a401a816100a200f60ed8046805700e40144005800a002e051851100950016001801b001600d40ac81610232001401e8523005500d6001806d0162021c05c8035052e0214680822900ad00d62fb800300a601e404a8081040203ac08282fd02e2263c034822108c600d407e86a91d9902c60948037018600840828200801702c4001807f07ee0fe402980b7001602b4199831f040d02c60b5800280170fe4114800b016102de00180a180da036a03fc3010bee000c03f806d02be028401b80c706260364068811e814317dc18080a10102000c04a815f02d602e406c8035015a151c11480b10a3214443038b0f155236c2058c039080615ca056c085131a2674322899e814302e4067407f8bee0b5c16882d503b100ae032802a80d305f411080ac80a301a44e3402b8056285c08b8a18805700ac51a864d148100ae323802a80930b94143402d8b5e16dc31740258c66039a005c5192159000e005802f0192005400d80970172154c00180870c6600b410780471bf213b404f80750572009402f402d802a066c466400b818a021c00580c90426000c46580850092006405b400b800e000c69e809e800708a40168007013e350c0018085012e22fc01b80e10c6618ec4724003805a001c04f8d430192083400180df001500b6114802d0652000e00180b6805b006c0148129010a0ccc0168299054e021c23a846d08f20284176805100fa41cc1a4807e81430c1429083ad074e352400783ed00c60204055402d91aa01fc32988de80130004016840300120fc405080b1006e267432386530ca2267c4c6899b1ac211d423c8347068a00740d281048143000401683f101c6028406dc0b1006d02862018009010e0fcc4a2827d01b6028449e8d1302b6046c182806281c7000401684030012021c1f8832b0676041c01b895f04420474836899f02b619344c6847908da23d40718986823b0fcc07c83ed04160a5c00c8063013202ac1828d1503e5046e4cf815b0c9a263423a846d1e2d00061f883ed016200dc4bb800100fa028c0548d610005000601684030012021c1f9811b13be036c3208a2d023a084c3198000823b43b4073411b87e202c401b8977005a100c004833f065223541f983ed029a058408c90731bce0262016c02d0811046608c82af0ca6193452a4119855e28b43228a2a822f1914509411389fe) (ReplayFast.packedGroup 5 0x2002c0011ad20004002862b001e01dc6b6855f0a4e14542b3856501a6000c02e801101960004315800700c601c416680170b8612f422c80130902399c2ea40178006017400880010c560d5c001806d0192000c02e8087013e017c75a804680230b3c16e8062801f0014006c02b0013100c27080f2800f17dc18285250a42145c031802b05a6071c58b8ec502110016001805d000a0004042800701260c1430b861b01f2018a003c00300da00a4000802d01fe01740f9816102b6002401b80e1018e3f4c076400580020c8419a82ff0006017403181c70392080a000c003000a000417f805d02a605ac0af8007001a018c02d81c90132026c1fb9039014202b2006c00300da00040af816b001a003c13880c3006d003e000837b0006057c0b5815300da001417f85f92072350400b808d0b8200dc067858f20f50036003802909d2001402280010a52149428b83ab07da0fcc00680e520710036000800302a603ec03f4007801a000c000816502d6017400282ff00c60b6c0e580bd000e149c292857b1b0d001e002800105fe000c02e80630392054c02d809907f2001a006c00503d2000c000815f047643441bd8015207205940b5806d000a0bfc11b84e30a4e14946c38aa900aa09c412f80568003003400080150072004458b861d144211b408c400d803a000400a80050006149c28a85250196003c00f823b004e010c0b381610696069c0d080ef1a020254006802301ae1202013c0030c8218ec7dc82d70b7e023c22c8060803f00142928001002a007c0138e950c8218ec1a182cb0065009e001805d0002001402181610696034c087401f84520002007c0050a3a14942938001002a000c2018b171bf20eac06a8091001e010c0b0820101550076000800507f2004428e82292159004600080079b2a00e2000c01f000a000404285270a2a02bc025800300ba009c0034001803e022401480050006000418285210a52145c065805d006235241d683a700c6004400783ed07e20fcc0e480a900ae040400e80ab015900c600f800300ba009c2368119000f005c6b080c5011200dc04586751a1a00fc041805f00ea404475b8097026e0272000c001000e0b240188041000a000c02e81611ac20d1c1a282f900de06946ad81cb0a5500c61ef809e803f032403680028003001400085270a3a001c0e880c5010e027c39f80c9042600d2000c0010052007c043800503a20104290873f14562894064804901890006000804d08b600a4018801f000a28ac50d80c5010e074402f83b3144e143c39f8a25019201262ac80359a6a38fa000c029003e2cfc064803500020e9a01ac0050006)) (q (ReplayFast.packedGroup 3 0xe0028015005e154c0c28001000637e4006855f00ba001c29385150196027c064809700be3c8415c8074800f001411d80011cb60c9c6fb4005800a000c036808d000200ec03e80190166008404c80ab015200dc68a800b12e9001600d8005000e00240428087002e00f44e940098012003c05f8010801f0004316862b000a003c0048011808e0004017802b0ace021c003800503b600444da820f0191004604380250c66027c75a80668013000420184e107be0eac00980090abe159c0238011002f18cc04b4011810e001c002800103b626d44e781950cce26f2007c3d90226030422985c500ee037401540079ad2) (ReplayFast.packedGroup 1 0x29400282210006001400080090bce001a004c0050012000c01480451fd1002600180050002178c003c98f0c5d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26320 : (runProg 6 (evenMask 217) (s26320,get4 s26320 0) p26320).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3894 := (m.poolC true [7] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h38 h46 h47 h56 h74 h80 h85 h94 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26320 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4320,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1070 85),Z5595,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7085,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z193,Z4616,Z193,Z193⟩,⟨(R (R Z1224 u8 8) u56 56),Z6046,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2273 108),Z7537,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3382⟩,⟨⟨(R u10 Z579 10),Z4934,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1427 91),(R (R Z6546 u46 46) u110 110),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2626 116),Z3665⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5152,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R Z6821 u104 104),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R Z2829 u56 56),(R Z3995 u8 8)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u94 (R u85 Z1126 85) 94),Z5736,(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1996 101),(R Z7136 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z300,Z4684,Z300,Z300⟩,⟨Z1251,Z6122,Z1251,Z1251⟩,⟨(R u47 Z2401 47),Z7650,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3449⟩,⟨⟨(R Z666 u69 69),Z5055,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1530 94),(R (R (R Z6607 u46 46) u104 104) u110 110),(R u94 Z1530 94),(R u94 Z1530 94)⟩,(R u116 Z2688 116),Z3775⟩,⟨⟨Z911,Z5190,Z911,Z911⟩,⟨Z1736,(R (R Z6871 u46 46) u110 110),Z1736,Z1736⟩,Z2889,Z4060⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4488,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5788,Z1148,Z1148⟩,⟨(R u10 Z2126 10),(R Z7312 u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z385,(R Z4774 u8 8),Z385,Z385⟩,⟨(R Z1357 u74 74),Z6354,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2547,(R (R (R Z7742 u46 46) u104 104) u110 110),Z2547,Z2547⟩,Z3546⟩,⟨⟨(R u80 Z752 80),Z5086,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u94 Z1547 94),(R (R Z6666 u46 46) u110 110),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u101 Z2729 101),Z3824⟩,⟨⟨(R u27 Z947 27),(R Z5369 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1813,Z6947,Z1813,Z1813⟩,(R u121 Z2941 121),Z4152⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4560,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1183,Z5982,Z1183,Z1183⟩,⟨(R u108 Z2254 108),(R (R Z7386 u46 46) u110 110),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3321⟩,⟨⟨(R u10 Z472 10),(R (R Z4898 u8 8) u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1393 91),(R Z6398 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u116 Z2579 116),(R Z7796 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3613⟩,⟨⟨(R u80 Z818 80),Z5124,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u91 Z1580 91),Z6769,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2790,Z3868⟩,⟨⟨(R Z1011 u52 52),Z5461,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u108 Z1859 108),(R Z7000 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z2976 121),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4344,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5636,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1957 u104 104) u110 110),Z7092,(R (R Z1957 u104 104) u110 110),(R (R Z1957 u104 104) u110 110)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨Z247,(R Z4636 u56 56),Z247,Z247⟩,⟨Z1233,(R Z6070 u104 104),Z1233,Z1233⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z7544 u104 104),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3390⟩,⟨⟨(R u80 Z608 80),Z4994,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1447,(R Z6568 u128 128),Z1447,Z1447⟩,Z2646,Z3689⟩,⟨⟨Z887,Z5163,Z887,Z887⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6840 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2837,(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4436,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z5747 u56 56),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z7144 u128 128),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R (R Z3183 u30 30) u46 46)⟩,⟨⟨Z332,Z4700,Z332,Z332⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6145 u46 46) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u47 Z2407 47),Z7658,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3477⟩,⟨⟨Z671,Z5062,Z671,Z671⟩,⟨(R u94 Z1534 94),(R Z6619 u104 104),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u116 Z2693 116),Z3786⟩,⟨⟨Z924,Z5240,Z924,Z924⟩,⟨Z1760,(R Z6883 u128 128),Z1760,Z1760⟩,(R u57 Z2915 57),Z4084⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4508,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1157,(R Z5849 u56 56),Z1157,Z1157⟩,⟨(R (R Z2168 u74 74) u110 110),(R (R Z7337 u46 46) u110 110),(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,Z3270⟩,⟨⟨(R u80 Z393 80),(R Z4803 u8 8),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u27 Z1377 27),Z6363,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2559,(R (R (R Z7758 u46 46) u110 110) u128 128),Z2559,Z2559⟩,Z3570⟩,⟨⟨(R Z776 u111 111),Z5105,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u94 Z1551 94),(R (R (R Z6672 u46 46) u110 110) u128 128),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R u101 Z2738 101),Z3835⟩,⟨⟨(R u91 Z967 91),Z5400,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1818,(R (R Z6953 u46 46) u110 110),Z1818,Z1818⟩,(R u57 Z2947 57),(R Z4176 u56 56)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4573 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 Z1188 85),Z5992,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2259 108),(R Z7504 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3339⟩,⟨⟨Z512,Z4907,Z512,Z512⟩,⟨(R u27 Z1397 27),Z6458,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u116 Z2583 116),(R Z7815 u104 104),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3619⟩,⟨⟨(R u80 Z822 80),Z5132,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u91 Z1592 91),Z6776,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2795,Z3876⟩,⟨⟨(R u116 Z1019 116),Z5506,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1885 37),(R (R (R Z7010 u46 46) u104 104) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2980 121),Z4268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4364,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5696,Z1108,Z1108⟩,⟨(R u37 Z1961 37),Z7109,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z272 u38 38),Z4652,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1242,(R (R Z6080 u46 46) u110 110),Z1242,Z1242⟩,⟨(R u101 Z2322 101),(R (R (R Z7556 u46 46) u110 110) u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3434⟩,⟨⟨Z621,Z5005,Z621,Z621⟩,⟨(R u94 Z1476 94),(R (R Z6580 u46 46) u110 110),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u116 Z2678 116),Z3696⟩,⟨⟨Z896,Z5176,Z896,Z896⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6850 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2850,(R Z4024 u8 8)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1134,Z5751,Z1134,Z1134⟩,⟨(R u57 Z2067 57),(R (R Z7151 u104 104) u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3211⟩,⟨⟨(R Z348 u69 69),(R Z4716 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6246,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u57 Z2490 57),(R (R Z7675 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3489⟩,⟨⟨(R u94 (R u80 Z700 80) 94),Z5075,(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨(R u94 Z1539 94),(R (R Z6626 u104 104) u128 128),(R u94 Z1539 94),(R u94 Z1539 94)⟩,(R u116 Z2697 116),Z3811⟩,⟨⟨Z932,(R Z5309 u56 56),Z932,Z932⟩,⟨Z1771,(R Z6893 u104 104),Z1771,Z1771⟩,(R u121 Z2931 121),(R Z4108 u56 56)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4528,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1170 u21 21),(R Z5869 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2194 u44 44),(R (R Z7356 u46 46) u110 110),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3277⟩,⟨⟨(R u65 Z443 65),(R Z4828 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R Z6370 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2563 u52 52),(R Z7773 u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3577⟩,⟨⟨(R u80 Z809 80),(R Z5111 u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u27 Z1558 27),(R (R Z6725 u46 46) u110 110),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u101 (R u85 Z2746 85) 101),Z3858⟩,⟨⟨Z989,(R Z5413 u56 56),Z989,Z989⟩,⟨Z1831,Z6973,Z1831,Z1831⟩,(R u57 Z2951 57),Z4192⟩⟩,⟨⟨⟨Z184,Z4585,Z184,Z184⟩,⟨Z1194,(R Z5998 u104 104),Z1194,Z1194⟩,⟨(R u108 Z2263 108),(R Z7523 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3353⟩,⟨⟨(R u27 Z531 27),Z4914,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1401 27),(R (R Z6469 u46 46) u110 110),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2592,(R (R (R Z7841 u46 46) u110 110) u128 128),Z2592,Z2592⟩,Z3635⟩,⟨⟨(R u80 Z826 80),Z5138,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1606,Z6797,Z1606,Z1606⟩,Z2802,Z3891⟩,⟨⟨(R u116 Z1028 116),Z5519,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u101 Z1891 101),(R (R Z7024 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1122 85),Z5716,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1971 37),Z7116,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z295 u69 69),Z4668,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1247,(R Z6098 u128 128),Z1247,Z1247⟩,⟨(R u47 Z2389 47),Z7643,(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3441⟩,⟨⟨Z640,Z5040,Z640,Z640⟩,⟨(R u85 Z1493 85),(R Z6598 u128 128),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u116 Z2684 116),Z3754⟩,⟨⟨Z904,Z5184,Z904,Z904⟩,⟨Z1712,(R (R (R Z6857 u46 46) u104 104) u110 110),Z1712,Z1712⟩,Z2856,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4468,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 Z1138 94),Z5778,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u121 Z2100 121),Z7170,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3252⟩,⟨⟨Z380,Z4732,Z380,Z380⟩,⟨(R u10 Z1321 10),(R (R Z6270 u46 46) u110 110),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u57 Z2503 57),(R (R Z7735 u46 46) u110 110),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3512⟩,⟨⟨(R u47 Z739 47),Z5081,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R u94 Z1543 94),(R (R Z6662 u46 46) u110 110),(R u94 Z1543 94),(R u94 Z1543 94)⟩,(R u37 Z2703 37),Z3818⟩,⟨⟨Z936,Z5342,Z936,Z936⟩,⟨Z1787,(R Z6900 u128 128),Z1787,Z1787⟩,(R u121 Z2936 121),Z4124⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4544,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1178 85),Z5954,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2222 u111 111),(R (R (R Z7371 u46 46) u104 104) u110 110),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u10 Z460 10),(R Z4865 u8 8),(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u91 Z1389 91),(R (R Z6379 u46 46) u110 110),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u116 Z2571 116),(R (R Z7785 u46 46) u110 110),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3591⟩,⟨⟨(R u80 Z814 80),Z5120,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u27 Z1565 27),(R (R Z6742 u46 46) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2771,Z3862⟩,⟨⟨Z1000,Z5417,Z1000,Z1000⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6993 u104 104),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2955 57),Z4228⟩⟩,⟨⟨⟨Z189,Z4600,Z189,Z189⟩,⟨Z1203,(R (R Z6007 u46 46) u110 110),Z1203,Z1203⟩,⟨(R u108 Z2268 108),(R Z7530 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3375⟩,⟨⟨(R u91 Z557 91),Z4919,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z6482,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2616 u52 52),Z3644⟩,⟨⟨Z830,Z5145,Z830,Z830⟩,⟨(R u94 Z1634 94),Z6804,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2806,(R Z3980 u8 8)⟩,⟨⟨(R u116 Z1033 116),Z5588,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 Z1896 101),(R Z7035 u128 128),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4300 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5596,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1937 101),Z7086,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z4620,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6056,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2274 108),(R Z7538 u128 128),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3384⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4935,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),(R (R Z6547 u46 46) u110 110),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2627 116),Z3666⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5153 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 (R u80 Z1646 80) 94),(R (R Z6823 u46 46) u110 110),(R u94 (R u80 Z1646 80) 94),(R u94 (R u80 Z1646 80) 94)⟩,(R Z2830 u56 56),(R Z3996 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4416,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1127 85),Z5737,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1997 101),(R (R Z7139 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3155⟩,⟨⟨(R Z322 u8 8),Z4688,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1252,Z6130,Z1252,Z1252⟩,⟨(R u47 Z2403 47),(R Z7652 u104 104),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3451⟩,⟨⟨(R Z668 u69 69),Z5056,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1531 94),(R (R (R Z6608 u46 46) u104 104) u110 110),(R u94 Z1531 94),(R u94 Z1531 94)⟩,(R u116 Z2690 116),Z3776⟩,⟨⟨Z913,Z5191,Z913,Z913⟩,⟨(R Z1737 u38 38),(R (R Z6872 u46 46) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u116 Z2892 116),Z4064⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4492,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1154,(R Z5834 u56 56),Z1154,Z1154⟩,⟨(R u10 Z2137 10),(R (R Z7314 u46 46) u110 110),(R u10 Z2137 10),(R u10 Z2137 10)⟩,Z3265⟩,⟨⟨(R u80 Z387 80),(R Z4788 u8 8),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u27 Z1362 27),Z6356,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2548,(R (R Z7747 u104 104) u128 128),Z2548,Z2548⟩,Z3550⟩,⟨⟨(R u80 Z753 80),Z5087,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u94 Z1548 94),(R (R Z6668 u46 46) u110 110),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R u101 Z2732 101),Z3825⟩,⟨⟨(R u27 Z951 27),Z5371,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1814,Z6949,Z1814,Z1814⟩,(R u121 Z2942 121),Z4156⟩⟩,⟨⟨⟨Z141,Z4564,Z141,Z141⟩,⟨Z1184,Z5984,Z1184,Z1184⟩,⟨(R u108 Z2255 108),(R (R (R Z7387 u46 46) u110 110) u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3322⟩,⟨⟨(R u10 Z475 10),(R (R Z4899 u8 8) u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1394,(R Z6400 u128 128),Z1394,Z1394⟩,⟨(R u116 Z2580 116),(R (R (R Z7805 u46 46) u104 104) u110 110),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3614⟩,⟨⟨(R u80 Z819 80),Z5127,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u91 Z1584 91),Z6770,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2792,Z3873⟩,⟨⟨(R Z1013 u52 52),Z5462,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u116 Z1860 116),(R (R Z7003 u46 46) u110 110),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2977 121),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4348,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5640,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1958,Z7093,Z1958,Z1958⟩,Z3105⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4640,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1236,(R (R Z6077 u46 46) u110 110),Z1236,Z1236⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z7545 u104 104) u128 128),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3415⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4995,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z6570 u104 104),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u116 Z2674 116),Z3690⟩,⟨⟨Z890,Z5173,Z890,Z890⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6842 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2839,(R Z4009 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4440,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1131 85),(R Z5748 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z7146 u46 46) u104 104) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u94 Z3193 94)⟩,⟨⟨Z334,Z4704,Z334,Z334⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6146 u46 46) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u47 Z2408 47),(R (R (R Z7661 u46 46) u104 104) u110 110),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3479⟩,⟨⟨(R u10 Z676 10),Z5066,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u94 Z1535 94),(R Z6620 u104 104),(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u116 Z2694 116),Z3789⟩,⟨⟨Z925,Z5244,Z925,Z925⟩,⟨Z1761,Z6887,Z1761,Z1761⟩,(R u57 Z2916 57),Z4088⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4516,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,Z5850,Z1158,Z1158⟩,⟨Z2170,Z7341,Z2170,Z2170⟩,Z3271⟩,⟨⟨(R u80 Z396 80),(R (R Z4809 u8 8) u56 56),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1379 91),Z6364,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2560,(R Z7767 u128 128),Z2560,Z2560⟩,Z3572⟩,⟨⟨(R u80 Z804 80),Z5108,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u94 Z1552 94),Z6721,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u101 Z2740 101),Z3839⟩,⟨⟨(R u91 Z971 91),Z5401,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1819,Z6957,Z1819,Z1819⟩,(R u57 Z2948 57),Z4180⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4576 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1189 85),Z5993,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2260 108),(R (R Z7506 u46 46) u110 110),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3341⟩,⟨⟨(R u27 Z518 27),Z4908,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z6460,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2584,(R (R Z7816 u104 104) u128 128),Z2584,Z2584⟩,Z3620⟩,⟨⟨(R u80 Z823 80),Z5133,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u91 Z1596 91),Z6777,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2797,Z3877⟩,⟨⟨(R u116 Z1022 116),Z5507,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7013 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2981 121),Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4368,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,Z5710,Z1111,Z1111⟩,⟨(R u37 Z1962 37),(R Z7110 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z3117 57)⟩,⟨⟨Z287,Z4656,Z287,Z287⟩,⟨Z1243,Z6092,Z1243,Z1243⟩,⟨(R u47 Z2385 47),Z7564,(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3436⟩,⟨⟨Z622,Z5010,Z622,Z622⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6590,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,(R u116 Z2679 116),Z3701⟩,⟨⟨Z898,Z5177,Z898,Z898⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6853,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2853,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4456 u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1135 94),Z5752,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u57 Z2070 57),(R (R Z7160 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u47 Z3219 47)⟩,⟨⟨(R Z349 u69 69),(R Z4720 u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6262 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u57 Z2493 57),(R (R Z7676 u46 46) u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3495⟩,⟨⟨(R u94 Z705 94),Z5076,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1540 94),(R (R Z6627 u104 104) u128 128),(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u116 Z2698 116),Z3813⟩,⟨⟨Z933,Z5317,Z933,Z933⟩,⟨Z1773,(R (R Z6895 u46 46) u110 110),Z1773,Z1773⟩,(R u121 Z2933 121),Z4112⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4532,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1175 85),(R Z5870 u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z2198 108),(R Z7362 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3280⟩,⟨⟨(R u65 Z447 65),(R Z4849 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),(R Z6371 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2565 u52 52),(R Z7774 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3578⟩,⟨⟨(R u80 Z811 80),Z5112,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u27 Z1559 27),Z6728,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2753,Z3859⟩,⟨⟨Z990,(R Z5414 u56 56),Z990,Z990⟩,⟨(R u108 Z1846 108),(R (R Z6976 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2952 57),Z4212⟩⟩,⟨⟨⟨Z185,Z4588,Z185,Z185⟩,⟨Z1199,(R Z6000 u104 104),Z1199,Z1199⟩,⟨(R u108 Z2265 108),(R (R Z7525 u46 46) u110 110),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3359⟩,⟨⟨(R u91 Z550 91),Z4916,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),(R (R Z6470 u46 46) u110 110),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2594,(R (R (R Z7842 u46 46) u110 110) u128 128),Z2594,Z2594⟩,Z3639⟩,⟨⟨(R u80 Z827 80),Z5140,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1615,(R Z6798 u104 104),Z1615,Z1615⟩,Z2803,(R Z3894 u8 8)⟩,⟨⟨Z1029,Z5569,Z1029,Z1029⟩,⟨(R u101 Z1892 101),(R (R Z7025 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4396,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z5728 u56 56),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u47 (R u37 Z1972 37) 47),Z7128,(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z296 u69 69),Z4672,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1248,(R Z6099 u128 128),Z1248,Z1248⟩,⟨(R u47 Z2392 47),(R Z7644 u104 104),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3443⟩,⟨⟨Z643,Z5041,Z643,Z643⟩,⟨(R u94 Z1527 94),(R Z6600 u128 128),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R u116 Z2685 116),Z3756⟩,⟨⟨Z905,(R Z5187 u56 56),Z905,Z905⟩,⟨Z1726,(R Z6860 u104 104),Z1726,Z1726⟩,Z2857,(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u94 Z1139 94),(R Z5785 u56 56),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2106 121),(R Z7171 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u80 Z381 80),(R Z4740 u8 8),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1329 u30 30),(R (R Z6271 u46 46) u110 110),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u121 Z2525 121),Z7738,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3515⟩,⟨⟨(R u47 Z742 47),Z5083,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u94 Z1544 94),(R (R Z6663 u46 46) u110 110),(R u94 Z1544 94),(R u94 Z1544 94)⟩,(R u37 Z2706 37),Z3820⟩,⟨⟨(R u27 Z938 27),Z5350,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1788,Z6920,Z1788,Z1788⟩,(R u121 Z2937 121),Z4132⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4548,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,Z5958,Z1180,Z1180⟩,⟨(R u108 Z2250 108),(R Z7374 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3289 u56 56)⟩,⟨⟨(R u10 Z463 10),(R Z4866 u8 8),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u91 Z1390 91),(R (R Z6380 u46 46) u110 110),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2573,(R (R (R Z7786 u46 46) u110 110) u128 128),Z2573,Z2573⟩,Z3593⟩,⟨⟨(R u80 Z815 80),Z5121,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u27 Z1566 27),Z6745,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2776 u38 38) u56 56),Z3863⟩,⟨⟨Z1001,Z5429,Z1001,Z1001⟩,⟨(R u108 Z1853 108),(R (R Z6995 u46 46) u110 110),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2973 121),Z4232⟩⟩,⟨⟨⟨Z190,Z4604,Z190,Z190⟩,⟨Z1206,(R (R Z6008 u46 46) u110 110),Z1206,Z1206⟩,⟨(R u108 Z2269 108),(R Z7531 u104 104),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3376⟩,⟨⟨(R u91 Z558 91),Z4924,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1423 91),Z6536,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2618 u52 52),Z3645⟩,⟨⟨(R Z852 u21 21),Z5146,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u94 (R u80 Z1635 80) 94),(R Z6805 u128 128),(R u94 (R u80 Z1635 80) 94),(R u94 (R u80 Z1635 80) 94)⟩,Z2817,(R Z3984 u8 8)⟩,⟨⟨(R u116 Z1034 116),Z5591,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u101 Z1898 101),(R Z7036 u128 128),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4304⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4332,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5604 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1938 101),(R Z7087 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4624,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6062,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2275 108),(R (R (R Z7540 u46 46) u104 104) u110 110),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3385⟩,⟨⟨(R u80 Z596 80),Z4979,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1429 91),(R (R Z6548 u46 46) u110 110),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2630 116),Z3668⟩,⟨⟨Z883,Z5155,Z883,Z883⟩,⟨(R u80 Z1649 80),Z6826,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R Z2831 u56 56),(R Z4000 u8 8)⟩⟩,⟨⟨⟨Z35,Z4428,Z35,Z35⟩,⟨(R u85 Z1128 85),(R Z5739 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2000 101),Z7142,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3158⟩,⟨⟨(R Z323 u8 8),Z4692,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1253,Z6134,Z1253,Z1253⟩,⟨(R u47 Z2404 47),(R (R Z7654 u46 46) u110 110),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3452⟩,⟨⟨(R Z669 u69 69),Z5060,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1532 94),(R Z6617 u104 104),(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u116 Z2691 116),Z3780⟩,⟨⟨Z920,Z5192,Z920,Z920⟩,⟨Z1755,(R (R (R Z6873 u46 46) u110 110) u128 128),Z1755,Z1755⟩,(R u116 Z2898 116),Z4072⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4500 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R Z5847 u56 56),Z1155,Z1155⟩,⟨(R u108 Z2145 108),Z7334,(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3267⟩,⟨⟨(R u80 Z390 80),(R (R Z4795 u8 8) u56 56),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u27 Z1364 27),Z6361,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2551,(R (R Z7756 u46 46) u110 110),Z2551,Z2551⟩,Z3564⟩,⟨⟨(R u80 Z755 80),(R Z5098 u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u94 Z1549 94),(R (R (R Z6670 u46 46) u110 110) u128 128),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u101 Z2734 101),Z3830⟩,⟨⟨(R u27 Z954 27),Z5372,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1815,Z6950,Z1815,Z1815⟩,(R u121 Z2945 121),Z4164⟩⟩,⟨⟨⟨Z161,Z4568,Z161,Z161⟩,⟨(R u85 Z1186 85),Z5989,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2256 108),Z7502,(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3327⟩,⟨⟨(R u10 Z478 10),(R (R Z4900 u8 8) u56 56),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1395 27),Z6454,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u116 Z2581 116),(R (R (R Z7806 u46 46) u104 104) u110 110),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3615⟩,⟨⟨(R u80 Z820 80),Z5128,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u91 Z1586 91),(R Z6771 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2793,Z3874⟩,⟨⟨(R Z1014 u52 52),Z5463,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7006,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2978 121),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4356 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,Z5644,Z1095,Z1095⟩,⟨(R u37 Z1959 37),(R Z7094 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4644,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1237,(R (R Z6078 u46 46) u110 110),Z1237,Z1237⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7554 u46 46) u110 110),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3432⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4999,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1470 u30 30),(R Z6572 u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2675 116),Z3691⟩,⟨⟨Z892,(R Z5174 u56 56),Z892,Z892⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6847 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2840,(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u94 Z1132 94),(R Z5749 u56 56),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z7149 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u94 Z3202 94)⟩,⟨⟨Z336,Z4708,Z336,Z336⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6148 u46 46) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2435,(R Z7664 u104 104),Z2435,Z2435⟩,Z3483⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z5068,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u94 Z1536 94),(R Z6622 u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u116 Z2695 116),Z3792⟩,⟨⟨Z930,Z5245,Z930,Z930⟩,⟨Z1762,Z6891,Z1762,Z1762⟩,(R u57 Z2929 57),Z4096⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4520,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z5851,Z1167,Z1167⟩,⟨(R u47 Z2181 47),Z7353,(R u47 Z2181 47),(R u47 Z2181 47)⟩,Z3274⟩,⟨⟨(R Z402 u104 104),(R Z4812 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z1381 91),Z6366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2561,(R Z7768 u128 128),Z2561,Z2561⟩,Z3574⟩,⟨⟨(R u80 Z805 80),Z5109,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1553,Z6722,Z1553,Z1553⟩,(R u101 (R u85 Z2742 85) 101),Z3841⟩,⟨⟨(R u91 Z980 91),Z5402,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1822,(R Z6958 u128 128),Z1822,Z1822⟩,(R u57 Z2949 57),Z4184⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4580,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1190 85),Z5994,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2261 108),Z7510,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3351⟩,⟨⟨(R u27 Z520 27),Z4909,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u27 Z1399 27),(R Z6462 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2585,(R (R Z7817 u104 104) u128 128),Z2585,Z2585⟩,Z3632⟩,⟨⟨(R u80 Z824 80),Z5135,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u91 Z1597 91),Z6794,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2800,Z3879⟩,⟨⟨(R u116 Z1025 116),Z5508,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1889 101),(R Z7014 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2982 121),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4380,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5713 u56 56),Z1114,Z1114⟩,⟨(R u47 (R u37 Z1969 37) 47),(R (R Z7112 u46 46) u110 110),(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u121 Z3132 121)⟩,⟨⟨Z289,(R Z4660 u56 56),Z289,Z289⟩,⟨Z1244,Z6094,Z1244,Z1244⟩,⟨(R u47 Z2386 47),(R Z7565 u128 128),(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3437⟩,⟨⟨Z630,Z5011,Z630,Z630⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6592,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u116 Z2680 116),Z3722⟩,⟨⟨Z901,Z5178,Z901,Z901⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2854,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4460,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u94 Z1136 94),Z5772,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2086,(R (R Z7161 u46 46) u110 110),Z2086,Z2086⟩,(R u47 Z3221 47)⟩,⟨⟨(R Z350 u69 69),Z4724,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6264 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u57 Z2497 57),(R (R (R Z7677 u46 46) u110 110) u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3508⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z5077,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u94 Z1541 94),(R (R Z6628 u104 104) u128 128),(R u94 Z1541 94),(R u94 Z1541 94)⟩,(R u116 Z2699 116),Z3816⟩,⟨⟨Z934,Z5326,Z934,Z934⟩,⟨Z1775,Z6898,Z1775,Z1775⟩,(R u121 Z2934 121),Z4116⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4536,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1176 85),(R Z5871 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2200 108),(R (R Z7364 u46 46) u110 110),(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3283⟩,⟨⟨(R u65 Z450 65),(R (R Z4855 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),(R Z6372 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u116 Z2568 116),(R (R Z7775 u104 104) u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3579⟩,⟨⟨(R u80 Z812 80),Z5113,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u27 Z1560 27),(R Z6730 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2758,Z3860⟩,⟨⟨Z992,Z5415,Z992,Z992⟩,⟨(R u116 Z1847 116),Z6979,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2953 57),Z4220⟩⟩,⟨⟨⟨Z186,Z4592,Z186,Z186⟩,⟨Z1201,(R (R Z6005 u46 46) u110 110),Z1201,Z1201⟩,⟨(R u108 Z2266 108),Z7528,(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3372⟩,⟨⟨(R u91 Z554 91),(R Z4917 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),(R (R Z6471 u46 46) u110 110),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2606,Z3641⟩,⟨⟨(R u80 Z828 80),Z5141,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z6800 u46 46) u110 110),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,Z2804,Z3930⟩,⟨⟨(R u116 Z1030 116),(R Z5583 u56 56),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1894 101),(R (R (R Z7026 u46 46) u110 110) u128 128),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4400,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1124 85),(R Z5734 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u47 (R u37 Z1973 37) 47),(R Z7129 u104 104),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z297 u69 69),Z4676,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1249,(R Z6100 u128 128),Z1249,Z1249⟩,⟨(R u47 Z2395 47),(R (R Z7646 u46 46) u110 110),(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3445⟩,⟨⟨Z644,(R Z5053 u56 56),Z644,Z644⟩,⟨(R u94 Z1528 94),(R (R (R Z6605 u46 46) u104 104) u110 110),(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u116 Z2686 116),Z3757⟩,⟨⟨Z906,(R Z5188 u56 56),Z906,Z906⟩,⟨(R Z1734 u38 38),(R Z6861 u104 104),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2858,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4476,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1140,Z5786,Z1140,Z1140⟩,⟨Z2112,Z7308,Z2112,Z2112⟩,(R Z3259 u128 128)⟩,⟨⟨Z382,(R Z4741 u8 8),Z382,Z382⟩,⟨(R u94 Z1344 94),(R (R Z6272 u46 46) u110 110),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2537,Z7739,Z2537,Z2537⟩,Z3528⟩,⟨⟨(R u47 Z744 47),(R Z5084 u56 56),(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u94 Z1545 94),(R (R Z6664 u46 46) u110 110),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u37 Z2712 37),Z3822⟩,⟨⟨(R u27 Z941 27),Z5351,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1791,Z6922,Z1791,Z1791⟩,(R u121 Z2939 121),Z4140⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4552,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z5960,Z1181,Z1181⟩,⟨(R u108 Z2252 108),(R Z7375 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3317⟩,⟨⟨(R u10 Z466 10),(R Z4867 u8 8),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R u91 Z1391 91),Z6390,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2574,Z7794,Z2574,Z2574⟩,Z3595⟩,⟨⟨(R u80 Z816 80),Z5122,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u27 Z1570 27),(R Z6747 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2777 u38 38) u56 56),Z3864⟩,⟨⟨Z1003,Z5433,Z1003,Z1003⟩,⟨(R u116 Z1854 116),Z6998,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2974 121),(R Z4240 u56 56)⟩⟩,⟨⟨⟨Z191,(R Z4608 u56 56),Z191,Z191⟩,⟨Z1212,(R Z6026 u128 128),Z1212,Z1212⟩,⟨(R u108 Z2271 108),(R (R Z7533 u46 46) u110 110),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3378⟩,⟨⟨Z560,Z4925,Z560,Z560⟩,⟨(R u91 Z1424 91),(R Z6540 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2621 116),Z3661⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5147,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u80 Z1640 80),Z6819,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2819,(R Z3988 u8 8)⟩,⟨⟨(R u116 Z1035 116),Z5592,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1899 101),(R (R Z7062 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 (R u91 Z3041 91) 121),Z4308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4336,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5606,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1941 101),(R (R Z7089 u46 46) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4628,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1229,Z6064,Z1229,Z1229⟩,⟨Z2276,(R Z7543 u104 104),Z2276,Z2276⟩,Z3388⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4993,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1446,Z6564,Z1446,Z1446⟩,Z2639,Z3670⟩,⟨⟨Z884,(R Z5161 u56 56),Z884,Z884⟩,⟨Z1659,Z6827,Z1659,Z1659⟩,Z2834,(R Z4004 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z5743 u56 56),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R (R Z2009 u104 104) u111 111),Z7143,(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,(R (R Z3181 u30 30) u46 46)⟩,⟨⟨(R Z324 u8 8),(R Z4696 u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6138 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u47 Z2406 47),Z7657,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3456⟩,⟨⟨(R Z670 u69 69),Z5061,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1533 94),(R Z6618 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u116 Z2692 116),Z3784⟩,⟨⟨Z923,Z5235,Z923,Z923⟩,⟨Z1759,(R Z6882 u128 128),Z1759,Z1759⟩,(R (R Z2909 u104 104) u128 128),Z4080⟩⟩,⟨⟨⟨Z88,Z4504,Z88,Z88⟩,⟨Z1156,(R Z5848 u56 56),Z1156,Z1156⟩,⟨(R u108 Z2157 108),(R Z7335 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3268⟩,⟨⟨Z391,(R Z4802 u8 8),Z391,Z391⟩,⟨(R u27 Z1368 27),Z6362,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2558,(R (R Z7757 u46 46) u110 110),Z2558,Z2558⟩,Z3568⟩,⟨⟨(R u80 Z758 80),Z5102,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u94 Z1550 94),(R (R (R Z6671 u46 46) u110 110) u128 128),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨⟨(R u91 Z964 91),(R Z5399 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,(R Z6951 u104 104),Z1817,Z1817⟩,Z2946,Z4168⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4572,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 Z1187 85),Z5990,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2257 108),Z7503,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3337⟩,⟨⟨(R u10 Z481 10),Z4904,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1396 27),Z6456,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u116 Z2582 116),(R (R (R (R Z7807 u46 46) u104 104) u110 110) u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3616⟩,⟨⟨(R u80 Z821 80),Z5131,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u91 Z1590 91),(R (R Z6773 u46 46) u110 110),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2794,Z3875⟩,⟨⟨Z1016,(R Z5505 u56 56),Z1016,Z1016⟩,⟨(R u37 Z1880 37),(R Z7008 u128 128),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2979 121),Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4360,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1107,Z5650,Z1107,Z1107⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7108,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z3111 57)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4648,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1241,(R (R Z6079 u46 46) u110 110),Z1241,Z1241⟩,⟨(R u101 Z2320 101),(R (R Z7555 u46 46) u110 110),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3433⟩,⟨⟨Z619,Z5000,Z619,Z619⟩,⟨(R u94 (R u85 Z1475 85) 94),(R (R Z6577 u46 46) u110 110),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R u116 Z2677 116),Z3694⟩,⟨⟨Z894,Z5175,Z894,Z894⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6848 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2841,(R Z4016 u8 8)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4448,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1133,Z5750,Z1133,Z1133⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z7150 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z347 u69 69),(R Z4712 u56 56),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6166 u128 128),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u47 Z2443 47),(R Z7665 u104 104),(R u47 Z2443 47),(R u47 Z2443 47)⟩,Z3486⟩,⟨⟨(R u80 Z699 80),Z5074,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u94 Z1537 94),(R (R Z6625 u104 104) u128 128),(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u116 Z2696 116),Z3810⟩,⟨⟨Z931,(R Z5273 u56 56),Z931,Z931⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,(R u121 Z2930 121),Z4100⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4524,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1168,Z5852,Z1168,Z1168⟩,⟨(R u47 Z2188 47),(R Z7354 u104 104),(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3276⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4822 u8 8) u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1382 91),(R Z6369 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2562 u52 52),(R (R (R Z7770 u46 46) u104 104) u110 110),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3575⟩,⟨⟨(R u80 Z808 80),Z5110,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u27 Z1554 27),(R Z6723 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨⟨Z985,Z5407,Z985,Z985⟩,⟨Z1825,Z6972,Z1825,Z1825⟩,(R u57 Z2950 57),Z4188⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4584,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1193,Z5996,Z1193,Z1193⟩,⟨(R u108 Z2262 108),Z7522,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3352⟩,⟨⟨(R u27 Z522 27),Z4910,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1400 27),(R Z6464 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2586,(R (R Z7840 u46 46) u110 110),Z2586,Z2586⟩,Z3633⟩,⟨⟨(R u80 Z825 80),Z5136,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u91 Z1598 91),Z6796,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2801,Z3881⟩,⟨⟨Z1026,Z5518,Z1026,Z1026⟩,⟨(R u101 Z1890 101),(R (R Z7015 u104 104) u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 (R u27 Z3003 27) 57),Z4280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1117 u21 21) u30 30),Z5715,(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1970 37),Z7115,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z294 u69 69),Z4664,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1246,(R Z6097 u128 128),Z1246,Z1246⟩,⟨(R u47 Z2388 47),(R Z7566 u128 128),(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3439⟩,⟨⟨Z634,Z5020,Z634,Z634⟩,⟨(R u94 Z1483 94),Z6594,(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u116 Z2682 116),Z3750⟩,⟨⟨Z903,Z5181,Z903,Z903⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6855 u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2855,(R (R Z4036 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4464,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1137,Z5773,Z1137,Z1137⟩,⟨(R u121 Z2093 121),(R (R (R Z7162 u46 46) u110 110) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u47 Z3225 47)⟩,⟨⟨(R Z352 u69 69),Z4728,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,(R (R Z6269 u46 46) u110 110),Z1307,Z1307⟩,⟨(R u57 Z2499 57),Z7685,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3509⟩,⟨⟨Z724,Z5078,Z724,Z724⟩,⟨(R u94 Z1542 94),(R (R Z6661 u46 46) u110 110),(R u94 Z1542 94),(R u94 Z1542 94)⟩,Z2700,Z3817⟩,⟨⟨Z935,Z5340,Z935,Z935⟩,⟨Z1786,Z6899,Z1786,Z1786⟩,(R u121 Z2935 121),Z4120⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4540 u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1177 85),Z5872,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2205 108),Z7367,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3285 u56 56)⟩,⟨⟨(R Z455 u74 74),(R (R Z4864 u8 8) u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1388 91),(R (R Z6377 u46 46) u110 110),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u116 Z2570 116),(R (R Z7784 u46 46) u110 110),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3589⟩,⟨⟨(R u80 Z813 80),Z5114,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u27 Z1564 27),Z6736,(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2760,Z3861⟩,⟨⟨Z995,Z5416,Z995,Z995⟩,⟨Z1848,Z6992,Z1848,Z1848⟩,(R u57 Z2954 57),Z4224⟩⟩,⟨⟨⟨Z188,Z4596,Z188,Z188⟩,⟨Z1202,(R (R Z6006 u46 46) u110 110),Z1202,Z1202⟩,⟨(R u108 Z2267 108),Z7529,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3373⟩,⟨⟨(R u91 Z555 91),Z4918,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),(R (R Z6472 u46 46) u110 110),(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2613,Z3642⟩,⟨⟨(R u80 Z829 80),(R Z5144 u56 56),(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R (R Z1629 u16 16) u30 30),Z6803,(R (R Z1629 u16 16) u30 30),(R (R Z1629 u16 16) u30 30)⟩,Z2805,(R Z3976 u8 8)⟩,⟨⟨(R u116 Z1031 116),Z5584,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1895 101),Z7034,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 (R u91 Z3029 91) 121),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4408 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1125 85),Z5735,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1974 37),(R (R Z7131 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z298 u69 69),(R Z4680 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1250,Z6114,Z1250,Z1250⟩,⟨(R u47 Z2398 47),Z7649,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3446⟩,⟨⟨(R Z665 u69 69),Z5054,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1529 94),(R (R (R Z6606 u46 46) u104 104) u110 110),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u116 Z2687 116),Z3763⟩,⟨⟨Z909,(R Z5189 u56 56),Z909,Z909⟩,⟨(R Z1735 u38 38),(R (R Z6862 u104 104) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u116 Z2886 116),Z4052⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4480,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 Z1141 94),Z5787,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2117,Z7310,Z2117,Z2117⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u80 Z384 80),(R (R Z4764 u8 8) u56 56),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1348,Z6282,Z1348,Z1348⟩,⟨Z2541,(R Z7740 u128 128),Z2541,Z2541⟩,Z3539⟩,⟨⟨(R u80 Z751 80),Z5085,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u94 Z1546 94),(R (R Z6665 u46 46) u110 110),(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u37 Z2714 37),Z3823⟩,⟨⟨(R u27 Z945 27),Z5366,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,(R (R Z6926 u46 46) u110 110),Z1812,Z1812⟩,(R u121 Z2940 121),Z4148⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4556,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1182,Z5966,Z1182,Z1182⟩,⟨(R u108 Z2253 108),(R (R Z7385 u46 46) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3319⟩,⟨⟨(R u10 Z471 10),(R (R Z4885 u8 8) u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1392 91),Z6395,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u116 Z2578 116),(R Z7795 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3596⟩,⟨⟨(R u80 Z817 80),(R Z5123 u56 56),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u27 Z1572 27),Z6767,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2781,Z3866⟩,⟨⟨Z1006,(R Z5460 u56 56),Z1006,Z1006⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6999,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u121 Z2975 121),Z4244⟩⟩,⟨⟨⟨Z192,Z4612,Z192,Z192⟩,⟨(R Z1223 u56 56),Z6030,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2272 108),Z7536,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3380⟩,⟨⟨Z565,Z4930,Z565,Z565⟩,⟨(R u91 Z1425 91),(R (R Z6545 u46 46) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2623 116),Z3663⟩,⟨⟨(R u65 Z866 65),Z5150,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1643 94),Z6820,(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R Z2827 u56 56),(R Z3992 u8 8)⟩,⟨⟨Z1036,Z5593,Z1036,Z1036⟩,⟨(R u101 Z1901 101),Z7083,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3052,Z4312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26320 ok26320)
