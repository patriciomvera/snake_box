import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116985075893731368) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 1144037464077221984) (lf 2751766537) (lf 2751766537)) (node (lf 14832738501) (lf 8781388846397831544844) (lf 14832738501) (lf 14832738501)) (node (lf 16712114405) (lf 130857722298476) (lf 16712114405) (lf 16712114405))) (node (node (lf 900812293645844612) (lf 125355600674856) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288703017) (lf 990890333842407438) (lf 3288703017) (lf 3288703017)) (node (lf 9224371956933029675162) (lf 738668409583337486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751533025091634) (lf 135804450734160) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 141302345490593) (lf 8781496940485470027802) (lf 141302345490593) (lf 141302345490593)) (lf 3293453)) (node (node (lf 35736342732825) (lf 7822194198753371848744) (lf 35736342732825) (lf 35736342732825)) (node (lf 9371810785588751483038) (lf 8191147077034557440008) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 130307497500845) (lf 107763145932836) (lf 130307497500845) (lf 130307497500845)) (lf 3318163))) (node (node (node (lf 1335443) (lf 136352864755832) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 9372063005305799114848) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698602707) (lf 8707655913298387664908) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 8707854091473201627184) (lf 2039929) (lf 2039929))) (node (node (lf 94567463469188) (lf 123156980039726) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466531) (lf 1112485875721568288) (lf 1466531) (lf 1466531)) (node (lf 1008927827197329612) (lf 8117360104038119899150) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 9445881521099734106334)) (node (node (lf 8043618172539877081226) (lf 774711497837576220) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33539064504349) (lf 6051162634893771505672) (lf 33539064504349) (lf 33539064504349)) (node (lf 6778560549) (lf 9445804907121590779930) (lf 6778560549) (lf 6778560549)) (lf 3244321)) (node (node (lf 123158188531870) (lf 9298194933431208296488) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115557171377) (lf 8781650052977196253192) (lf 106115557171377) (lf 106115557171377)) (node (lf 139654017663206) (lf 8781496945983028166692) (lf 139654017663206) (lf 139654017663206)) (lf 3359103))) (node (node (node (lf 1351813) (lf 11543085084) (lf 1351813) (lf 1351813)) (node (lf 103915460010125) (lf 98415418146824) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376054867) (lf 1152998479011381260) (lf 6376054867) (lf 6376054867)) (node (lf 17114816699) (lf 9445804930211334963268) (lf 17114816699) (lf 17114816699))) (node (node (lf 1269907) (lf 123158187999296) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123072213014) (lf 13154803780) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 9445804900524521013262) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590849)) (node (node (lf 52229017165839) (lf 837768490630152220) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 8781289765007005958152) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040911015) (lf 129753110380576) (lf 16040911015) (lf 16040911015)) (lf 3391803)) (node (node (lf 99517413499043) (lf 9371954890327439704108) (lf 99517413499043) (lf 99517413499043)) (node (lf 565315) (lf 8781289767206029213708) (lf 565315) (lf 565315)) (node (lf 892977) (lf 9445732855025110859812) (lf 892977) (lf 892977)) (lf 14228217940))) (node (node (node (lf 1237127) (lf 98966650126366) (lf 1237127) (lf 1237127)) (node (lf 131403519221903) (lf 882803942651101196) (lf 131403519221903) (lf 131403519221903)) (node (lf 1549291054145634328) (lf 8707556835206096961550) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224768189)) (node (node (lf 116560313385092) (lf 139652204838996) (lf 116560313385092) (lf 116560313385092)) (node (lf 4362543157) (lf 882808893070671932) (lf 4362543157) (lf 4362543157)) (node (lf 6510338081) (lf 8781388854094412939290) (lf 6510338081) (lf 6510338081)) (lf 1157564759124410592)) (node (node (lf 122606218076303) (lf 1144031961552699420) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 6936714436824497684488) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 990879885126402080) (lf 16040960235) (lf 16040960235)) (lf 3260747)) (node (node (lf 8412526040113556504708) (lf 8412670162993851039802) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14362935430) (lf 6493974566855176880140) (lf 14362935430) (lf 14362935430)) (node (lf 2023651) (lf 129754989428796) (lf 2023651) (lf 2023651)) (lf 136348770959388)))) (node (node (node (node (lf 548871) (lf 1008900883859898412) (lf 548871) (lf 548871)) (node (lf 97318121824393) (lf 8265105231896812109908) (lf 97318121824393) (lf 97318121824393)) (node (lf 14832738445) (lf 107761535320076) (lf 14832738445) (lf 14832738445)) (node (lf 16980549845) (lf 8191201142220318539824) (lf 16980549845) (lf 16980549845))) (node (node (lf 106507) (lf 95669054717996) (lf 106507) (lf 106507)) (node (lf 106114751783081) (lf 12013748250) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725987057693) (lf 9445471634152094990350) (lf 68725987057693) (lf 68725987057693)) (lf 2089087)) (node (node (lf 101715631349897) (lf 7895981166252251250712) (lf 101715631349897) (lf 101715631349897)) (node (lf 138001394393243) (lf 140749501890640) (lf 138001394393243) (lf 138001394393243)) (node (lf 1153045214564941984) (lf 990876586591518746) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244303)) (node (node (lf 10625612834976808796184) (lf 9297996775047603634216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862567473) (lf 8781496930589865377800) (lf 70922862567473) (lf 70922862567473)) (node (lf 1067481769849749676) (lf 129753378816036) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3244397))) (node (node (node (lf 2483101701) (lf 1117015862219309152) (lf 2483101701) (lf 2483101701)) (node (lf 59927477755949) (lf 9298276032309361573990) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 8117414146134136815628) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 8781713125362212110384) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 13423247412) (lf 1171471) (lf 1171471)) (node (lf 11363716799950966136882) (lf 12013830180) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1135030266232471756) (lf 8117414147233648443406) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 9408965512754617893054)) (node (node (lf 33537051025421) (lf 1035920280117379100) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 630578719991365640) (lf 68723570860061) (lf 68723570860061)) (node (lf 125909316706469) (lf 7231862355198526914592) (lf 125909316706469) (lf 125909316706469)) (lf 3195173)) (node (node (lf 11208532131) (lf 7084360466799689891884) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728433) (lf 9445804897225986129928) (lf 141300197728433) (lf 141300197728433)) (node (lf 1144045712696983726) (lf 8781532974780047196196) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3539327))) (node (node (node (lf 1006706695) (lf 1638428) (lf 1006706695) (lf 1006706695)) (node (lf 846773498580074636) (lf 1071931485487259656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14967038103) (lf 9445723834631716569100) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 1153042459476590672) (lf 2072701) (lf 2072701))) (node (node (lf 14161240211) (lf 14228717652) (lf 14161240211) (lf 14161240211)) (node (lf 1515671) (lf 16577691740) (lf 1515671) (lf 1515671)) (node (lf 1144037465621479638) (lf 7231844337501482516506) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 8658034753)) (node (node (lf 88521357615255) (lf 864793387331960860) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 6493947543058389352456) (lf 139101174472885) (lf 139101174472885)) (node (lf 6913040425) (lf 792721500716531744) (lf 6913040425) (lf 6913040425)) (lf 3440961)) (node (node (lf 95119098552453) (lf 9372080992216517935150) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259480481796) (lf 84671790792716) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1056849) (lf 103365904662576) (lf 1056849) (lf 1056849)) (lf 16644137080))) (node (node (node (lf 1188963496369373188) (lf 117658348077086) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1071961176731410598) (lf 990890333708189708) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 87970459942926) (lf 6376104027) (lf 6376104027)) (lf 141304224719085)) (node (node (lf 10268893319) (lf 125359358771296) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 1062952878165819452) (lf 8120705081) (lf 8120705081)) (node (lf 6510321745) (lf 129752707727386) (lf 6510321745) (lf 6510321745)) (lf 1157563659344150720)) (node (node (lf 7010483411371519295630) (lf 1035953265466703900) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 8781388844198808289288) (lf 8523341871) (lf 8523341871)) (node (lf 16846282987) (lf 8191345248612301635616) (lf 16846282987) (lf 16846282987)) (lf 3260753)) (node (node (lf 11342766215) (lf 8486529196882861523002) (lf 11342766215) (lf 11342766215)) (node (lf 13490495625) (lf 8117288045344570212364) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 129755526299716) (lf 2056403) (lf 2056403)) (lf 774706006654812190)))) (node (node (node (node (lf 1138821) (lf 954865384912748602) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 9298185950421209350228) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465167) (lf 129751768203276) (lf 5436465167) (lf 5436465167)) (node (lf 16443416757) (lf 8191237171017337569328) (lf 16443416757) (lf 16443416757))) (node (node (lf 1171595) (lf 13423181868) (lf 1171595) (lf 1171595)) (node (lf 105564995961004) (lf 1112496870435356698) (lf 105564995961004) (lf 105564995961004)) (node (lf 12839492374438441861148) (lf 9530114062) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358985967)) (node (node (lf 85232590831888008332066826) (lf 9150539907251877609496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1126003273486450842) (lf 1062970470351863900) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772459235) (lf 1153006175592775706) (lf 15772459235) (lf 15772459235)) (lf 3195163)) (node (node (lf 10625756967207516209176) (lf 1117002670025932840) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241696) (lf 999873890375827464) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 792723699739787300) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 1144052853146370172) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 1112466082901360648) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804051) (lf 8191237151226128269324) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 990899676335702084) (lf 8389615675) (lf 8389615675))) (node (node (lf 9961593105864873598986) (lf 13423296570) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416622757) (lf 1112510065246175268) (lf 12416622757) (lf 12416622757)) (node (lf 69825498701855) (lf 8191237152325639897102) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841377)) (node (node (lf 51129505521677) (lf 810742494416699420) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221912093) (lf 8781280757807751200776) (lf 35738221912093) (lf 35738221912093)) (node (lf 134705543946405) (lf 8707601881097975398432) (lf 134705543946405) (lf 134705543946405)) (lf 3211569)) (node (node (lf 1351717) (lf 9298023798844391161900) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 78074720927756) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976881) (lf 1062939679261327396) (lf 7449976881) (lf 7449976881)) (lf 10603749406))) (node (node (node (lf 2617368583) (lf 15301640220) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877763625100) (lf 1112473779751305228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167513) (lf 9445795892225754628108) (lf 5839167513) (lf 5839167513)) (node (lf 68727329366109) (lf 1071986461069115472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12147957893) (lf 15436677222) (lf 12147957893) (lf 12147957893)) (node (lf 1466519) (lf 15973376110) (lf 1466519) (lf 1466519)) (node (lf 1144036915530088606) (lf 90170288537626) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304359002305)) (node (node (lf 88521357582479) (lf 1135012667535654940) (lf 88521357582479) (lf 88521357582479)) (node (lf 1135012671898730676) (lf 8781343808202534502408) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 991333) (lf 8781442900588476366880) (lf 991333) (lf 991333)) (lf 3195205)) (node (node (lf 99517413499013) (lf 8265006135112823734324) (lf 99517413499013) (lf 99517413499013)) (node (lf 954875284611965060) (lf 693631313797922828) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1007733) (lf 122057602613296) (lf 1007733) (lf 1007733)) (lf 92368305192988))) (node (node (node (lf 92919001325703) (lf 138549069316126) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176664227982) (lf 1112518859728715788) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 720654011073822734) (lf 14832853203) (lf 14832853203)) (lf 141304224653501)) (node (node (lf 10671546503) (lf 139653010145376) (lf 10671546503) (lf 10671546503)) (node (lf 16711622837) (lf 107764152664132) (lf 16711622837) (lf 16711622837)) (node (lf 53332555735073) (lf 792718202181648410) (lf 53332555735073) (lf 53332555735073)) (lf 3211529)) (node (node (lf 8191210140627843072142) (lf 1135043453861691420) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 9127460872) (lf 12953575583) (lf 12953575583)) (node (lf 7315693613) (lf 8707863089876363362336) (lf 7315693613) (lf 7315693613)) (lf 3227993)) (node (node (lf 11745419399) (lf 9150593972437638709312) (lf 11745419399) (lf 11745419399)) (node (lf 12175328519692063621130) (lf 90169349013516) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1728691) (lf 15838576720) (lf 1728691) (lf 1728691)) (lf 1026907585788018718)))) (node (node (node (node (lf 1204359) (lf 1116998270033264704) (lf 1204359) (lf 1204359)) (node (lf 828755251310133384) (lf 9150593984532266614870) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184724396580942) (lf 7231916387398939181068) (lf 184724396580942) (lf 184724396580942)) (node (lf 2040055) (lf 999895880608383024) (lf 2040055) (lf 2040055))) (node (node (lf 1206980094170578948) (lf 136350985551916) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 483379) (lf 1112510064575086618) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 140747018862606) (lf 139103322218715) (lf 139103322218715)) (lf 141304358756543)) (node (node (lf 837756402512576650) (lf 963857187447488540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026797) (lf 1153057310265835630) (lf 35738222026797) (lf 35738222026797)) (node (lf 1053968771944571042) (lf 9445723842328297963546) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3490079)) (node (node (lf 123708011454617) (lf 9298167911833444024360) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 8707854069482969071624) (lf 141300197744829) (lf 141300197744829)) (node (lf 7449927727) (lf 8781442902787499622436) (lf 7449927727) (lf 7449927727)) (lf 3375485))) (node (node (node (lf 13221568645) (lf 123155503644696) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 846775145363636232) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443482325) (lf 990868890010124300) (lf 16443482325) (lf 16443482325)) (node (lf 16980599003) (lf 1153029265336959044) (lf 16980599003) (lf 16980599003))) (node (node (lf 95668115988618) (lf 136351925076026) (lf 95668115988618) (lf 95668115988618)) (node (lf 134702859460773) (lf 1112519960850972708) (lf 134702859460773) (lf 134702859460773)) (node (lf 105785658228184424664121374) (lf 8707854072781503954958) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8658083937)) (node (node (lf 1302559) (lf 1116987273641295900) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 78074452492296) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099004218327990436) (lf 107762877497376) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3522869)) (node (node (lf 88255274414894044227608580) (lf 9150539918246993887276) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595545760) (lf 639588118269378572) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8657952849) (lf 8707854084876131860516) (lf 8657952849) (lf 8657952849)) (lf 12080734260))) (node (node (node (lf 1122439) (lf 17046683676) (lf 1122439) (lf 1122439)) (node (lf 97318524477583) (lf 16577036300) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120967253) (lf 6493947546356924235790) (lf 8120967253) (lf 8120967253)) (node (lf 114852675792889672121417788) (lf 9445732885811436437596) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 116558434287748) (lf 123159530176596) (lf 116558434287748) (lf 116558434287748)) (node (lf 1368215) (lf 98418102501424) (lf 1368215) (lf 1368215)) (node (lf 70925010329693) (lf 738675006653104154) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751841)) (node (node (lf 122608365609119) (lf 138551887888412) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564735) (lf 8191075019440519381000) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 8707709967489032486944) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 6641602578041397330052) (lf 8265006138411358617658) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909065) (lf 8781343810401557757964) (lf 15503909065) (lf 15503909065)) (node (lf 2007267) (lf 107764756545596) (lf 2007267) (lf 2007267)) (lf 13422911516))) (node (node (node (lf 110512261111941) (lf 102265856147496) (lf 110512261111941) (lf 110512261111941)) (node (lf 3288719405) (lf 12013649934) (lf 3288719405) (lf 3288719405)) (node (lf 16846151899) (lf 90169483231246) (lf 16846151899) (lf 16846151899)) (lf 139104664395965)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (node (lf 12416524441) (lf 999906881429028932) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 8781442897289941483546) (lf 8657838113) (lf 8657838113)) (lf 3178765)) (node (node (lf 35736342749213) (lf 9371720695450234617886) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325179) (lf 130851011411976) (lf 17114325179) (lf 17114325179)) (node (lf 139104127639781) (lf 9445795903220870905888) (lf 139104127639781) (lf 139104127639781)) (lf 3277149)) (node (node (lf 1384489) (lf 9372062987713613070400) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 738667310071709708) (lf 1925339) (lf 1925339)) (node (lf 8121131061) (lf 129757136912476) (lf 8121131061) (lf 8121131061)) (lf 774711504212951080))))) (node (node (node (node (node (lf 155653) (lf 783720902490964012) (lf 155653) (lf 155653)) (node (lf 3288670217) (lf 1035953272043389028) (lf 3288670217) (lf 3288670217)) (node (lf 15906480325) (lf 9445471633052583362572) (lf 15906480325) (lf 15906480325)) (node (lf 16712114389) (lf 140753461313646) (lf 16712114389) (lf 16712114389))) (node (node (lf 7379454317793297612932) (lf 126455112319016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362477613) (lf 999897533097164814) (lf 4362477613) (lf 4362477613)) (node (lf 1810525) (lf 8117306060842591354894) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 10805780617) (lf 1008889885857382424) (lf 10805780617) (lf 10805780617)) (node (lf 94905178124558541550665754) (lf 135804584968272) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 141302345474209) (lf 882790194729222170) (lf 141302345474209) (lf 141302345474209)) (lf 3326221)) (node (node (lf 53328528777241) (lf 7822203205952626606120) (lf 53328528777241) (lf 53328528777241)) (node (lf 1581121) (lf 8707655911099364409352) (lf 1581121) (lf 1581121)) (node (lf 139104127393965) (lf 11006509092) (lf 139104127393965) (lf 139104127393965)) (lf 3342687))) (node (node (node (lf 729663413244969092) (lf 1117009265149542484) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 26941055082509) (lf 9150621013826612281444) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 8781442889593360089100) (lf 14430134419) (lf 14430134419)) (node (lf 1056889) (lf 8781641067768174051376) (lf 1056889) (lf 1056889))) (node (node (lf 112159649513604) (lf 138550143057966) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466515) (lf 135800424103968) (lf 1466515) (lf 1466515)) (node (lf 1135030266232520916) (lf 8191147080333092323342) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881521099734106302)) (node (node (lf 18143888236557) (lf 837761893560287260) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 76974940848136) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162274341) (lf 90170691190816) (lf 59930162274341) (lf 59930162274341)) (lf 3277089)) (node (node (lf 1008911880453079192) (lf 9371981909726180720680) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 9445732839631948070920) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407344877742) (lf 882795692287361060) (lf 131407344877742) (lf 131407344877742)) (lf 3383707))) (node (node (node (lf 1613957) (lf 12080021532) (lf 1613957) (lf 1613957)) (node (lf 130304812884133) (lf 74774777298952) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104422856248672278) (lf 8191345237617185357836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250171) (lf 999920069864292432) (lf 16846250171) (lf 16846250171))) (node (node (lf 1728659) (lf 136352327729216) (lf 1728659) (lf 1728659)) (node (lf 1515699) (lf 1466448) (lf 1515699) (lf 1515699)) (node (lf 122610245099679) (lf 6051252716781923729434) (lf 122610245099679) (lf 122610245099679)) (lf 8658067521)) (node (node (lf 52228882915343) (lf 864790088797028380) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 5903651732698609958920) (lf 103916399665325) (lf 103916399665325)) (node (lf 1108016365720846502) (lf 130852622024736) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3522875)) (node (node (lf 125905692565667) (lf 9372080991117006307372) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 9445372553860781031436) (lf 1613893) (lf 1613893)) (node (lf 8657936465) (lf 8781713118765142343716) (lf 8657936465) (lf 8657936465)) (lf 14362435670))) (node (node (node (lf 1368199) (lf 102265185058846) (lf 1368199) (lf 1368199)) (node (lf 131403384938639) (lf 1112496869495832588) (lf 131403384938639) (lf 131403384938639)) (node (lf 1549304248956272664) (lf 8781343811501069385742) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 139105067180253)) (node (node (lf 2080579607) (lf 123159664394326) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 1112496872717058108) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329681) (lf 96767358402586) (lf 70925010329681) (lf 70925010329681)) (lf 1157564759124410560)) (node (node (lf 122608365592731) (lf 1026943867054456860) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 738665111048454152) (lf 4228341791) (lf 4228341791)) (node (lf 15906726115) (lf 999887084515360800) (lf 15906726115) (lf 15906726115)) (lf 3178833)) (node (node (lf 8412526040113757855876) (lf 8486457139288823463994) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15436677254) (lf 6936696424625011425292) (lf 15436677254) (lf 15436677254)) (node (lf 2023635) (lf 140750105870396) (lf 2023635) (lf 2023635)) (lf 138547794247708)))) (node (node (node (node (lf 286739) (lf 1135001673426501676) (lf 286739) (lf 286739)) (node (lf 101716705222821) (lf 9150548947436481200212) (lf 101716705222821) (lf 101716705222821)) (node (lf 15906480269) (lf 9395896332) (lf 15906480269) (lf 15906480269)) (node (lf 16980549813) (lf 8707709976285125509168) (lf 16980549813) (lf 16980549813))) (node (node (lf 122891) (lf 98967589650476) (lf 122891) (lf 122891)) (node (lf 106114751766697) (lf 16577151002) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725718556701) (lf 96766553096206) (lf 68725718556701) (lf 68725718556701)) (lf 70927023726687)) (node (node (lf 828750302635278472) (lf 9150359763266782461976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 855787295844221082) (lf 140754065293392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752589668512) (lf 999883785980477466) (lf 140752589668512) (lf 140752589668512)) (lf 3260687)) (node (node (lf 10625756950164884652056) (lf 1008916278968844328) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567457) (lf 882780299124572168) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135037413930401964) (lf 130852890460196) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3309933))) (node (node (node (lf 4630585349) (lf 1144037459983581280) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 9372081023002843512934) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820755) (lf 8781496932788888633356) (lf 6241820755) (lf 6241820755)) (node (lf 136905708437688) (lf 8117450201319434911804) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9961448981879698046982) (lf 123157382692916) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11363716797751741530148) (lf 1112485875990003748) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1826911) (lf 8781496933888400261134) (lf 1826911) (lf 1826911)) (lf 2105473)) (node (node (lf 51129237069837) (lf 1116985074618007580) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738221977645) (lf 8117197971152999383048) (lf 35738221977645) (lf 35738221977645)) (node (lf 134706081079493) (lf 738678305187987488) (lf 134706081079493) (lf 134706081079493)) (lf 3227941)) (node (node (lf 15235063971) (lf 9297969755648862617644) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728417) (lf 5682236762817187397644) (lf 141300197728417) (lf 141300197728417)) (node (lf 909421) (lf 9445615761434799013924) (lf 909421) (lf 909421)) (lf 10201686040))) (node (node (node (lf 1543577607) (lf 14227767324) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025444) (lf 1071931486091722760) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1108007568553951382) (lf 8707863078881247084556) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889492573) (lf 1062971565098647632) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12147957907) (lf 14362935382) (lf 12147957907) (lf 12147957907)) (node (lf 2023609) (lf 14899634270) (lf 2023609) (lf 2023609)) (node (lf 1008928926708973726) (lf 720660608143589402) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926620958785)) (node (node (lf 88521357615247) (lf 109963645501468) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971885) (lf 693629114774667272) (lf 139100905971885) (lf 139100905971885)) (node (lf 991335) (lf 8117360113933724549152) (lf 991335) (lf 991335)) (lf 3522881)) (node (node (lf 125905692598437) (lf 7084387492795500675124) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 6493947545257412608012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1056817) (lf 107763951239216) (lf 1056817) (lf 1056817)) (lf 16912572540))) (node (node (node (lf 1188972292462395396) (lf 123155906297886) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071953480082833550) (lf 1112510063635562508) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6241869851) (lf 6493974567954688507918) (lf 6241869851) (lf 6241869851)) (lf 141304224719069)) (node (node (lf 14429659287) (lf 126458870415456) (lf 14429659287) (lf 14429659287)) (node (lf 12953526453) (lf 1112518862949941308) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 130852219371546) (lf 8657838173) (lf 8657838173)) (lf 3252619)) (node (node (lf 8191075032088930599054) (lf 1117018059967332380) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 96766150443016) (lf 8523341855) (lf 8523341855)) (node (lf 1126030764565946594) (lf 8707854082677108604960) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3342673)) (node (node (lf 15503532199) (lf 9298194943326812946490) (lf 15503532199) (lf 15503532199)) (node (lf 13490487432) (lf 8191075021639542636556) (lf 13490487432) (lf 13490487432)) (node (lf 2056371) (lf 130855037943876) (lf 2056371) (lf 2056371)) (lf 783713205909569566)))) (node (node (node (node (lf 1204357) (lf 1116994971498381370) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 9150621005030519259220) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449862223) (lf 130851279847436) (lf 7449862223) (lf 7449862223)) (node (lf 9298276040562678857908) (lf 8707746005082144538672) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1269899) (lf 116559775957036) (lf 1269899) (lf 1269899)) (node (lf 105564995961000) (lf 98416626106394) (lf 105564995961000) (lf 105564995961000)) (node (lf 12839492372788973043740) (lf 120955809267726) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304358985951)) (node (node (lf 85232590957988797898440714) (lf 8265105198911463276568) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 1071977669606621276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 8191345245313766752282) (lf 15369789603) (lf 15369789603)) (lf 3326235)) (node (node (lf 106113677910169) (lf 8486457129393218813992) (lf 106113677910169) (lf 106113677910169)) (node (lf 96718788228421268288176160) (lf 1062924286098538504) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8523735147) (lf 8117360116132747804708) (lf 8523735147) (lf 8523735147)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 10200776728) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 806229004821676040) (lf 59927477723149) (lf 59927477723149)) (node (lf 14295916741) (lf 8707745985290935238668) (lf 14295916741) (lf 14295916741)) (node (lf 8523833403) (lf 999906875724660804) (lf 8523833403) (lf 8523833403))) (node (node (lf 81605370723245044522893318) (lf 116560715481146) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 134702591025317) (lf 999897534573559844) (lf 134702591025317) (lf 134702591025317)) (node (lf 69825364418591) (lf 9445615749340171108366) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841345)) (node (node (lf 51131384602653) (lf 837764092583575580) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311917) (lf 9445363544462503018504) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820260036) (lf 8781388857392947822624) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309873)) (node (node (lf 55528357437477) (lf 1026930677746794540) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197630113) (lf 6493893502061884063756) (lf 141300197630113) (lf 141300197630113)) (node (lf 1056879) (lf 1071946878650286116) (lf 1056879) (lf 1056879)) (lf 11275427880))) (node (node (node (lf 9597689991) (lf 15435874332) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1112477078286237708) (lf 1433647) (lf 1433647)) (node (lf 8120967255) (lf 9445804899425009385484) (lf 8120967255) (lf 8120967255)) (node (lf 68726792364093) (lf 1153051255569743952) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14295441541) (lf 16644636792) (lf 14295441541) (lf 14295441541)) (node (lf 1564839) (lf 17181892736) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 6493992588950267789338) (lf 1843297) (lf 1843297)) (lf 141304358969569)) (node (node (lf 122606352326807) (lf 123158724870172) (lf 122606352326807) (lf 122606352326807)) (node (lf 1135012671898730668) (lf 87970057289736) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 827433) (lf 7231970441589584003104) (lf 827433) (lf 827433)) (lf 3227973)) (node (node (lf 125906229502117) (lf 9298023803242437673012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 8117261023746805940236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 111830139851395718072385586) (lf 129754184122416) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94567328481308))) (node (node (node (lf 110511187370119) (lf 139648580960286) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 1112519959240359948) (lf 1450033) (lf 1450033)) (node (lf 16846135515) (lf 8191075022739054264334) (lf 16846135515) (lf 16846135515)) (lf 141304224522429)) (node (node (lf 14429708439) (lf 126459138850916) (lf 14429708439) (lf 14429708439)) (node (lf 12953526441) (lf 135802840023108) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313249) (lf 8117360110635189665818) (lf 70925010313249) (lf 70925010313249)) (lf 3227913)) (node (node (lf 8191210140077751713934) (lf 7822176178857304195102) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 120955406614536) (lf 17114341567) (lf 17114341567)) (node (lf 8389500973) (lf 8781650066171335786528) (lf 8389500973) (lf 8389500973)) (lf 3178845)) (node (node (lf 15503581351) (lf 9298167925027583557696) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 6493992581253686394892) (lf 1794253) (lf 1794253)) (node (lf 9224480056518695862450) (lf 15972810832) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116979578335592478)))) (node (node (node (node (lf 1335431) (lf 1135012668542779456) (lf 1335431) (lf 1335431)) (node (lf 828759099802173576) (lf 9372081014206750490710) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14430150867) (lf 792710505600253964) (lf 14430150867) (lf 14430150867)) (node (lf 2089207) (lf 1062946276331094064) (lf 2089207) (lf 2089207))) (node (node (lf 1206988890263601156) (lf 138550008840236) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 417811) (lf 1062947928685772826) (lf 417811) (lf 417811)) (node (lf 123709890928845) (lf 6936768483318561112078) (lf 123709890928845) (lf 123709890928845)) (lf 140204578824415)) (node (node (lf 981871590588432522) (lf 1008893184392282140) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738222026781) (lf 5239505895649074839560) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 8781650062872800903194) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 105563922088088) (lf 8486529186987256873000) (lf 105563922088088) (lf 105563922088088)) (node (lf 106115691323553) (lf 8781641045777941495816) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523735087) (lf 7231970443788607258660) (lf 8523735087) (lf 8523735087)) (lf 3391869))) (node (node (node (lf 1155205) (lf 136349643374616) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 1112492471180820488) (lf 103915728511117) (lf 103915728511117)) (node (lf 16443416773) (lf 999876089399083020) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 8191345268403510935620) (lf 16980598971) (lf 16980598971))) (node (node (lf 783713206178758790) (lf 138550948364346) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16443220149) (lf 12013928496) (lf 16443220149) (lf 16443220149)) (node (lf 123710025195735) (lf 8781641049076476379150) (lf 123710025195735) (lf 123710025195735)) (lf 8658083905)) (node (node (lf 18144022454287) (lf 1135001672419213340) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810909) (lf 6936615357632695353352) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074083391570215076) (lf 10738073632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 95119098552483) (lf 8265105209906579554348) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933595480224) (lf 8117206980551277395980) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449747505) (lf 8781641061171104284708) (lf 7449747505) (lf 7449747505)) (lf 12483387450))) (node (node (node (lf 10134610055) (lf 92369580261406) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221927) (lf 806241099718197260) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510256153) (lf 6936669404126758780942) (lf 6510256153) (lf 6510256153)) (node (lf 114852675792886373586534460) (lf 9445804943405474496604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 116560313385106) (lf 125358553464916) (lf 116560313385106) (lf 116560313385106)) (node (lf 2023591) (lf 135801497845808) (lf 2023591) (lf 2023591)) (node (lf 53332690051105) (lf 8117306067439661121562) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751809)) (node (node (lf 87421577519247) (lf 1026937269984591900) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592315) (lf 8707583853505326350344) (lf 4362592315) (lf 4362592315)) (node (lf 7449976939) (lf 8781496943784004911136) (lf 7449976939) (lf 7449976939)) (lf 3162443)) (node (node (lf 8412526040113757855906) (lf 9298023806540972556346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794311) (lf 9445426597056309575692) (lf 15503794311) (lf 15503794311)) (node (lf 2007251) (lf 12617121852) (lf 2007251) (lf 2007251)) (lf 116557561364508))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 846775145766289422) (lf 3288719401) (lf 3288719401)) (node (lf 14967070875) (lf 6493992582353198022670) (lf 14967070875) (lf 14967070875)) (lf 139104127525053)) (node (node (lf 2214797321) (lf 138553901154406) (lf 2214797321) (lf 2214797321)) (node (lf 16711622825) (lf 1071964475467087940) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 7231970438291049119770) (lf 70925010214945) (lf 70925010214945)) (lf 3195149)) (node (node (lf 53328528793629) (lf 8412670147600688250910) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 7231916385199915925512) (lf 12819226783) (lf 12819226783)) (node (lf 139104127639725) (lf 9445804910420125663264) (lf 139104127639725) (lf 139104127639725)) (lf 3342685)) (node (node (lf 22542605918217) (lf 1008922878186094676) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794187) (lf 8117306059743079727116) (lf 1794187) (lf 1794187)) (node (lf 8389566549) (lf 130856648556636) (lf 8389566549) (lf 8389566549)) (lf 783718703467708456))))) (node (node (node (node (node (lf 155655) (lf 837764098019508268) (lf 155655) (lf 155655)) (node (lf 97318121824421) (lf 1117018065336205412) (lf 97318121824421) (lf 97318121824421)) (node (lf 13758931085) (lf 96766418878476) (lf 13758931085) (lf 13758931085)) (node (lf 16712114357) (lf 7231970450385677025328) (lf 16712114357) (lf 16712114357))) (node (node (lf 900812294652502150) (lf 136350717116456) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477609) (lf 1071955127135223822) (lf 4362477609) (lf 4362477609)) (node (lf 68725987057749) (lf 8191093037137563779086) (lf 68725987057749) (lf 68725987057749)) (lf 9335178535360133824700)) (node (node (lf 12416458905) (lf 1116976278524887064) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 129754385449040) (lf 105016045559963) (lf 105016045559963)) (node (lf 140752589668572) (lf 8117450182627737239578) (lf 140752589668572) (lf 140752589668572)) (lf 3162383)) (node (node (lf 53330676293661) (lf 9297942731852075089960) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010401) (lf 8117414143935113560072) (lf 35738222010401) (lf 35738222010401)) (node (lf 1135037413930598604) (lf 120957285662756) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1135023663659057236) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 9298194966416557129828) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698569875) (lf 9445525676248111906828) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477940) (lf 8707863098672456384560) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 918828891447050372) (lf 102266661453876) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1482805) (lf 1112510064977739808) (lf 1482805) (lf 1482805)) (node (lf 1135030266232520908) (lf 8707655914397899292686) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 9445881521099733975230)) (node (node (lf 33537319477275) (lf 109962437394460) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 6493884492663606050824) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497681093) (lf 6493992592248802672672) (lf 130307497681093) (lf 130307497681093)) (lf 3293473)) (node (node (lf 123158188531864) (lf 9372080988917983051816) (lf 123158188531864) (lf 123158188531864)) (node (lf 141300197728441) (lf 8781713103371979554824) (lf 141300197728441) (lf 141300197728441)) (node (lf 139654017663150) (lf 8117450188125295378468) (lf 139654017663150) (lf 139654017663150)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 12482723868) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 990890333439754248) (lf 130303739076749) (lf 130303739076749)) (node (lf 14967038163) (lf 8707854071681992327180) (lf 14967038163) (lf 14967038163)) (node (lf 16846119099) (lf 1062970465587003472) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (node (lf 1564857) (lf 2023504) (lf 1564857) (lf 1564857)) (node (lf 140202699612319) (lf 87971265249306) (lf 140202699612319) (lf 140202699612319)) (lf 70926889394241)) (node (node (lf 86441664369572614550798358) (lf 1116991671687872540) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021045) (lf 6051225685288554807304) (lf 139100906021045) (lf 139100906021045)) (node (lf 843877) (lf 6936768493214165762080) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 125906229436579) (lf 9150539919346505515054) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487139394) (lf 5903651734897633214476) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 8657936433) (lf 9445795905419894161444) (lf 8657936433) (lf 8657936433)) (lf 15033524320))) (node (node (node (lf 1122313) (lf 13423067166) (lf 1122313) (lf 1122313)) (node (lf 131404458745999) (lf 98415686582284) (lf 131404458745999) (lf 131404458745999)) (node (lf 1549304248956256280) (lf 9445426598155821203470) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 139105067180221)) (node (node (lf 10268893331) (lf 136353804124246) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 990895284127760444) (lf 8120639541) (lf 8120639541)) (node (lf 53332689952801) (lf 103364428267546) (lf 53332689952801) (lf 53332689952801)) (lf 1157564759124213952)) (node (node (lf 122606218043535) (lf 1117015860944044060) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 8191093033839028895752) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 1062937480238071840) (lf 16846266603) (lf 16846266603)) (lf 3211601)) (node (node (lf 11342766243) (lf 9150539925943575281722) (lf 11342766243) (lf 11342766243)) (node (lf 126458200129670) (lf 7231844329804901122060) (lf 126458200129670) (lf 126458200129670)) (node (lf 2023603) (lf 13153992772) (lf 2023603) (lf 2023603)) (lf 139647305891868)))) (node (node (node (node (lf 548883) (lf 864793392365174842) (lf 548883) (lf 548883)) (node (lf 97318121808009) (lf 8412724220483030745172) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 120955675049996) (lf 6376005711) (lf 6376005711)) (node (lf 16443547861) (lf 882802289357127728) (lf 16443547861) (lf 16443547861))) (node (node (lf 221195) (lf 102266124582956) (lf 221195) (lf 221195)) (node (lf 864788446912544936) (lf 1112492472388780058) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861204) (lf 103363622961166) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634747966)) (node (node (lf 1269787) (lf 7896161310237346398232) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 999920075568562268) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140752589652128) (lf 1062934181703188506) (lf 140752589652128) (lf 140752589652128)) (lf 3326223)) (node (node (lf 10625756967207516225564) (lf 1026930677478359080) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862469153) (lf 8191237149027105013768) (lf 70922862469153) (lf 70922862469153)) (node (lf 9298226494919463764140) (lf 6936768495413189017636) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 1135043454868357240) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 9372081032898448162936) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241820741) (lf 882782498147827724) (lf 6241820741) (lf 6241820741)) (node (lf 140754200477880) (lf 8707854098070271393852) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9961593097067773902854) (lf 138550545711156) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 103916265447589) (lf 846775147242684452) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701911) (lf 882783597659455502) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841401)) (node (node (lf 51131384569883) (lf 1134999473395925020) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738221977629) (lf 8190984947447971807240) (lf 35738221977629) (lf 35738221977629)) (node (lf 134706081079461) (lf 8117306070738196004896) (lf 134706081079461) (lf 134706081079461)) (lf 3309861)) (node (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 106115288670369) (lf 5903597691702104670220) (lf 106115288670369) (lf 106115288670369)) (node (lf 8657952877) (lf 990882084149657636) (lf 8657952877) (lf 8657952877)) (lf 1138716))) (node (node (node (lf 2617319431) (lf 14362001436) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693858444) (lf 806222408020246540) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510272597) (lf 8781650055176219508748) (lf 6510272597) (lf 6510272597)) (node (lf 70926889492541) (lf 1071978764487606352) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14295441555) (lf 15034024032) (lf 14295441555) (lf 14295441555)) (node (lf 1564851) (lf 16577708126) (lf 1564851) (lf 1564851)) (node (lf 1144037465621479582) (lf 8117288053041151606810) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 8657838145)) (node (node (lf 105014166282395) (lf 1116994970222805020) (lf 105014166282395) (lf 105014166282395)) (node (lf 864795044787683500) (lf 8117261021547782684680) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 843817) (lf 8191147090228696973344) (lf 843817) (lf 843817)) (lf 3547567)) (node (node (lf 125906229469349) (lf 8264979113515059462196) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 6936669403027247153164) (lf 117111747322053) (lf 117111747322053)) (node (lf 663601) (lf 11811815472) (lf 663601) (lf 663601)) (lf 17046790270))) (node (node (node (lf 1188972293469052934) (lf 125354929586206) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1071961176731410574) (lf 999897532962947084) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6376087579) (lf 6936696425724523053070) (lf 6376087579) (lf 6376087579)) (lf 141304224719037)) (node (node (lf 10671546515) (lf 136354475212896) (lf 10671546515) (lf 10671546515)) (node (lf 12416622761) (lf 1071960077420576828) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 6936768489915630878746) (lf 6510321697) (lf 6510321697)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 1135032458745249820) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 103363220307976) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 8781641058972081029152) (lf 1941613) (lf 1941613)) (lf 3539287)) (node (node (lf 11745419427) (lf 9298276008120105762874) (lf 11745419427) (lf 11745419427)) (node (lf 745551) (lf 8707583855704349605900) (lf 745551) (lf 745551)) (node (lf 1859795) (lf 14764703824) (lf 1859795) (lf 1859795)) (lf 837756401438113822)))) (node (node (node (node (lf 1335429) (lf 1135009370007896122) (lf 1335429) (lf 1335429)) (node (lf 828759099802173604) (lf 9298276022413756923988) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989263) (lf 140746884644876) (lf 6375989263) (lf 6375989263)) (node (lf 1040503) (lf 8781532981377116962864) (lf 1040503) (lf 1040503))) (node (node (lf 1155085) (lf 117659287601196) (lf 1155085) (lf 1155085)) (node (lf 105564995944616) (lf 135800021450778) (lf 105564995944616) (lf 105564995944616)) (node (lf 12839492374438441811996) (lf 129751902421006) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304358887647)) (node (node (lf 85232590957989897410068490) (lf 9150548914451132366872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 1153042462899437660) (lf 1548349) (lf 1548349)) (node (lf 15772475619) (lf 8707854079378573721626) (lf 15772475619) (lf 15772475619)) (lf 3490077)) (node (node (lf 123705863954585) (lf 9298113868637915480104) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 1071931485487497224) (lf 106115691421873) (lf 106115691421873)) (node (lf 7449960495) (lf 8191147092427720228900) (lf 7449960495) (lf 7449960495)) (lf 3187075))) (node (node (node (lf 1122437) (lf 86871619387416) (lf 1122437) (lf 1122437)) (node (lf 103915728511141) (lf 12013600776) (lf 103915728511141) (lf 103915728511141)) (node (lf 134705007206597) (lf 8781532961585907662860) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114833147) (lf 1062957271447371844) (lf 17114833147) (lf 17114833147))) (node (node (lf 86871016292486) (lf 123157785346106) (lf 86871016292486) (lf 86871016292486)) (node (lf 16443187381) (lf 1062947929356861476) (lf 16443187381) (lf 16443187381)) (node (lf 105785658228184424664186958) (lf 990869989521752078) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658083961)) (node (node (lf 51131384569869) (lf 864785690750451740) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 5682236760618164142088) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008066820260004) (lf 96767761055776) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424565)) (node (node (lf 88255274378863047984037892) (lf 1117002670294368300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7121298999747529801888) (lf 6936615359831718608908) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 909393) (lf 1153011673150914596) (lf 909393) (lf 909393)) (lf 11543863340))) (node (node (node (lf 10134560903) (lf 16643981340) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 1112479277309526028) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272537) (lf 6051225688587089690638) (lf 6510272537) (lf 6510272537)) (node (lf 114852675792889672658419772) (lf 1153052355081388112) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14295670937) (lf 16913072252) (lf 14295670937) (lf 14295670937)) (node (lf 1564823) (lf 846775148047990832) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 6936714446720102334490) (lf 6510338141) (lf 6510338141)) (lf 141304358969537)) (node (node (lf 105014166282383) (lf 125357748158492) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 6936696422425988169736) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 8120999977) (lf 8117414157129253093408) (lf 8120999977) (lf 8120999977)) (lf 3260741)) (node (node (lf 125905692565637) (lf 1008916279774150708) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276696404100) (lf 8191048000041778364428) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2023669) (lf 130853695766576) (lf 2023669) (lf 2023669)) (lf 102263909990428))) (node (node (node (lf 92919001325701) (lf 94569274638376) (lf 92919001325701) (lf 92919001325701)) (node (lf 26941189365801) (lf 806229005224329230) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853147) (lf 8707583856803861233678) (lf 14832853147) (lf 14832853147)) (lf 139104664527069)) (node (node (lf 14429642887) (lf 136354743648356) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 990899682174271556) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 8191147086930162090010) (lf 8657838161) (lf 8657838161)) (lf 3260681)) (node (node (lf 1318945) (lf 7895981169550786134046) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 122054918258696) (lf 12819325103) (lf 12819325103)) (node (lf 68726792429613) (lf 9445732852826087604256) (lf 68726792429613) (lf 68726792429613)) (lf 3195229)) (node (node (lf 15503515783) (lf 9371954901322555981888) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 6936714439023520940044) (lf 1925325) (lf 1925325)) (node (lf 8389599349) (lf 17180917840) (lf 8389599349) (lf 8389599349)) (lf 1134993976845107230)))) (node (node (node (node (lf 1204363) (lf 1144019867797536832) (lf 1204363) (lf 1204363)) (node (lf 828759099802157192) (lf 9298185957018279116896) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14698586323) (lf 8117360102938608271372) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 1071953475720052784) (lf 2023655) (lf 2023655))) (node (node (lf 1206988891270258698) (lf 139649520484396) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1482931) (lf 1112479278651703328) (lf 1482931) (lf 1482931)) (node (lf 139103322218709) (lf 7231916388498450808846) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824383)) (node (node (lf 981886983952621706) (lf 1026907583170199580) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723839311931) (lf 5682227753418909384712) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 8781713113267584204826) (lf 7315693637) (lf 7315693637)) (lf 3178785)) (node (node (lf 123156108132504) (lf 9150611973642008690728) (lf 123156108132504) (lf 123156108132504)) (node (lf 141300197744817) (lf 9445723832432693313544) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407411994799) (lf 8117414159328276348964) (lf 131407411994799) (lf 131407411994799)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 10603446300) (lf 11074117765) (lf 11074117765)) (node (lf 130304812916909) (lf 882803942382665736) (lf 130304812916909) (lf 130304812916909)) (node (lf 1098999269653364932) (lf 1062926485121794060) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114816747) (lf 9445723865418042146884) (lf 17114816747) (lf 17114816747))) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (node (lf 16443154597) (lf 12617932860) (lf 16443154597) (lf 16443154597)) (node (lf 140202833862871) (lf 8781650056275731136526) (lf 140202833862871) (lf 140202833862871)) (lf 8658067577)) (node (node (lf 52229017165851) (lf 109962840096796) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 8190993954647226564616) (lf 68723570745373) (lf 68723570745373)) (node (lf 1099008066820014244) (lf 120957017227296) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3522871)) (node (node (lf 99517145063587) (lf 9150548925446248644652) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933327044768) (lf 8190993956846249820172) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1056877) (lf 9445723847825856102436) (lf 1056877) (lf 1056877)) (lf 12886040640))) (node (node (node (lf 11208351879) (lf 94568603549726) (lf 11208351879) (lf 11208351879)) (node (lf 105015240155279) (lf 1112485874379390988) (lf 105015240155279) (lf 105015240155279)) (node (lf 8120868889) (lf 8117261024846317568014) (lf 8120868889) (lf 8120868889)) (node (lf 141304224768237) (lf 8781713150650979549278) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 954862087250788484) (lf 126458065109076) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023575) (lf 1112518862144634928) (lf 2023575) (lf 2023575)) (node (lf 6510338129) (lf 8191093043734633545754) (lf 6510338129) (lf 6510338129)) (lf 141304224555201)) (node (node (lf 122606218076311) (lf 1117009263874179100) (lf 122606218076311) (lf 122606218076311)) (node (lf 4362592287) (lf 8781370829800298774536) (lf 4362592287) (lf 4362592287)) (node (lf 7315742819) (lf 882793493264105504) (lf 7315742819) (lf 7315742819)) (lf 3195211)) (node (node (lf 8412490009117514285188) (lf 954873084648259642) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503908999) (lf 6051252709085342334988) (lf 15503908999) (lf 15503908999)) (node (lf 2007219) (lf 120958896275516) (lf 2007219) (lf 2007219)) (lf 117657073008668))) (node (node (node (lf 756688309476966532) (lf 13423149096) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4362477615) (lf 1112492471583473678) (lf 4362477615) (lf 4362477615)) (node (lf 14698569883) (lf 6936714440123032567822) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 10805780631) (lf 138555109113976) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 1153029268759904324) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 8117414153830718210074) (lf 141302345490653) (lf 141302345490653)) (lf 3244301)) (node (node (lf 53328528793625) (lf 9150539910550412492830) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 792708306576998408) (lf 17114325167) (lf 17114325167)) (node (lf 139104127590605) (lf 96768029491236) (lf 139104127590605) (lf 139104127590605)) (lf 3162463)) (node (node (lf 26940786647049) (lf 1117015866312949856) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925259) (lf 8191093036038052151308) (lf 1925259) (lf 1925259)) (node (lf 8389566517) (lf 129757271130206) (lf 8389566517) (lf 8389566517)) (lf 954855489308098600))))) (node (node (node (node (node (lf 286727) (lf 109962706640940) (lf 286727) (lf 286727)) (node (lf 92919941079177) (lf 1117019164847833190) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611405) (lf 103363488743436) (lf 15906611405) (lf 15906611405)) (node (lf 16980549861) (lf 8117414165925346115632) (lf 16980549861) (lf 16980549861))) (node (node (lf 900812294652502148) (lf 138549740404776) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11215908654132681343016) (lf 806234503587856410) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 53332555767837) (lf 8781388847497343172622) (lf 53332555767837) (lf 53332555767837)) (lf 9445872510601273245884)) (node (node (lf 12416393353) (lf 7822194189957278826520) (lf 12416393353) (lf 12416393353)) (node (lf 138001528627387) (lf 130853897093200) (lf 138001528627387) (lf 138001528627387)) (node (lf 123709958095008) (lf 9445615755937240875034) (lf 123709958095008) (lf 123709958095008)) (lf 3211535)) (node (node (lf 53330676293657) (lf 7822257249148155150376) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 8707709954294892953608) (lf 35738221944865) (lf 35738221944865)) (node (lf 1135037413930598572) (lf 122056797306916) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3195245))) (node (node (node (lf 872488965) (lf 1117010364661170262) (lf 872488965) (lf 872488965)) (node (lf 33538393350157) (lf 9371981942711529554020) (lf 33538393350157) (lf 33538393350157)) (node (lf 981902380739747986) (lf 7231970430594467725324) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153058410315284664) (lf 8781650074967428808752) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 112161729912970) (lf 105565196386356) (lf 112161729912970) (lf 112161729912970)) (node (lf 93091568025198314593337380) (lf 1112518861070893088) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135028616763703500) (lf 8781442890692871716878) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 9445881518900173848766)) (node (node (lf 51129505521691) (lf 1026913080728420380) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860077) (lf 6936606350433440595976) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307497681061) (lf 6936714450018637217824) (lf 130307497681061) (lf 130307497681061)) (lf 3326241)) (node (node (lf 1335331) (lf 6862999537914772619308) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 9445795890026731372552) (lf 106115557105825) (lf 106115557105825)) (node (lf 139654017630382) (lf 8191237164420267802660) (lf 139654017630382) (lf 139654017630382)) (lf 3441023))) (node (node (node (lf 1105927) (lf 12885426204) (lf 1105927) (lf 1105927)) (node (lf 130304812884109) (lf 999897532694511624) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430134423) (lf 8781641047976964751372) (lf 14430134423) (lf 14430134423)) (node (lf 9372081034554964132026) (lf 1071977664975962192) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14161207443) (lf 139650862661696) (lf 14161207443) (lf 14161207443)) (node (lf 1515687) (lf 14765416540) (lf 1515687) (lf 1515687)) (node (lf 140202699579551) (lf 6936696432321592819738) (lf 140202699579551) (lf 140202699579551)) (lf 8658034785)) (node (node (lf 86441664369572064459407374) (lf 1135006070465789980) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115557138605) (lf 84671522357256) (lf 106115557138605) (lf 106115557138605)) (node (lf 8121016421) (lf 7231916398394055458848) (lf 8121016421) (lf 8121016421)) (lf 3375425)) (node (node (lf 99517413531813) (lf 9298276001523035996206) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463387459588) (lf 6051225687487578062860) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315529777) (lf 9445804912619148918820) (lf 7315529777) (lf 7315529777)) (lf 15301959780))) (node (node (node (lf 9740061028098481635332) (lf 116558836432926) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 855780697969049742) (lf 135799081926668) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1794139) (lf 6051252710184853962766) (lf 1794139) (lf 1794139)) (lf 139105067049149)) (node (node (lf 10671562903) (lf 139652339056726) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 1112510066856788028) (lf 4362543145) (lf 4362543145)) (node (lf 70925010329633) (lf 10335420442) (lf 70925010329633) (lf 70925010329633)) (lf 1157564758855778496)) (node (node (lf 122608365592719) (lf 1144037459110920220) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 8707601867903835865096) (lf 4228243487) (lf 4228243487)) (node (lf 16040943843) (lf 1153009474127659040) (lf 16040943843) (lf 16040943843)) (lf 3244369)) (node (node (lf 11745435815) (lf 9298167921729048674362) (lf 11745435815) (lf 11745435815)) (node (lf 15436791942) (lf 720652911562194956) (lf 15436791942) (lf 15436791942)) (node (lf 2056419) (lf 120959433146436) (lf 2056419) (lf 2056419)) (lf 756691608145297438)))) (node (node (node (node (lf 1106053) (lf 109963646165050) (lf 1106053) (lf 1106053)) (node (lf 101716168319113) (lf 9150593983432754987092) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449747535) (lf 122055186694156) (lf 7449747535) (lf 7449747535)) (node (lf 16443547829) (lf 8117450194722365145136) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155211) (lf 105564659515436) (lf 1155211) (lf 1155211)) (node (lf 97318457409704) (lf 882803943590625306) (lf 97318457409704) (lf 97318457409704)) (node (lf 12839366271999406669852) (lf 107761669537806) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 115457138711704186634616894)) (node (node (lf 32437673631771) (lf 8265096191712208519192) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 1112511168515915868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504023779) (lf 1071941381092147226) (lf 15504023779) (lf 15504023779)) (lf 3162395)) (node (node (lf 10625756967207516225560) (lf 1035937876733116456) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 96718788228421268288241712) (lf 990866690986868744) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1135037413527748780) (lf 7231916400593078714404) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3391859))) (node (node (node (lf 4630618117) (lf 1144050654123114616) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723173) (lf 806221308240166920) (lf 59927477723173) (lf 59927477723173)) (node (lf 121510330785989) (lf 8117450174931155845132) (lf 121510330785989) (lf 121510330785989)) (node (lf 8523849851) (lf 8781641074365243818044) (lf 8523849851) (lf 8523849851))) (node (node (lf 9961593105863866925062) (lf 105565599039546) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685090997) (lf 98417297195044) (lf 12685090997) (lf 12685090997)) (node (lf 53332690001951) (lf 8117450176030667472910) (lf 53332690001951) (lf 53332690001951)) (lf 8658083965)) (node (node (lf 33537319477261) (lf 1144006672784883740) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311925) (lf 8707493781512778776584) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307497435301) (lf 8191093047033168429088) (lf 130307497435301) (lf 130307497435301)) (lf 3506479)) (node (node (lf 1017911383462019235) (lf 9297996777246626889772) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 6051171644292049518604) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976913) (lf 999889283538616356) (lf 7449976913) (lf 7449976913)) (lf 10604339230))) (node (node (node (lf 1543626759) (lf 15033171996) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877965025420) (lf 806229005090111500) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8120885333) (lf 8781713105571002810380) (lf 8120885333) (lf 8120885333)) (node (lf 70926889361469) (lf 1153043558988234832) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14295670931) (lf 15302459492) (lf 14295670931) (lf 14295670931)) (node (lf 1466535) (lf 15839158380) (lf 1466535) (lf 1466535)) (node (lf 1144037465621446814) (lf 8707583863400931000346) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304359002337)) (node (node (lf 122606352326811) (lf 1135009369000722460) (lf 122606352326811) (lf 122606352326811)) (node (lf 9298023808194401697964) (lf 8707556831907562078216) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8121016361) (lf 8707655924293503942688) (lf 8121016361) (lf 8121016361)) (lf 3178821)) (node (node (lf 125905424130181) (lf 9297996781644673400884) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377215173) (lf 7231817308207136849932) (lf 125908377215173) (lf 125908377215173)) (node (lf 8657707057) (lf 120958090969136) (lf 8657707057) (lf 8657707057)) (lf 83572212072472))) (node (node (node (lf 1188972293469052932) (lf 136350046027806) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8781505959783715618958) (lf 1112511163147206668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14967087323) (lf 7231844330904412749838) (lf 14967087323) (lf 14967087323)) (lf 141304224653533)) (node (node (lf 14429642899) (lf 138553498501216) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 1112519962461585468) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 7231916395095520575514) (lf 70925010313297) (lf 70925010313297)) (lf 3178761)) (node (node (lf 8191210140627843104910) (lf 1117019159478976540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 107761266884616) (lf 12953575599) (lf 12953575599)) (node (lf 8389501035) (lf 9445723845626832846880) (lf 8389501035) (lf 8389501035)) (lf 3211609)) (node (node (lf 15503515811) (lf 1008916280579457088) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 8781370831999322030092) (lf 876635) (lf 876635)) (node (lf 1859763) (lf 14898937936) (lf 1859763) (lf 1859763)) (lf 864777999202385950)))) (node (node (node (node (lf 1138823) (lf 1008911878976176192) (lf 1138823) (lf 1138823)) (node (lf 792726454291169416) (lf 9372062998708729348180) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731087) (lf 6936768482219049484300) (lf 7449731087) (lf 7449731087)) (node (lf 974935) (lf 990888681219424304) (lf 974935) (lf 974935))) (node (node (lf 24740957888517) (lf 123156845821996) (lf 24740957888517) (lf 24740957888517)) (node (lf 434227) (lf 990890334647713818) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 130851414065166) (lf 123709890978005) (lf 123709890978005)) (lf 141304358887615)) (node (node (lf 102815008776339) (lf 9150593950447406153752) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738222026805) (lf 1112519965682810988) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504007331) (lf 8781641055673546145818) (lf 15504007331) (lf 15504007331)) (lf 3522845)) (node (node (lf 123708011454623) (lf 9371900844932887904296) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691421857) (lf 8191345235418162102280) (lf 106115691421857) (lf 106115691421857)) (node (lf 8523735143) (lf 8707655926492527198244) (lf 8523735143) (lf 8523735143)) (lf 3219847))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 806241099449761800) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832804037) (lf 9445615748240659480588) (lf 14832804037) (lf 14832804037)) (node (lf 16980599019) (lf 1071964470836330564) (lf 16980599019) (lf 16980599019))) (node (node (lf 95667109314694) (lf 125356808634426) (lf 95667109314694) (lf 95667109314694)) (node (lf 12685058213) (lf 1112518861339328548) (lf 12685058213) (lf 12685058213)) (node (lf 105784551419033653416149022) (lf 1152999578523009038) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 10478164998020239958042) (lf 109962705862684) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 5903597689503081414664) (lf 33538661785629) (lf 33538661785629)) (node (lf 1062975421309026468) (lf 103364830920736) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3506485)) (node (node (lf 88255274414891845003001860) (lf 7896161321232462676012) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9445602264933595545776) (lf 7231763265011608305676) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 909361) (lf 8191345250811324891172) (lf 909361) (lf 909361)) (lf 11678081070))) (node (node (node (lf 11208302727) (lf 16912449564) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567662002214) (lf 12013633548) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120885273) (lf 84671925010446) (lf 8120885273) (lf 8120885273)) (node (lf 114852675792889672658288700) (lf 8707863122861712195676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 98966248243332) (lf 17047289982) (lf 98966248243332) (lf 98966248243332)) (node (lf 2023615) (lf 1112492473865175088) (lf 2023615) (lf 2023615)) (node (lf 53332690051153) (lf 7231862351899992031258) (lf 53332690051153) (lf 53332690051153)) (lf 141304358772929)) (node (node (lf 122606352326799) (lf 136352864600092) (lf 122606352326799) (lf 122606352326799)) (node (lf 1135012671898681516) (lf 8117288043145546956808) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 991273) (lf 8191201133424225517600) (lf 991273) (lf 991273)) (lf 3293509)) (node (node (lf 125906229436549) (lf 9298167918430513791028) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839556) (lf 8707556834106585333772) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056437) (lf 140749300564016) (lf 2056437) (lf 2056437)) (lf 105562444922908))) (node (node (node (lf 110511187370117) (lf 95668786282536) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622125) (lf 1112477078420455438) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967070931) (lf 8781370833098833657870) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688377) (lf 1112510067393658948) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 8707655920994969059354) (lf 6510223393) (lf 6510223393)) (lf 3326217)) (node (node (lf 18144022470681) (lf 8264916051025648255006) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325087) (lf 129751499767816) (lf 12819325087) (lf 12819325087)) (node (lf 13429788191944845590572) (lf 8781713116566119088160) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244381)) (node (node (lf 8486285992611741450374) (lf 9298276011418640646208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 7231862344203410636812) (lf 1679499) (lf 1679499)) (node (lf 8121131093) (lf 122060555403356) (lf 8121131093) (lf 8121131093)) (lf 1144001176099864606)))) (node (node (node (node (lf 1335435) (lf 123158725222496) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 9298194964217533874272) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 8191147079233580695564) (lf 14295916691) (lf 14295916691)) (node (lf 2023639) (lf 8191345257408394657840) (lf 2023639) (lf 2023639))) (node (node (lf 9887652997285959254020) (lf 102266258800686) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1532083) (lf 12013797408) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 792711605111881742) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 140203773386943)) (node (node (lf 981886983751221386) (lf 1144001175226662940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064504365) (lf 5903588682303826657288) (lf 33539064504365) (lf 33539064504365)) (node (lf 7315693605) (lf 9445795899922336022554) (lf 7315693605) (lf 7315693605)) (lf 3211553)) (node (node (lf 1008911880453079192) (lf 9150620980841263448104) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 8707863076682223829000) (lf 141300197744801) (lf 141300197744801)) (node (lf 140203773452463) (lf 8707709969688055742500) (lf 140203773452463) (lf 140203773452463)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 11274616860) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 74772159815688) (lf 130304007577741) (lf 130304007577741)) (node (lf 1761367) (lf 1071933684510752780) (lf 1761367) (lf 1761367)) (node (lf 17114816731) (lf 9445732872617296904260) (lf 17114816731) (lf 17114816731))) (node (node (lf 1237139) (lf 13423345728) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759972) (lf 16577429564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025162911) (lf 8781713106670514438158) (lf 123710025162911) (lf 123710025162911)) (lf 70926889590881)) (node (node (lf 18144022421519) (lf 1116988373152940060) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187765) (lf 8707502788712033533960) (lf 106115557187765) (lf 106115557187765)) (node (lf 16040911075) (lf 122056528871456) (lf 16040911075) (lf 16040911075)) (lf 3359035)) (node (node (lf 125905424130211) (lf 9371909854331165917228) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602263833815416992) (lf 8707502790911056789516) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 893009) (lf 8707863092075386617892) (lf 893009) (lf 893009)) (lf 1638539))) (node (node (node (lf 1171591) (lf 95668115193886) (lf 1171591) (lf 1171591)) (node (lf 131404458762415) (lf 1112492471449255948) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967193) (lf 8191048001141289992206) (lf 8120967193) (lf 8120967193)) (node (lf 141304224768221) (lf 9445804944504986124382) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 116560313335940) (lf 138552693194836) (lf 116560313335940) (lf 116560313335940)) (node (lf 9076653869361316282518) (lf 1153019922709741616) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8657838175) (lf 8707601877799440515098) (lf 8657838175) (lf 8657838175)) (lf 141303956119745)) (node (node (lf 105014032031887) (lf 1008923970718318620) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 90169080578056) (lf 8523358271) (lf 8523358271)) (node (lf 8255283307) (lf 8117450185926272122912) (lf 8255283307) (lf 8255283307)) (lf 3244363)) (node (node (lf 8412526037914533249156) (lf 1135017069743407162) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15436792008) (lf 87970325725196) (lf 15436792008) (lf 15436792008)) (node (lf 2056439) (lf 122058407919676) (lf 2056439) (lf 2056439)) (lf 123154631229468))) (node (node (node (lf 900803497552822404) (lf 123156577386536) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416605737) (lf 882803942785318926) (lf 35737416605737) (lf 35737416605737)) (node (lf 16846119067) (lf 7231862345302922264590) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 10268893321) (lf 139654620758136) (lf 10268893321) (lf 10268893321)) (node (lf 9150449853405299277976) (lf 120958292295760) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 8707709964190497603610) (lf 123710025212065) (lf 123710025212065)) (lf 3260685)) (node (node (lf 53330676293663) (lf 9150548917749667250206) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 8117360100739585015816) (lf 17114325151) (lf 17114325151)) (node (lf 139104127590573) (lf 103365099356196) (lf 139104127590573) (lf 139104127590573)) (lf 3211615)) (node (node (lf 3288670245) (lf 1135030264822464608) (lf 3288670245) (lf 3288670245)) (node (lf 128657491853450) (lf 8707601870102859120652) (lf 128657491853450) (lf 128657491853450)) (node (lf 16980582645) (lf 130856782774366) (lf 16980582645) (lf 16980582645)) (lf 1008898684836642856))))))
set_option maxRecDepth 524288 in
private def p30995 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eec0878ce28f0f004400e87868f571f2c1fd83f70f8a12943d684891b9d1e1e19f80d68de71e44379474b84d61faa316c6190c591b6636c87d5064e1f4a36cc329067a20121b5c16f0f76024c0cb87ad0f5e0ca40878cec8607099c0f985a0830334d4072c36b01ca05d418186d9030203940ba86d1030a1fb2181c303030306043e5836b01ca05d436e86d98e961eba1b5c0e5030205d4008801d1e2e1eb40bd836b0f961f1427e849d07760d2406f418587f6133478984c882f31e5c3c340e5830a06043e58e7b02f2024c0ba809102d612fc3f480e51dd2375c36c87c90f861eaa774c6ab1dea3bf273dc0e502f205d4049809101ce05a40c087cb05ae05ac73d8dd709fa0dac3d64e7b8d5639ec77e40e582ea039477481789cf70bf473d4f13812602441b88f0d81e605a2072c0e50f791fb60ba8093012205ac78c418183021924181c3fb07ee1eb4252836a830b1f143de81850f59060618181810f790c0e1fd830302ea1fb41de837305ae375c32483f70f5a0dac25384390c521f2435687cc8fdb0c0c6eb82f705ea1fb478b87c90f561ab43e684bd0f87115c3e147ed8fda1eba181c18106061ef21b5c093011e3c7c5e58341826233ca181c6df0dae1aac3f687af0f9a1f2478a861506d618bc2fa868f0f421e943d1879d0f321d041a0816f0f5a1eec1948299021e0c0a1a0c3150cae19542b987b506821eb43dd81270fe30a6418147ed830205d4049809102d612fc3f687c30f7a0dc436f81690f92039c22b87aa8fdb05d40c0874b0f791fa604980910fcf0b2416281688e97024c0488f0c830305d40c08dd70d661d2c77487cc8e973c6c3d746d386b21aac04787390da61fb43f98631063a0ba42fa838f0e961d343cf86550aae15442b685730fce1fc43f481cb04990d661ad835f0fda1ce43fb41818d563c6c78981750f5e3ba41ac87ab03021eb21acc7cd0c5e18540498175012205ac255808f01ce05a41ac83770f761a3c14c831d0f5a1e943ce874106063c7e091812718393c763d187a09e370e0c09c81789e273c4c27e86c31bad3c4e7898f198f5e3c5e04980911e2a33d409d8ca29e2b024c048813d02823162789c17501260244774816b09fa375c35987cc8c4f186417d86269e2311b40a181109e1f3c0c04d47518f2e1d42786c371077a0b240b44f0b9cda1be2784c3c11e0b00bc78280989e0f0f0404d8f05878e3c0e38187450eb1061e3a5874d0f3d03960ba8093003e004400b80911e0605ac263837f02d203943e281870f553c0e3d7817f0f891cd63c987348e7f1e8c39f4f0186f6099a0bcc7ad02f21eba77fc0930122023c5f58bc502862eb25a1c3451d8d1ede0958b4284ef09dc3db4efd8f7a1f2435b87cc8fcb1f8435a87e49df7181c179829d0692073415f4ef98c320bec73d4ef78c32189a77ac6191cf520be41786b910513bce0f382669de30c646e44ee786fa168a40cc8190d921b1c40b482b8d8e20aa39cc3791dcd1bb6376873885530a5c1544eef8c3618d4350417982f21ef2776c093012205ac0478bc517aa2eac0a087ae9dd71f2c36087bc9dd3024c04884c102d53b9e049829f0c820c4a772cbdf181a049c5e44ed98c0e1a02415c6b5105505be049829f1db105ae0b582d502dd3b8e37d8ee18f2e1c7a76fc60b0d013b7630586350d013b6e28785329db30db41854ed78c32181417886269dab19043524ed38bd60b7a768c6350be5206640c86cd10513b3e07b82de9d9b0a7c30d86410be53b2e14e82be9afb35f46e98231180920b6416882f0d662062180c2331b9109b614c830084d709ac169826c9d9306a40fb468788ea046a341c6870bae1a0a763c29f0c760c42762c61f01d6106c2254ec18c3218044884913853e0c2a400c6191d811ffe30486848ffb1ffc40084590ff914f630c89128a6f18740f785170a850efe29b85d90a790eee1df82c507753b0e33786e9093e3b0617d86030c553afe16282d304313af621b84a09d7718342994eb98dae0dcc3524eb785f2086a754c08f1d513ad6085815905bd3ace1d7839d05bd3ac60478245081600f405247898f121d4e3c887529d5f0bcc10d8ead85a60eda755c4091d5300ec0514ea785ee18b2732c03f1cc93a8e30c8ea29d4b023c01f840501493a8e17d862c9d430bcc17c81a2922f175c2f4843c922b08dc052421d81d6042a10bc217058e0872488c2fb0c55039607380e509960fec011490f921e244448a844d122d3a7e17e862c92270bf4315490f921a244c227890e921b114c22c890c9d3b024405b4e9b83e6143c2a14e998c021892398c6fb0f2e1cc274bc091016a02dc040807f01e60dec17c8e689d2b0f0428e802b07911bae04d86fd0dd61d4c1e44e9385d60ee2748c6ff1d1f1e343bc4e8d8782148c01883c89d1707bc0f685a29d1300a4100806a9d0f15841ff4e858206035a741c7570e5b1e043964e8188ee17ca73fc255015d39f623d83fe8e5700b4395809b8112026a73dc5ff0c5102be04580ae9cf300c40ff8521036939de17c82148e531ca43cb86f09ceb08340404e6b86fe18d47354e738df239c63ca87049cdf040416f4e6d8f2a1c3a395c1b50dfa1e443954e6b8c36130436786a49cd318740f582de9ccf06fc0e780229ccb10141e9499f8a8a154c4cf4e6383d6150a730c0eb089507260dd81c90045) (ReplayFast.packedGroup 6 0x1d763af83f08eb71d741f8473b8eb60fc2160c73b05813ece049809102d53ec605183f302353b5601c83d287270da41c946a588461a9275cc61b1d711a1e04986869d3f186474f4e998c323a62753c6191d4d244630c89109d37187474d411d8126047208cc0930231047e049811e8243024c09040bb812202ea350c61b0d410c4e14f831286230a7c18846a98c361aa2351c61b0d45046e049811a814f023c05340a1811e0282315c6190c55189630c86248d4f186c3534e638c3a398a2a1c61d0a8506be15081ae816b024405a40a5811e0292051c08f0145398630f8e608897187c22545e58bca3b527d7c429094107de2a081f69f5b0b7c08282b101ad3eae3a886f09f53011420084350a620f5a7b6c4731ed93c960488f249d9309647644fa784b20b7a7d2c50307663e8e08181a49f27040c7c94fa1875a3e5a7cfc04103b91bae01782310a461baa7cec08b0de21c1c03480ad1f3703e409c819c9f2f01547cb4f998736097c1494f9780ae0b7a7c9cf9301b13e56047840901453e4e00c807c9f23023c204803301451bde3a286f693fb188c4fe4087846235fa042c085001e021a303c6070cfd3e3e329849083c703ec276819083b7078c00a81da816f024402e8263016d3e3617680d69f17056c16f4f6d88e217ca7b5c02f0dd5332e665812f1ed9332e5f3812919951cf6160874d0e793d063728f410dcd1c463cb87108e473dac3914f819f0204b40998cca9f0335840928d089dc3008406e4c2983221dd6770877497c7024423d81611f012f367c48be3179a049c6144f899f12048c0988cfc9f1335540958cc69f0f1bc437dc7970df53e161c68de29e3f08ac6f0478d81263c7a3bcc7790f1a1d527c1c45b09253e0608d80190169344e6898c43025a2f52689c129026a344a792c14b1e4918fe31f830a9a8b009c6a24f7f80a63df601a807c861f0a7c1bb830e9ef71bec3cb86f1199b03ec0344bd3999a04bc092813317a533366668135025a2f12666cbe9025233327bcc4f309213c361bd8f0c9eef0ac40ec4f75883617ca3c7c20f020e01f22e9c78f0ba53dce01d80c101bd3dc600d81dc9edf006c0ec47198f0a1c627b6c12517a13dae3c686f49ed300bc28e86ea9ecf13b42474f6581f601b27b1c13d09c23d8607d818a80df123c797876480db01bc000806c9ebf10b47844f5d886a10bc7a74f5b886e127a7acc04307ad1c3e38787950e9d3d5e3a8871e861b0a7c1864f558e1e1e5438e4f5385fa0b7a703c46f1c0d3aae0478eaa8e4f1d143934f5187fe3d3e2b485670be502e604880b89e9b0e1c0c64f4b83be3d2615882de9e8f03e406c482d8a0220b27a2c69f09993d0e34a85a49e8317fc3424f3f89fe3af62008ebc9e7b18ec1864f3b85ea0ed279cc43701b13cde08382de8e071d143814f3582060362799c0531d393cc63c687229e5f1e5c3ba4f2d88de1332795c46f0d2a13f42664f298c1219fa790c08f1e413c9e0498f2581821a1a791c0911e43014c05a4f1f818211ec08d4f1b881202440514f19804e026a78bc61f0c36134278ac3f31dd7187c30d84c89dab0b3c2f785429a8b026437c86fb0f2a1e5c38786f1022200140354aa1804e01aa416c6950999207601c80829037198433685f2902701641f483e2901b180c29e81a48fef099c2d447f5873e0ec416f47f387ee1fbe15182a100451fa627484f71ad11e062748c428e671e0439947a38d2a1b823d0c76b0ef610641f6848e8f171e2c3d084dd09d239623d0c78b1c921354727478b89be13d42758e428f0f010c200843707a11d2e0a8815505bd1ce63c0878a8d4b03bc22543438c360de476a430b8c361a9215fc29f06860afc185804103821b4e06080228c530bec10d43938c5e1854357859b0d190d660c080e507f60fdc0478011003a1e1c6a28359055e0d4406b8739020a0bf460b87e90d6e12946eb87f30f5d0d663c38315030203940488aa10c521aac40987ef0fea0d641c987470f461e8440686d30fee1854317868d0b22166c3a5480d83022a840728d4507f60fdc047880c902718a45508d45030203941fd83f7011e1fcc406c4a50342305a3f9c0e5011e02443f98c6b182e050c27e8d4c8fe7024428085030fe604ac65081431c3d1fce04780911766050c60f4629954235140c08dd70c521fcc08786b70e72203440a86c110251ade41686b710361ab440e46298f0e004400e86190c520aec30180de8d6f1adc36088309dd301a4382c7050f2a1bba550caa11dd2023c6024ee99a8a04ac6e74c1797c204ac6a54aa1830203941fd83f7094a129c21c8ee909fe13f42608aa1182e375a774c3f707f6129c21c84a50302024c048816b0a06375c774817305ae0dfc60b4ee99bae060416e86291c1139ee16482c502e5382677587c88fe71fbc3fa86c10fe5381e27f84a49a8b024c6714ced8092326e04d86fb0f2e1bc40344c178c523bf256bc3c1005e10641e388058ea21d923c3c0930f0e338a3f6c02f0fd7026c3e1c4190f571c0c3a2876a8f0f0394047878717c204a46a2478787ee0fec0478787094e12940c08011003a024427f85031bae1eac64d8ad71c12050c21c8eeb0f5e1f240ca862905e2035a3d5c08f025230123c3c787025a04ac60b4787983a04a4703436b86e60eda0c0c1810f961eac0cc819706d61ebc3d680930f0e)) (q (ReplayFast.packedGroup 6 0x39c47dc5139827602b289bc4f1083144d637b876aa26719bc24f50b18a5e42c2898c745024144be3d58098a25b1eac04d512b82ae1332894c50f07c5449e27e84a4a24b11ec0b84fd980563f62891c5610b4943de30790f6a24302fc16f511f87921d5c3ac872d0dee06d488ec00700d5446e0028ccca2330c3432183fea22f10b487747298e5206d288ac031221d444e74181b4a22300ac887c42d221b3d9c3bc83c6a21707e414751098dee01aa883c1650169441623c847721bd440e28981ed035d44060188523079543fe2358f66a1fb245c1864f4780560f1c03484291e8d43ee7b387730eee39b43a9811100060f1a87ccf2f1ecd43de0e98ecaa14b03ec85250f58a1e07bc0e181aea1e73c841bd8f32a1e312dc21f83e0a11b047c846811aa1df43bc1e3479380b20f8c3c983e09cff105c73f50ef8ef2405a876c2d904d143168628686a1d7129425086090c6e17ca1bcc64106f21a8a874c1391f71439e1bb811ea1cb058479050e3847e0292870c47f08fa437e292852b0be5437680b90990e1a1dea86dc13b1f71429602490a49ecf10b47b350d983de145c0d750d787d21e1a869c0531f4e245486950d58a361caa869c1071efd4346209873a9f4f02d47d38e9ca19f417c04f426384c6099416f50cd88624172865c451031543260b2816705bd3e9e1bd8fa6a02f136c80b50c78182047a862c15f21870ffc08f86430619430637886fb1f8142fe06190bd888a109a85dc1c5004542e605e8f46a16f02f408850b5827a11b408850b380b6017416f508b8806422a7c5c15f1f1542c611c81daa15f41741ff4f5588d604ec0888f55031542b60248f7aa157143447750a9820e3e5a853c01b03bd42960a084e121474264385c18b1e621c2a850c6ef1ce2426284fc03700fd427607f82dea137018c16f5099882a0504056509786ee0c3284ac0ad1ce60262849c4070cea10e425350918ac239f60498e7ca11f129c08f908d86ee1d12824d0490be5422e2979032a1130fa4021843701b2037c073908785de042a842c0fb1f91420e017851d2103417c04c507f89b2123283ec033014541ee2058ea8a0f3102c11f80a6a0ef088c04d5075882a050c05850738126030406b9071837a008a837c0d70c220362187c63b061d41b60ab8f22a0d702dc3a58f22a0d3140c2525067805e419611190638a42418604d905f9e060f2282ec56520b7158c2f9505981ae03643088ecaa0af162c1ff864908ce124a82ac1031f8d414e324848ca01f00e42978239041a077400d900ea0a33db42f9856507fd413e20183fea09b150c2f6844aa09707e40355031882a40c2824c0c3084d411e10b887c81c300840ee40db81c2004c06d50459e323e1c5505043800e1caa820c027040240447d58aa0a07f100c292852b079e3db4253857907fd40f623e85f2a077101c2c290398cea3db41ff503782963f0a81ac04103ba008406c50338ac208e42c45031828602b2817c52f1f7d401e01c9006a05b245403e502b880e40a63378584a04f100c1f4852f1da9409601c8103200d3e6611c8f98a04708fc7525021808a14bc1eb46a986f21904354501f8a1e150a80ec0b500b60b7a80dc41b08953f9620b8fe4a033146c2c44fb78ac21622089c46b02253e6601b820d051e3e6414a825b1cde3eda80bc469091d39be0848e6ea02b112407b4ff988d23fe2809c7030131404629083c8a01f040c03e500d8c121a02805c02b0ea63f62804c03d046e0282803c3e900b201fa802c6950991400e16f900181da03c40114fff9ce202b27fec6490aed3fee00c807e9ff313542474ff787a23fd630685349fe701640114ff187f220b27f7cec507c13fb67d583c89fd70bbc7654fe99f2e01f27f3c405007e028a7f2c0491cfd3f8e282819c9fc3006400d8f970562077c1e780dc9fbf0ecc0d14fdd8aa601aa7edc25d06193f6621683c69faf06a40114fd5886617ca3d4c3b305251d0e3a187a89fa70fbc24845318a5214c42f94fd188f620b27e7c6950dc93f3608089149f5b01047d64fcb807201641f480808f4f39b42358fcb02210b0616087a69f97003439d4fc7806e3f1a7e4c04900d13f1e106807c9f8b040c0d14fc38182046a7d0c39b1f413f0601380989efb040c7be4fbf8802010c21b83d69f7b098474e4fbb805e0f1a7dcc04901593ede7d0807c9f6b08ac78c4f6981fa041416f4f5f84c202e279ec049015d3c4606080d89e1311c423985290be53c162668ec38c820de4186468f82861a3c75ac00501593a5e01080d6922b082410882de921b017c05a479d80921be473880ae8f37100476a4797880e3b0a3cac0e71d691e4e0298e968f230224782478581123d7a3bec3c11ed11d360448f088dd70f04375468f811a3c42346c08f1229117e22f890c878f0f041e343cb87820f2a1e2c3c107890f261e083c88887185c22146158c2a1a3a153c6150d1904560468114822702340894111811a0442058c08b01610a5e14b82a685570a5c15540ab811602aa059c08b016502b604580ac8133022404c409d8112027204fc089013d1d1614f8f3c8e871d343a1471b8e9a1c6a38bc74d0e2d0b063c982c08e271d14389470d8e8a1c323adc7970eb51c563c287148ba71e742e947718f3a1e6a3a0c79d0e811d863c887708e771e5439d475f8f2a1df21f8c76107e1) (ReplayFast.packedGroup 6 0x8340ee528781264a1a1bec37d0d4d4a5e1ba8312a52b0dd42d25293803e004476b8ea303bd43060a9815920593ffe2088fff1f813c4e049809102d60fec78986dd0da2132279cc673094920be008801d1e7120ae415882e8c0b009c02490c100d50bc630282f0a5174a2c08842f185e218aa948c2f10c0a3b2a1a5c34b094d4a3e1fe83f70472162a946c30b0b414a2e1f680aca51319c42c540678de6019a943c37512254a1633d858a8f8b1d4c3ae46d58f8a008a1b5c2f70daa0daa7d8c14b1f62006405a52838c4623b2940c6030a7949fe34c81590999496e92d84b68f071c343c1527d85f20b7a93dc131013949e601980a0a4ef04d404e5077805a41da33cc6790be549d60918098a4e711dc2644d4581123512938c05f004547ae20a91eaa4df3d3c8b5526b807a49aa936c15f0182430a935c241014949a63798f64a4cf151c442413f84c245ca027c04f027e02b28a9d15300d149960608fc308fa1a1c931d06f087a0362930c00f01413dc60078f70a4bf006c29b83e2a4bb01641f1525b8f061c3405652598756069292bc3a70349495611d80a0a4a704ec0c6871f0e3a1c4473880b101560fb40028110a4a303140a4811aa49f0adc0ec524d87560d5a925c20703520762924c0bf01fe0372923ce91013949161068294a48714b429385f2a2cf0fcc8b3524180720f5291fc4f701f6455291ec40b048e029a91dc46b024e044291cc13309b611a47c75237825e027a91ac02b078d48ce27a8418a1e311a43af8e7109b642640a0804721e148c60249040a45f07f4035522d8456026a0c8c38d032148ae7b6849e8ef30f1c3bc848ca45303cc225522782962432912c4912027404c3bd522382561e12910c1571219487e3bb921d8ea60f12785cf0b0131486e3388586a26711bc27e9132a433243425f88cca36b46d404e5217804e455284dc0612135485620283d0a4271a3c37c521181ce132a907c1290d1d483601f83d6a417008400a80dc9dc3010477081e0832313e40c85209861a047a896c419043e44b23b4c7690831481e0af830ca40b103420c51d9809210447dc870523b1480e09190e2a403017c1f051ff85ea0ee28fec2d5058a042a8fdc8551096113c4265155809210448aa8068a14f003c8534c9b8092009c64d51f988020f5a84bc11f212e046a8fbc4f7083147d602080dd0042077a8f9c4e5083147c618c88a6a3df134c8f6c411083147ae0a18fb8a3d307e403651e7845a027a069c4090149033606980cd0045477e2988935808a0f5a499c331066e0c944e549319266281c49883171269281e499831b064226a24c8c23323bd263e50389910a96263a8f2c23922dd26d6024915300d526ce4d98551136926b620689a789ba1062499c933134e0cb44d651e3844e0c046e94e83853e0a7474151e19b2e30828efc22d1b1126be8ef89b113560c5c4d751dfa3be26b419189a8a3bf0c7419789a6a3bb10dc02180dea3b7201420c51d9805601a28ebc02f0135475620880ae9dd3012477480aea3a7155c44051d18ce6128a741c3ab0ce60d42347ce6d1ce2105434741b99d0606e2840c02f2101473e07780229c1714fc1f34d8d846608c46c64d97a39e382c1168d96a39f089c1118d9ea39b08845ff4453912e22542298898a39703b401151c98cd6183425151c7809202aa3b8c62f22e2195c3b887a4a38b104405851c3a0ce31628e0ce33028632b2376c6ed0f3d46fe39f8798940f155c2a68a069e0f00bc7834a1987f2283e30e861b0b41282e024806a941304a404e490f80c20f8a22fc04101ad1156487845f141211542288a0e9413282c22d8a1888bf117422f84571411448602080db01b20a7489051bda37a154c2ab8a04a37b26442a8898c9fff01247ff86f8a3771d9489b51b99d6a04428dbc12b08d604428dace91091d43e687c8764a36710b424651b188d210343ad51af88d6049c7b351ad8f56438a254c6fd0df61d4c3b283c7083210a426984a389460fcc25451ab86f609a28d4c4e90831463637d8e71231a02628d3c02f22ad469674784948b1f00cc2c7468b8d1612e28d1c23b014d468617c8218a33f0e9c148519d80720fa43c9519b9cde40b2249c7790925466608283ad0349465e1e38779091d46563458966a32703040a68149231e3e5c8165191820600d41cd83a7075a41647cb80bf2059463e08382af01ad463600080aca31713a42168419100a0f1a8c4c12b21c700bc04c458f8816438a2c3c58707ea163a8c3c1f30a85461623d811c9d7312f475c85e91cc107b601187ef03da0b7a8c1c6370c720ffa8c0c369054d45fe007801b03c145f61328155017145ee20083fea2f3102425051778dce1b942ff89109ed70f047b551758c661fc28b9c05f1d3945c631782a6a2df15842c5516d8c6a0c2a8b5c46f07fd45a60008098a25f04c489791368d1b00f434650e7a1ce3f0a8b3c3f90b1145961fc84a0a2c713f48025161a27a10628afc5631fab10ec7ea515d89ee4554666515ba2b21eac89b5159804e455e0988098a2ab44d420c51539ffe1bba1f8c3f11d1e12328a8c14f1f85416e2c785890c6e416a8a7c157016945360ab81a0a29719bc28184a507f216128a4c5ed0ad5451e3b28418a28b15942b18435085e17ca8a1c3b3052945067ff8762a27f104489d8418a27b1c343b5513b8ec6))) (q (q (ReplayFast.packedGroup 6 0x201499853c99e4e2f5a9e3c20f040e0b7a9e2d1f3183d4ee69d9878f27714f0e07382dea7830ac422f53bf81fe02fc07b53bd827a3d229ddc5bf0b9a374a87dc42d08d6049c87d53b9a67205b29d9c03700a605949d9478f806e014c3c78f8a9eef00dc1078f76a76f00840ec53b5856e036a9d9c78f05bd3d260928f4c82cf059c132c2650171057e0488f270182037c0ad815f1e914ec63528022a5ab11ac9d8434b9ee6102423a80a706964b529d8c127091d1a1e07380c50d0d0e361c684e703194ebe120924ea75b1ce42bb53ab827a11b425b53a98182117a9d3c475023947a604691e8a74b43ac1ff51ab921a46ac8b953a388ea431a9d0c38b03194e7e0488053006e1fba85dc1d72175038600980e0a73b0a7415081e0a097082c15881da9f13011c8258f7097a702545e98f8891e723cc2a588f4a73708b46c1510780b6441a9ccc46b025612429cbc61b0c3e055c2685395856e4e4e1d38356a7230fcc1fc858a9f4f01747d3538f80be24340a88fa6a71b187430f805f07cd35b66ad81351ad94e2e20d843ca713027c78183c682ab09740aa80baa70f135c2778ba2a667040c7bf52bd84c24d548be85610b4a4ccc14885eb07660c2a8e5c23d2649434e6bd84e31ae535d626b84ef1ae917962f2917304ba09644868053012200d499c8f7f0fde041c86993470f2718741f345e5a2e6097448692bd00a608443c9807907c60f842f280f31cd11e4e108917304ba096448692bd00a602443f78793268e0f9c30e8537239541462039050a70b04c480b5383880e16141fc849ea70309849bfc5611e854c7698e91f2a6fb10348f4c46d0e753b8615b8ee103b603e48f4537b84164d42685c46b08d2342a6fbc4f109ca37da9bcc29d053e0d529bbc2a3053e047a9bac0ed01ce117a661cd2d0256330a9b9c04103b607840fc802108be037c07c842900da3eac91a537189ca13ec72c536f816a056c7d3536d885a3c1a9b5c16101694da6107807ca6cf1bfc74792e4a4db11d493653658182010415b80dea07b11fc81e536382c23c9a9b0c40d23154d7e1f9935d87f21632936c09124da3c9a9adc14d256a3eb29acc62308c94d5e1f583e2a6ab055c05c53538036493a9a8c2ad03b54d3e3078ecaa69b175c2f38538a03b1d2c80e534b9cc60f9a999c2610ac24ccc7de85a5051e0a4405c80f106fe0bcc734534987ce4d1e30f80f305bd4d1616f81a9249d4d0e338916ca6833da40cd533f851e0a441798218a67b048c840533b880e19ec70351cb80a6024448a807923954ce607f8f7ea66f04c4840511387920a6e40292de81df03bc14d50898062444a839c04120e53d560938f549aaf42243c347a7811a1e9a503ceef1aad061e3608186926724cc503514b880e452a99ac02b19994a4e74c9292a4ff140493f5237804e48da504c2331411478e18a91e29b1b08ac6c6430184560c028c7c035231d021e1198086a66709842d1533180624042997c029202140560309014a5eb102c97a5249806a4922925c03724954cb6301862aa657140c8e851a38812468a8bac36522e93f460a78fd0814f102405352a586924a9290ac03f24294836202920c8d4b187c35246018c02189a994c67b080e08f42c55327856e076a992c67b0b0d4c8e26984a4a64317cc15c81e0920323fc46386c112014a162039284a63f0e9c14a531d900a0f22369c0930da54c6e20884f515ad4c66337840709494c5e23a84a484df0dbc13753158eca4c4e27b91eca62319ec97c530f88d212da981c59b0971498e0209302822704ac089429b81d6111c9314299806a040c788411385360a640894ee79dce168294cc03725314c360a6839b03414c2e2878e62a61311bc27f84a0a60f00bc982c4112315493e020924ea6070adc95a8f6908bd3ebe7d78fbaa603101434652ff89e2123a97ec3e91da94bee23990dea5f311d42534fcd860a053408c405780ae01fc7e6808080af015c02a8e6f122a021297bc14f08f6046a97ac24701494bce0df80cca5e314848404e75806e39d2977c76525d54bb61248fb69f2700d47c952eb882246a2974c02f23154b9e20791f6a37710448dd52e5885a3fe2739ce7323d53e760248f9ca5c7101c25052e18196008a805d00b0df94b7e20684d708314b762148f06a3e710348f94f49a56a3d2296dc04921314b660238ccca5af04c43c25269a4d21bf2850c04921423332862c01321894b56204908f818211d48478fc2a5a700ac8c552d187da1062967c83908ae238a966c6030c494b2e21784971ea1442e129910a9fb711fc05c8fdb256d454623d9150a593100c7ac52c78de61d9c8d44769891e10347478768a58b1054878502188064082961c03907d20f4289dc411227644da889d1130791496e0a0841509b611a492d52c1882244da95fc415015944268848758a1a311a486852bd80a63ef295dc51b1f7d428e0a090a2a5730d94319826d0e860a9a95bc0c102314ad60318fd6a56714e420185349aaf1a9c1a1837306a5331e66381431aad195e3188656a563024c0478bcd97a62f32957c3fb030a064c266430387fa0244181826aa55b03cc0b952ab856e0782954c285254f1b246eb439186ea099a0c3c2e90bea0c743188391030e1952952c2eb2547182c76552a18db60bdc77a529f812231a294ec2311b054a6e00f80112533) (ReplayFast.packedGroup 6 0x5f48f64ebb80820adca14924f004206ac75d80dea887146c9b9544189fa3f3aa1fcee3013150f61d4828c82ef10443b287630ece1bec73886f31f823ee40bb8fc8a87747a469d543789ee1fb2a0ec4f716b947a6a0e813f23d250daa1cc135025234228f4d1e9283950de2df8df2a3d3156c01783c1244224340a5851d07921d3c2da91e8a6f708d49bd46f58a461bd26c5c5af1b1550d620a873aa84f426c22483e6a83b1df4119941d284316fc6ed4fa19f423f1aa0ed41d043e509c01783a7056e14741e4874f0eb239c437b85bf28422dc40208103041a3dbc7e3541da83a16f464c542180923f2455080f903f250840cd51538092454aa19c61b0b4d50c6234848ca85f0abc16f40158042005406f542d81823eb29adc47524a2010404984751f8603049ad50618a36418273ac0591ce950ae30c861b0dcd508e0819422a85308d4993541da83a509e3be9425846216fc6c15193806a040c5628ac32326339aa0ed41d076600bc922821f046a16fc6ed851d07921d64381809f026a3e8c2818deca84701647e3541d8b7e507428e802f07921d6437b874f1ce20ecc3be821f284614045b8802f009201ac0fc828d04a602bc20a8deea8472dc428e802f07921d6437b874f1ce20124034806b01f207e40cf9421a38e0a32a0fc7a70df150762df8c90a83708d49ca5419865e222aa0bd03d024150562d78b78a8270b1c1385411a49e0adc9fa540f885a37b28e3c13904a6471aa06c139033d50262d78c969f5f1d447d7438d824604f41c64f798c963de29d4c2b7275102360468dd30b7e02346e653e584561df29f0c5cd1a75432e22690ca811b02349f0822b27ca3daaa01c12303154f9628e93e18b9a37c29efc3f9084e3d3a9ecc0530f1241aa9e8c40d09ba1fb29ddc129024635628f4cdef23d2339a8d5c3ab033d422605f93d09e17048c7859088a16b06ac0115089824642d27d8c2eb05bd3c6e29090889853103472e4ad984463622076d17303e646aa046c08d277603b49f28ce70cc3500c7d8408da7ca00ec046890c814710b4a07408da7c203b49dd81571852028c0b2808c814730a4076815727c24f9478d810d27760f0c0518ad915b6385c6c88e1908d610b474684d50eaa3a3c972848d025a1924a048dda814703b49dd93e527c230a478d81571bda10b4235810d0786028c050824b0cc21d547478ac5158637bca0484d520a519867468fd916c5028e9dd80ed27ca4f840ab8c29021a028c12580a08147014c78d83c3012249e4051821f0fe64ccc0fc8d8327be069c56280230b8a502435280c31bea19b43308e0b0be530a607693e127ca4eec9ec8ddb18522dc4a06842d08d604b4329940f89263f62a06cf1b1bd947a620991e8a817030c21e539f89fe11bc7a2408d878238646c88e1d08260234236855b273d50268be80b7203a3da415783a301b60d4448b8312a80f103c8c55235885248d2a02c1391219500e007814b0169500605a801901ae0bac0cd53ff8562036a9fec5bf1ba54fee30f861b099d4fce0e380daa75f1d9496f539f8f8a3a3288ec653025a1242614c103185142e61268356a0e31a941f34c2980a61e2401b807d271a2434103939f0e951e2601b810926d1063e1b783b681db03b49dd93e5031e373237ac3c907131e242bb418f831e34ea1a5c3891acd063e9d78b711be244746c1818f1bde41c46ed838701f630a46f6418f9bde41c46ed8387007600ac0c786f10dea1c443a88f31078e10a41a590b919cd3d5e02f93e8831f03ec6f790711bb60e1c01593f309c2339c793834b027210a40c78f57078d41c601590710eb21bdc07d820300d94fce09293f2a7f304e479353f78836398406b50b9827a049485c90b49853136c91c813318514fce09e80690312001438f8711216942e685c8188a75f34ec9d78be319cd4ebe5b88df1275e44746c153af96e20f0c75593f70eaa1d6479886f701f601b40fc93af1bb60e1c09281e31bd94ebe12082b727e64ebc0ed860d035614ca9fbcfd91bd94fd6010845ea23b00ac7468523044a07f43ac90890dee4472888c12708d644429f9c2b7007a036c06f80f9004201b40fc93aea0e30f241e3851b20e14fc61b986a682bf01040af53efa3e6387a937c66b24dd4fb621c8f50a7d717345b551a5a34a1d52321c64306214fa61f583e0a7cf15041f353d1818205b29dcc76527671d447ec53398eb21bdc7b2421d8d4a037c06c82ef043941c62149070a24f06ac28c50f388de449a872c69b0c8d41c601e82411e670adc790c0df0f1f00840f0470f885a2e62076d38d277637349dd93e127ca03b40b2c5b11be503b65618165016e3c8401980ed0e1e03047c580a1231e092a387d3d11e664ce2076cac321e602dc790803300a602443c793b901da41c49ba41659a76439487980b71e4200cc75581650272014c56193b305be041c03e81f91b06339c6f6822527be11ac093800b02221c3c74653c1820e4f029f2d3bb181543fe74790fea7c7000c736923aa7c34eec6f8510d885a11ac093910ca1db0b5487653df8a4642223c7cf21016e1e3c9e853dd818a008a9edc29d0542077a799cf3327a2079c1648214a7b3090405053d785460a7406e53d589e2387a9e9c00324754f46879816d1e411e3e01980530f1e1fcc75453cf806a03fc05f80d8a79b041c15780daa797)) (q (ReplayFast.packedGroup 6 0x1bcc7ee83c899db01046e24ab78a6e3e7a553c60d087a17b429c4183830642a4676802f01361bec3b28f070efa2a9c55b946d082247dca324ab7954e1df4017809b0dfa1d4c9989423232636e2553c77d005e026c37e875326623ad478384291c5a3aec3be802f01363c1c21486fd0ea64cc471683c90a362adc01a820d27b652145534d71871613e40c64aa7805e026c37d87650df239c45538d65082247b42e493d109a635e46b88f2b08de04e4a2694209d773944a298d769d6b16d46f84e2d89063e4c106919099ff4eec67f812f199d33b60c190a90efa33b45bb4d9f8e1e03826accec30e8a097c2d24d1fa24a047a55bc02f20c600bc6d894511a6126464c88de0956b17246f1483b882e454a387c20b040a0b7a0c1cab5107642a43be802f03061c3c04c86fb0eca2adc6f84aeb907e1524429470f8082087c106929d078652849dd8b871a3e2bac67f93a31e4e0ddc18685d70bce14cc82592991ee206a416f80ff1f8d060e55a90a903061c3a3c8c13b1d6a48ea387c77d16ee00bc04c86fd0de61df40248ccd1a81060e10f90a910762ad4387877d0f22060c5c3cb87025e04d46b54b879ab204c4716479196b604bc5c341838efa2ad49dd883b2152087c0c187909a3f04bc6a047919bb604bc6b24183809200bc2088183199e3c9c09c89b522a602b40fc80f9206a1c1a387c77d005e0f0468f8d9f210202643c8851b0dfa10a43798ee10e1d367e15b80410efa00bc6cf943b0de21d446e2c3c9078e146c2148f209b3f2d6c0988b989a3f0adc3be802f0786511c75d875903f2082c38186f7141602645ad8123169e3c9ca2493a8956b20eca1190a910762ad43be8df0956b00bc55a93050efa37e255ac3c307d621241e183eb0efa2ddc208821f156a1df401780491b3e146c1e4874f0ea650347388767076602b491981391bc63c9c0948d1e9b3f087c9b982f1174f234c2a888ce956b0f0ca508ab50efa00bca2387590dee50ec5c94ab58786528415b83a70efa00bc55a8ba7260a2e625d3d40d28852ad61e194a1272a19cc20883a70efa00bc55a851b07921d4ca06876724662e9a55ac2b726e63ccc5d38429263520ee41d877d28ce367a41dc77d215220ec55a8df126621d4c3b38ab78efa47b427b8d40956b1df4854883b005e0f046988ab501321e4437d84290eca36c43d591ed1b72134c27d91d11b892ad63be883b1a6242a485b8131024636e466f8db1156a3c9c9d18377156e03048c78f97012634c401a841109ee2b5c21493cf01be05c416f83450946008c25f81ef07cd42de85b923116ed42de5b38d311be2060e0c190810aa6181241dd0a9216e1df441d9467845a378241dc83b0efa00bc8c9d3051b6120ee8c98103006a1df40179191045a2bac574883b1c5946460818035156e2ad46dc883ba8d2464441d81a4a3271df46cf9231045a2e1a6cfc77d1322367a85bd0a90efa00bc1e083a7294600d4081819b0272519c8c990b721021e4429084290532337a8c9c02f0efa519c0959305074e040c8c9819aa8cf040c92b84d3020600d4a34883b1b723914472d467266120ee26983c3077e13fc2818ea310761d4c3b391ed1b62394c290862311e920ee1e393310852371406c86230d4a20ec22888e4a94742a43be8b770efa48c46c454a1841a3aeaa4fc3c90a36161a9cdd39b1bb55276646822d18f1526e5b6822d16bd52661468271858e09c2a4bc40727221292a06c0490e9e1d643a98e710dee1d9ca064feb9fd60362138c2c504e15256a078f06a70f4e1c5cb84e3173941262039093094e198c8245493806a4f3c06f82a305bd524616d8270a91f103ca1b548d82ba0b7aa45c23d243552261fc84a6a90f103c65e4fa182063e848c85485a8a637c2a41c77d16ed33b60178f190df61d947838ced08b647b46f854818eca47daa3fc64f092951f620a9152a8f7283ca2b54798182035a81ac751206951de0958cc4a8eb35ac0958ccea8e704ec91d5471a2ce42342c3546fa89e0262a36c42d1c8951ae0988df8a31319c437150b788d604ac1e091890f221be42148e6d216e0362a34c103006a016403e5467900a47b2a32d3051ad5060e208802f02ee060c20c54638eb21bdc666418382f6060c8a954618efa3782a21d443079150ee017943b03f2282aa06cfc9082247b405680f909a65032a2fd1671f85517633d84070b19442e0248a0b0822442c057545b8bc610f23dbc7b716ad42a63be8c948d17105c23681430d153d2e01a8081215202123becf4b0ef9508634a84c90b4a1114937c3fd07ea49ba7a5cf4b04665082a2cd29d051e0a541b78eb323fd515e16f944b052651561b985a4a06b0f241e3851b085240d2a25c25b2895514e01794518136513e37d93149e973d2c3be529d853a0a840ec4f4ba53a3d2ca12544d84a602c27a5c20d1e95512e12f82de8f574b043d591a6a8934dd4085544787920f1c28d84291e67010411a8f32a88b04bc0988b849e97087c2b683c31d75016e02093db0036016c7a54fb1853a3ec2a1dc02f28520adc927851b00420f2422f875901f21bdc7e44f7b9ef6026294ec5bf16e23a543ac86f70b7e15b41e190830efa087c1198ddb2876048c94e8ebb03f201b407c93a919cd3b8611a8ee09d93017c10285411d9149be93784a482fb026c37d87650df239c42088ced1f72) (ReplayFast.packedGroup 6 0x39c4057825314d241144538abc94d3104451a804914b23a24379876714c2408c14e82a323ba46a45344a618b9a2aea52ccaa9148b0b3c1618a85148a08e410d4a4f853e0a7411e8a7e948f0fa45234a4d8a96155c4414a4780861efc7f94a4585420a7429781de946729e40218a2f85420a8c0489270914f0b3c1618219004a08f41d3828c8bd70244a5e40258b9a0092254c02f0952026a090c3ed232d022645388af06462312012cabb01122a7c01281208adf023c2f5412194f21044090856f10c304ec09193130f631d948c687628adf04842b78a87150228ca0bec02702f915be5418a888243048404785eb0ade04843d88a87152e28cc7f38b11151d1ec675581218ade0a7c52781212746024c2088a6909e245845348411015a3ee40238001145e510c9828a608adf1044523856f14d21d6e5268763258115be16682d1021a05a42b745eb80663fca2b7ca6d011e04ec20885eb0bba0a8414f829d0546291401987b110c621840118047015a1c1c2b792550d0a2964572456f9e5e104404584f1024e11ac3ad856f0921291609d841100762ba452284f1024e11ac526871d0ee6062c24780f915f92ba609d84111f722ace7388763262529b609d803b0bd6177414f829d10c6218492a8ae90d0a29661918870948f3aac5234025953e022455d82cf059a0b0c1688b13004a296453c812314da2acc10f944f01392ace0918afb155200b4a374a6d824604ec7ff8a34949b39c47368790804b2c4c54f80890049048609c829f054629345278141024211ec5364a87859a0b4414f82a3023244949bb4a7f8ce20d3a53ac23915f5009614f802527462a22012ca75162a29e453f8025148a2a5c541c0932961009620892c102621d943b186fb1ce2026404e8001004a00b410f9099015a04e457c8a83150b0a8414e852f03c12a0e14f8a87230a2aca53fc411053e28bc5278a6914c2024c96094430ec6011c7389099015a29b409c918494eb2c5453a8a7f14d22a06013923e94ff104414f913b22b63de253aca7f14ea2a04526840322b6103c2068a8521222a0a7bcca4f027205048c28a6c962b0b3c16682c305a2296453c87ab158d2c4e83c8aba962313c40158a752582455401d876501f21d4491a93d695f30a7c15181390276050454794bb15f12c36015930495fb10a49eb4afb841a4dc2044ca9f01220a84151808900be2b2e0218022947b19ec9bc4089a98a530455d8ac1053e28f49d18091059a0b44523877d0112098405c816d08de2b3c54dc4071d0d022656894c31596103c04882a10546017c0118041053e4e8c0448a9b15eb048c27b94be811311bc20780890782024420383ff0ab2523c10f932315c32aa455ec22d1579291e16782cd05860b4452c4a3d8bca0b3c16682c305a20a7c51e8a6914da28bc53094492222294251ec5e5053e291c51e8af915ea5124278813122b22a3c37f846b1d1e123c21482c305a20a7408580da948f2b842f2829f15f6291c52294490262469c51990ff0dfd2bee96b829f161a2c44a248a9702463f0437d876515f64b9c5894afba702172458a4ae18b562b8457a877d14d12b862f285dd05860a7c27894cb147a2be45308afb22b2512409886ff151e3a3c23593991ef219243298afd15c20ea434a862b0dc5532e2f282cf059a0b0c168829f299651243be8a51222228baa65c77d14d9532632988eea98b024415082a300be00ec01154c1a98253127bdc0271e16048c0028f7aa98f10348ad54c5859a0b44255816d1219530655d85e5298228d2a61c5e514695306a598ac7081a456c206809105420a8c02f8023004a010c01d918b14c152fe3e18fc09fe70a841518ff2a9630164a5854bd80a6510aa5dc47b024125464a88323129152e602081e0a96f21144218317108d52d608580d6a96711d49bb54b1806a1fbaa57c0d905de037aa56c40720b619d42c353b180be02449d854ab840201b29d8d20124be4ec267dc12319f53ff628d8ffd093d52a621b8fbf080211bc85f917b094e144433354a781820c2408f438582660e128a4d14922f55016a02818aa293112c2f49148a94b406c25354a38a2a150aa50ce4909b6393aa42c02d225d520629b81dca8ef1e1c81f8fbe9d2f3a5c927546d80764952991c02b080e19eca4f874f0ea61cec3b3846726461062a34c23b1d49519e19f828ca8cb058405d5453847214bc2c353838cde4e0a770c4071dc151468c185f2a5f711c497d544d8cde161aa24c1612309431620480911f2a11d486243858ca61252160c3850581510e01c87eea6fb04a48f3400d88da04f4091808908263c2c04c800d0df21d7c9be85930971479e01691e68ad714442b585d70a6920de9a38836a7774eec04d543b8bd219faa10cdd9045a36029ddc6fb29014e562f08538a6e71d3c9984a5194a2293c16f4a5994b2295c16f5371806e4a7298dc40f081a31328c9c5c918a546462c585870ac614e20dcd3310a4206e2661c131198542de0989476a1530ecc81ac50303493dc60178751293d3cce9a792a30b0d3b4e237840709fa3b4a6e3c5b50b92371a770c67b262d3b4e33784a48cf312fc22546678cce19e275dc4f126e13ad62798e429323177c7694087810e2642716c2b70699371621880c301b133b615b8cec8f6f1edc09881231699216642386bb10b135e638387090ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x355a878c41521e14bbe0a0947ca59700bc0989116a0bf00ac82f8f18a4fb189474c85ff0b0903a602980b700fe020454380e924f9196e0e3865a9067215441992bf8aa22142955c1e5004521362898022906721544198557107d20ce42a87ad0a962124429850f07b20f6c42691fb08ae18341e7883325e614e231ec63d0d4104862168121231549c60958c58a2cb024474349f387ea45924ebc513035d1cde4eb831713e517b62f685e7090105e679781790e6d487e216921f09291bd601886f4a4d717b42ec843c852745dc149499d8a9a26724cdc5570a9615444cd4cc7998e31b292dc6a507ba008a91ac913061a030423f90c2a15f050c4da4f55a20a42ba391c1271eaa04ec001818b0e46421288cc47b1f86431c0b1926b223148be219843b20b51d6e208875aa28f13dc37d840f228d48260a98159278d479e1008604a3c7158482751bf8df64eba4e5c1271ec5270620192c2937f052c79149bb8086437c1e949b189ba44fa4d5c12313550036272802f001926ae34786f9240526a61b883b6883f107c20e811e866b282c3788751265d0cb61968335067a0cdc4e94335865a26c419d89a8865b0cc419a832d135525e631886550fe346fc3f8465b85da4a8a32cc6590ba2196a4bbc29d05da0b7a401c339064e272a3fdc803050209e43fd48038ff209ec401497592ea26ec4bb84b3138125d64df8975095a25e24dfc4af096226fa4e7c31906660cac4e751dd858e0b64085519da3e644f484c518d80720fa402c80828603478c1804ae9880e2ba2522c045148927e611189f89aeb13c46ba435ba71a4e3a0c3c35b030d41a627f90689fa7149c7e950e78182439a542c3651509293e1d48a4ea17f11dc85f51798bd646728b4c159273d458602a93bea267003c7ca46038c064e2a73dc0f31cf52c161228b048937126c96550c38126430a3cbd42b0f2d43ae1fc90ea80cf07f401390770e561bf400380669ecf04ec276842d08d63d9c8cb93e30ee5449606090e712913b8e77190e2a15b42b48ac5111880a08dc57c50f1a1e2496c37c9168a1ff10343b189a6a1bb11d402184371e4e3af40ca8f10a0d311bc8bc5053818211ec09c811a801310540458e710e76002484c4fff810a39d482c81c701ad3fee05b917d20393fd609c8143099a377a7f7c6fb25dd0e0634f839b07010c061808de08953087c2544fe19fde49023c8c7650f221d8a7ebc029245d3f4e0d58a978a7e2a5a7e7c66f27222ba2394c0290e52282a7bcc5ed0a693d762d08ee70c7d3cfe7f293b30e0d3a8674c92cd1eb13a169fc91529cf712fc80d4e7580263fea56cc22b15b13816081819a9b2f04d48f344b58d1212d26c6ccef1c22050c64e4b159b1a365a589c223045636e22eec5f10bba4f1a4fbc6b50d761abc4fb4b119cf63a822cec59d03e6528a57ed385026243743bd80010e06455a57dc47f294d2be697e83e900b244a45564aed8182355a574c66f20d12b9628d920c95c310a4829451180723b541e8860d0a2214d2547c56500b24b0c547841b07c1091e2378f3e81a7091c06947918e2239c43c84adf80b20f8c985808095ab009c37d8a7a95a305842664acf8a023f3a563cfd900560124a314a899eba2a22560c67122dd2af601992f4955b4bf47fa92c2955304ac7e04a21880e44ca4fac09d0e021bfc39c8e8f0e6f3f4c2bb4057806a015c0819055041a3f8238ac2a9026e1c5439b49f193e2089c1118d9a93e338141168d8e929303049e080930be2177401b8f97129203fc7eb82de9293030448b906f275210f420e92088be31754a2d45dd8be2177421e493382562a32498c931126625244a0831912852526195831f12911b364fa86cd13e21aec51049f9845a3722366c6b90d9a27e24fac6c90d8e1ad44fa4a9f80824aaa074c0e701d202d254bc5630a312a3e86f92fc951310048b54a879d3a0dec05a4a858c6609b2541c52f008a077253fc4070cde45ba53dc12b013129e60948227013d21ee02492be84fb21ec13e887694db0fd41f9837306da191a530c3e91ce9296e2df824494af017c1f14a478e220442453c03b1d5628e2122c245114e2b0251cc5dd0be20a74151843d01bd28de2088f3c8bdf00d47424245959e091451b85ef1472291c9b682a1053a087ca5c8ae0948f2b3c12285ef147228dc5238abd15522b1c20390330b6a2b42523cac7146e101c017809b0dfa1d4c99885b5155240cc5684a39948e00922f7c51b159e09140128a470bde08e451c45ef804a2b3c1228a470bde0ecc52b4a39959e091451b802f079242043ac870301362af451c8aac94af146c51b9081156a28e60948135151252cc56345ef804a2b3c1228a470a3628dc017829f053a17bc53a83c9210224cc51c85b5281a2bb495e8a7a8bdf229c2f785dd0a71291e14f829d074e08f41a64a37a0f2295a122c5cd159e229c5238a3700560a7c53680250bba0b3c161829d04360fac31582450b9246f452d8adf0a360f243ac87030136087c5308ad50ce20eac1a74a6d8bde177416782c3042614e41f5862b237929a6150829d0082077a122c2a1053a00f412281d894c3089c55d4a47806a291a52cc561080e45aa523c025053a0a8c7424a358bca0232455c8b511560c8c4774a33853a0a8c8ee48a7959e010c5198a4714c229640d88a350092104474482010dde) (ReplayFast.packedGroup 6 0x22cc22c88b88d7f12246f18cfd0d7e043c45c467f9dae22d447688f1099a11e476f88ef0652267a31cc3f3099912b695b84ad1bbe146483d86830f1622d419488ee895b12b473085db0bd21a0431c88b511b221ac477810f09160ca467e4639896612c447f845911c112ce43384af88b221ba256c4b3095e21cc25688688a33344c6ef44539dae0354177829d1d56128c30592a31e5a14640e081ab1eda4b8c33f85e91cc2114c25989eb1bbd114e22985e39bc6377c2718dda88a7114c42e451981aa3cb4251860b1d563b5c2f1851925c6093c33f885d0bd227ac7308453895e4fe422944af895e12c4473451985de035425192a30c1627cc76b829d07f618e42388f6d255619fc921851907b62334464845911a5178e6f18ddf09be035425189190bd2178a48cc60b01aa19fc97184710bc73984259422985de025c1da8fb1022e064c95b819927f6186430f8991076e086406a89190452178c75584a30cde297c127830108a5178e6ef8a8d020628ec2f1848112662b9c53e84d51bb63fd489f422995164fec094812d149a2b2430f8eab094619bc5388a5d049e08a44ba4a4d94de3aac5874919a7f6187c48c42698432025c08b80d505de0dbc3fe83b51f6206640c9861f27f64adc1338269149a2464499c9331fce41ec0468ae315ee04b45484a4d93e61682513c0b504cd28961778ecb255617640d74a2386de07c47d84a1f8f16213a48cc9191599202e0c9880a8fb71f6c3f047df80c64f9a3edc7db08b21f7a502c0d1014127d60d481dc926727d4502893315cd281609a8129153127d616d82d714d629440968a5e92c34aac039810a90c720ac95547e387b2134236cc7d307fa0fdc36c858b12c21f8a42ec85d064a218a4f5c897064a22d24f4c3f529110c9e4208845064e215a4d9c9b311760c9444d49b3867a0ca444649a39996376a4d0c10b11c724547a544b391e2238c259886a92df186430d86e092574f7c2d2409785e2025a47cd2b10fb123ce4ac894b064e24da40ac5410ac208642d2454d8a9a155c2a589288a9b24ac2a6896e90170dc441446d98db2202c40a83250fc520ae03987d08d63129c28644cf884e191c2f942198c360dcc7d8409790560864358828f099e074c8e980969057025c3588a4d0ffb0dbc30e81f31f61025e08b88b90ffa025c44c4829933a05a204bc2ef099e23d40658829012e01cc46948298f924b8204bc8d3012e21523e8c1990215025e1778219099e23d406581c5201203e41928abf180e2db404b87c925c2011c03486f10ea20f246ec87d1073627d23fec6b1099e08640e081d30f8e1ff48de46b1843208348438219039a133c177829d073639a447944cf8432045c06a82ef053a1ac4145820d040a20a40cc839b03260ecc734897713224fec185947d0c3e17542a883eb099e408433f48298d62086410690868fa30fa408546b190521f4428d82190d6207043fec99b07b64aaa358c2190082086428d81dd03521ff435891ff05ae5162358c51b053a3acc30e899a899f23f426788b911da23fc19486b11bc5133e2678919127225341938dde9053234c2aa887c904f24942aa89568f27187c3c947fd87361f4428d899b0c3a259c7d847d18a36086406a8011003e0fdc2a481dd126a08e48de899b0c3a0ff41fd83f704320354177829d057a0a2495884a1094e1b748ff867f05a6179ca2b85428513040c1f5421985de4d3c94887d113361f4406a92a504320fdc1fd84a705de4d3c3e383fd1d96175c948811705120a2c2d187fd104206641d985450d4620ac9578de30f161b6450f4821a5621eb23fecebf00f651f23e8c0d5254a08641fb83fb094e0bbc9a787c707fa3b2c2ec9291053a1f441448e6928aa398a3e8c0d50a924ac40cc87fd0aaa20a44118821089a0f6441345498fc215543e8421985de3b2c2ea92a525224d3c08b829d246a3ec4759837313660864a37854911f227a44b48a23144a289c192899f8d5a378a47cc99f11e915264f58de311f2152493348f991f215544d086ad134508661779291269e0864a31807b140751f4502854b140551f62a288d093670bbc948934f28fa0a2c10c807b1365518e177821900e2518aa3ec2ef25224d3c4cd946fa37a0f6ca31d0d9255548d606882ef269e4a440658fff12ce266a68fc96f0a9224aa4f5c9eb064e0cf44918555129927ae4f58325125a15544b849eb93d615244c4499f8a9e22024cecd1f0231259e0f78966822f0bbc1b6811728c63b2a4cdc99b133e267451149f585de0a7484d92aa92cf07d4955491b8916122446c411782de0bbc1b6830d1322246c489811701a24ad24b0c5731bc1247e119865313e9246e1b692351f86244a48cc9191236257c2598966923712c425789609233246c48c84ad123d518e2eb830ca8b7503442784851095503642b88df090e23ba9fcd3f9044e08cc71253f9983e08a462552e1a1764d3a955c0d125c13ffe0f492aa9f1b461c1f34e75a79626b2042c0851cea3e347ff4177804e05da856c027215915ee2bd8682a7c715a41ff538f805e4e3a9ebc02d0fd54c0e01893048eff0504234841109e21c1c3bf930301614efe6ef9305000246729d9c77b0e4e062a9cfc4f1271f04c40904f8388d63e0c9cc538189d6192c9cc5371a1be3efa991c201215d26c60a189b0a46b0fcc91a52f3a112)) (q (ReplayFast.packedGroup 6 0x1432243c097069208a209bc487026d150e0f78275012e0d1c1a485490332034415b80a109fa08a42a14549896207bc13a8097068e0d2406882b7014215242a785439626150a2a7c50d0451152628684fc8963025c17783ab021601ec2584543988a08945fd44fd912e226422c8892899f04ec3d844b1812e0e641d48485133506060c083030ff5121604b8347069218743fe8fb112ce114e3fd818085770ff401141f591fa221447a81f50aea06cc66f421988a622241b0888c83df032c177809706920d8c0cc80d5095e086430f82b701a212c417884850576133c28580590732008c7d881ef1335133e0cc84fd099e0f644cd44539112226c44c889d0b3617d4357877085770bbc04b834906c6066406a84af0432187c068833f05763ae424289e9053a0ea41ca850b035a12ec32390bf0be5086604b848506c60cfc10c861b0a920fcc2a185e508a6202c268454385de025c30c82db0c3a150a2a4c2ef012e0d241b180d50432186416d861d094e11bc2298543856e08544cd445383320ea42854219812e114c1b9848504320d2406a84af05de0a747cb896707cd114e04b82bb08a5133e1de82d3042a46f2229c09706920354257848513d20cfc14e845301a20164267451795b235f2267c0230a2e0f9a0d6c29d1f623e5c0d6802289633ffc7d88395042912be1fb83fb094d12161b18199210d114e7b684ce86d7081c4fa4363812e0d2406a84a286b30adc0d792aa86530b6c7d34275812e0d1c1a4858683e301740f84269964a08045f942298cfe516a0fac8551172043c43741f185a60b6c04881ed1d3907a620183d683cb017405a41938c724d74266413792da256c2428962822f0fdc7ff4097812e0bbc11482d3076a066408b80d503ca07a406880cb05e2008c36a87c908b21f0208bc2ef012e08a416983b5032606641db811701aa09a409b92a30da206a406880cb256e018c36a8023011e4abc3e686bf0f5e12c428c413784d20bbc04b822905a60ed40c98199022e0354251813725220dac95b827503ea07c433f832883e306a416981f106064aaa194c359065233f4087885f04f6216a1acc87904f6227a0fac2ef012e08a416983b50352066406a84a305b6045c6e4835906524aac51181f50b4e19fc45e889f0b36388a13ac2ef012e08a416983b5022e064c0cc80d5094609a445d8275281a0d8a13ac229026e4a440d48275110d0d8e229810f10e109d606580d104520b6c3e5802304f6288c451413784ea04dc08b88b905de025c11482d3076a066408b8459116904de13a82ef012e08a416983b5033209a41db86ab0326150c24585fb06520d8c3cf871702ea04dc08784af10d5150e177809704520b4c1da819911de217413a4453a56e33ca13ac0d511be0bbc04b822905a60ed40cc80d50946236413482ef012e08a416983b50326045c06a848904ea25f44f2810f06524adc67e427584d21224177809704520b4c1db86ab076a064c08b80d50bea09d42a784530652372410181031709114e06a881112ce278a1b1c3290cad09d64b9898706c6043c19486310fe2195a134c2f1012e08a417782d3076a066406a884b109d08a617880cb08a6025c177854904520fdc13492e110c509a622980cb012e1524134853307b6196a134c2ef01aa045c22980cb0c16025c2a482690c1e4d3c87b82751056150a13ac92511e624f449b82751b91152617782151d6e01d4038807b037a1f6401145338a66347c4b545338a66249c2a389288a67153c2aa89688453182c2298269022e0354177854d0452183c9a781c521ee075c287901f0db245bc2a192ab0a6620ac1e8422988a6182c10c809701aa0bbc8de854904523d6440a882b144908a62298549237a153406a89350c16032c11482d704d2086404b80d505de205441588688a9315243e34869857a0a74955853707b224aa40ac6e105120eea305c0d504d2114c30582ef2546025c4348543257e21522a1c0d1043207140e6854d0a1e150c40a8edb0fb6169495583f507b60f42434c1990dba0eea425c869109517de2fb85fb12e121a622c885490c7214442a8555107d209e26d84d71a91196e413895488a708a41b88117256e114c0cc865b07ea3aa436d465b85de025c229819907761b7436d822910c6281487b88690cb621ca434c40b0b09218e22981990db6281404b886905de43dc04b845303320eec36d808f0dbe07040e38863237921a62b6824a8cb7102483e91fc88a708a41b8811708a64adc32d86db8db621a4092812917bd21a65e4812f19891b6e6038ce5024634da35fc3f707f6128232dc11704520dc495b80cb01a2114c134821901aa0bbc047865b09461b6c35f80b9210e01649708869255521ce4598de1026604b466747e989ba1fa2243c873090e12245084873941a122c50e486989464adc33f8ea920f6028431c88b3038221cc291886911d122ce6f08d6b024a3452434c8b710da21a447b48739a5a336c0928d9c90d30ca40bd8cc68db7483487b8ea48cb7025c22983bb0db6196a35fcdd91bce04cc0968cc88cb70bbc951808f01a2028487b865b038225848de467f92365032259cb4d165604a45c244ad9b9204d40968bca88a7045c04b821904520b5c1b8839f08a63b5c95b80d5095a4abc31c867f09661afc43491831dbd21a646f885d88b223f235fc6bf0652) (ReplayFast.packedGroup 6 0xa7415185ee8433296c5614213848a2b0a0facfe7114d06b673891d4830b00945614181915a0c5c45d411789ea375a068c52b1ea901c603882ef0216025e04b8347140a025c1d38181022e0bc41a3834901aa0adc0684181822e0d8a038c103012e0adc03840779a9a209c6a5407181aa045c04b807123a201dc1d482f1068e0d24068c22904ea13f203bc097068e49e2038c097056e01c203ac02f1e1e0f2a039c3f7004501c604b82ef00ee032c1a4834705e2045c03880d501a201d41098073051e440c1a381810c1e0d2415d81852566162c29a4185867e0e542f2899d0692128c1a3829d0bc2179c0d6944b0d460fdc3ed81850b1607d43c5880884270e5414e821305b6238a109c2191f6101d61de836f08a60164169822480e301dc3078097068e0d2417781cd00ea01ec06a80cb00e20f448c883be80e3084c038807507ee08964eb802284270b4c10483bc822f045c0cc80d500ee183c04b834706920bbc15b82130fa201cc112850d0a1627a4257846f22f614ec28992aa844b4e4435884070a19086630e898e8427025c1a3834900ee066406a82b70426045c286421393d21e1c94283be83eb07d485b8ee483df27a494241819d4a48f41df411783020864136811709161b5c04b83a90d56066406a82f1068e0cfc18a82130ae6089415381ef130e155c4f241ef86b217d450b81ef22ea284c3a087fd0f4a0e4c4e2435992f20d9450b8557132d0a9e093812b17c248f46a74225850209e44cb898713061ff495c85971325084e4c08557137106060cc82ef02160bbc04b8399053a39a410c826d022e122c06a88dd012e0d1c06580d105de12c41cc821904da045c24586d70d56066406a82f1067e0c540c08fb11ffe152c4114181a4f2122c0c088e113ba07be1b2859722ea1d0c8b84181824e04ac5294117812e0e641d480d500ee0d241778117104a06044ca81cd01a2032c7ff8fb10426178403883588303025c1a480d5022e0bc42ab8a14822f025c178833f0692045c4f681810aae26220c0c09706920cfc08b82ef0962277a08bc6d7012e0e641d482f10692045c51681811f62187c2278a1a83030b6c04b834910620d1c4e182ef01a2032c4b38fff03de28ac4d285a7139216641408dd4822f09b410c86d7012e0e64355819900ee0d1c18a83650c660d8415387a50e8245d4093812b090a08947d8818103ce034406585a7022e02945f742258c1e178452982b70449060604b8349068e1b5c1cc83a90302066417782db0216025c15b80cb01a21b5c1cc819900ee183c1a382ef035a08940f785a717dd121604b839907520bbc14e8e6909090d8617880970692166c2cb83610aae271c3fe8a2886c3025c1a482ef11f60a743fe8e69130909b61778097068e0bc413689390aae2484258893684db09b41778097062a0d2419f82f101aa1aac2a183610a9224b4258895886c318c42b986550bee17d44ae426d85de025c18a833f05e2150c3cc873f06c207e42a486310aae09b449f87fd0a99152604b82f10692155c4b843618f321cfc1778097062a0cfc17886d70a860d8417784b11091150e4a68557124612c44a54361950a24ba136c36104d912c603d87d08433086404b83a903320d1c177810b056e12c493c82748963025c15b83990332035403b860f068e0d2417789e902164a1425885e10a6912c604b8349095e0adc06580d100ee183c17781ad0a69086604b80cb01a21b5c06a82f1068e0cfc1a4831505de08621b5c53925660f4210cc7b50432226444981ef089e187c44a4275981a373c1118d84844b48f4752853a83eb195c60641f186e60c2a0f7c36f144607b20f5c22b1b9d04de612864b184101de06a8076821f00dc1b5407781a2025c1a380a103ea01dc1ea82b703de09d41a4810f026e07ac0cc822883d72fb45f2852317b904de13a81ef012e0adc03b80d107aa0d1c050810f026e07d41a482ef053a05d411481f107321b7c7d8810b1e9607ac50141f185de025c1a4833f068e09d403b81ef056e03441ea81f50142043c09b8175053a032c0f88225072a2682112c4b117ee2f3c6198c371832049c112864b127512c6424812717ae148c5e3413794e229542918a62821f025c1a481f5026e06640688347014201dc1ea82b7019607bc19f82ef021612c440592b70a862f945e2842d12b625ec08789e08a87236c2168bcf176e049c09d891c83e34adc40581f11f15121e6be822517e107be17784870332042c03b809706920d1c0fa8543090e06640f78275067e0bbc06880cb056e12c440592b7109204c4661823128e9150e44d88410916224a258c0910bca014c0408fff042907d603b88cf012e0d241a38077112212c40fa448785e2025c1a384fd012e0d241148486896315d446a448785e201dc04b8349119a23540fa85750bf623d20fac1ef04ea37e203bc2f100ed06ce0468e1280ef01dc25881ef012e0d1c2a484fc80ef150c25881ef04ea025c1a383490a9e121c305807b00ee07d4050865b1892307462283a70aea2fa415b84f917f606cc4cc465b83de09d404b82b70caf36141188df88c1707bc13a8097068e0bbc08580d1056e0e9c0508d931c4208c460e41f58962150c2a7848703de373c04b82750962153c03d83a7072a032c15b833f0bca202c4ce834903ea23a42fdc45911b5153e0f785498332))) (q (q (ReplayFast.packedGroup 6 0x28ae015931c93e70b7416b81691e2d1c162378eeb0812023c8b5870513e528a62b09028941b44cc7de438b941a375c1c58dc8944b13ec2728e5e943713ec2728dc080ab015416f4179845e194c0998178943316bc6fd4a1799be1e346df4a158182439c8614a1394323baa508d3cf279a0b7a506c3871f0928165078e8107fd27ee3ad8cee93e308d4a1e49ed847a19948b749eb89ba1faa4f2c4e927ad278e34a850693c335d46b749df818e490a2a7c54f1a95277621683c4939314844e3c22d12b5153e2a78be0938b2f3442049c389260f12037c42d00dd26ee738876325d501be274806f25d52696347876293431914188484b885a13a48cb449b884a490a1e9cfa9080202441e983d10a52126c425499f8c3a50ca4cec6d122d92666269897a932f11bc8b14995843e29fc6eb49938b7634d24c4d13525bd261e09a8f8e930b03fc038498381822b2a4c0c4d30ada091433785250a5625bc2038f6d1eb525ee33784a9292d25e67fb8ed492eb050c20a812b212925ce3068f7492e310a4920496d9f563a3215fce11011a328a078c0c10076431c08d90e702e2204407380f120de0afc06b496b880e4c44847433786760cdc44d432186460c8442b42ed85da07349a74969931e3a6c8de434192d2048c1a04969982e33124b3c32f05c1258e1d586e88b2705042c9496183ce168a376c2cb05ae0eda170c5fd05c21956376865492bb3e046ed495b805e433a4accde1162a47348f049578c32186c37149559b9a0954648493d85920b6410d4225844a3e82168c2d11279122e1b9848a92a308f4944494f80b20f82401c5e516d90cce1998802929b00bc1e4494b80763c42261c421098524fe082940083730fd4547405d806206e202dc05d00b524f6164942692774864900493987ea43aa49bc4071f9d08fe11f91109267049c7b3492f8906330a496d4b326b524ae53a8f988e5f050c662433f86da0bac19f83b68e331c64397492986923a4a493c36f28a924961228af089630b1c75642e185c212c2491c9f1184e30641108bf692431bec8dd491d804e3ba23fbc61d05ae0b6c30d87f6923710b42cc4919812223ee23c93e281a3100c06841d18382074401148f392a20c5c197894e8a230fd428848e7812611d454d48e38bb650ea323c6910c8d0a8e151909691c3036ca0580d691bf010415b82431d2d0a8e15180c92485237673e844a919f11a426c8778911317246eb474989d227ea3a3c47924851cd643e855711a518566f182271bad09ee43a827b111117463fe840307a50e3e29b901f03bd0aa635d82e1071e1d243a387351e3a0aa42e886149183097c7a1489996421df45b342f985f2226245ec2c5058e0b0c16582c9233522ee7bb802127810156049805527b91d7623d8ad08cb348743ae44fd85ea0dbc27e82df01d6134214bc6590dda0a5a33cc0f30cf1021601a808485170bcc14583b69173426c1f348b7a16602ea45ac01d0022035a07ec0fd00e107ce2d081f30b4922ce201852f0b11229e016822d01351dfe20189ba8b2b100c1e8459388d2104404584f10efe46c42ca859301621e0c25c48a38ac21682279c4f328fd1c1621893ec8a2f1c145054487890e145c60844878a2e121a44fc561080e283c7b69164913b19c415b8243249922660f384fc912b3efc75e8fa91e1107be33d81ee91273efc357853090f311cc8c184a683df4a1432d81ee90e3146ca4548698a063ce242fc8ef11da1b04460443588024b0c217843525fa01641f4803907f611cc4158ff3225217ca42ec3ab159d215604d86fb0eca26b2427d35f0949212e21788319eda4e92415c61f0c3a0f7a413d2fb26bd019e1118066904b1d9410f8f70904714fc89348159eda10bc7a7917a90230b2416281708af315e42be83fe901719ec0f74231846200b404d86fd0de6147c100872b000e2a823fed10523c51fee17582f303bd1fc61218a9e8fb711a4325907e8bf700ac88f41fd83fa00a42fd47d1a3063ca23e6c2d3058a086a3e0c21f20311e7e017867b250a161410f90608987130c91443f188d2104c1f8479d86260d423ccc411015a44f496047718eaa1d4c747876725a212323b4c7590dee1d3c738910a8e87104498291a9000245023a0c4d708d21da239fc2530d12169238bc03915bd1b7e2e685bf1b92163c6f046d9a06e052c7ed46d7808a14c499046bf88460f9a357c0c30d5d1ac69c68a768d5f010415b843101bd1a8e34787728cff0a0c423465b87f2424c8664657950e05b2319c02b1fda282a031c0630a820f8a0dad2bb0369182e3298fd9085a46922fdc04914161c1473f45f789d21faa19ac201066917be2b093288bc308c478c449b886a126a2d3c52f245e40822cdc62312ad153e2a7842d1f761d4c3b392df1a7d1666017812b0b2f11ac8cb454f885a3eec3ac8703005e4c1453d854f18d107a6201804303d242fc06845758ca648922b9c0c51b3d153e5f18cc48a9315842838f430a19150e04594348a7720fc14288468a6b0dcc31f451386f6400a27ec37b278512c62fe832f052d122e3688349076d03d607a91ce890b10a4572445387de13548d943cb8822103c5e0439987662b3a1cac64924490e4e09c8d70830b08940c243658ca6487a1b1c56f14c90d860a58f5e86b348f46ed434780be4d5a136c79d1e3108a626d930e844b) (ReplayFast.packedGroup 6 0x1742268836924717346eb48379e8a2222289c5cd1c2111362b6824500f108467d890628413054c80a40798ac2283c02c803502063df445e820920b2007401080bf0a2501762b68245204a017403c844d04223eac6be8fab029220dc46cc5cd18f520de290906724e24202108d0250421113603c805d0ada0914812844d04224c1c01788370b9a364a41bc5cd20221d4c444876710ba26b470f4149806a040c932947905320304837814d02920abc2f8938b0f031f7c16f466988ba2362226c05d00f215b4122902504223ccc2268d810446372a226c9e51b0108462b0823d15964c7c5078c8d04b639bc48a80c5042101e602e902500f2113433487811906317465485210252271a3c0c781005e20dc55f8fa6906f3e0c62a4669a04a017403c8c8f089b19a422693071d16475c37e8753005e17348088d92889b4c1c01784110ada091402c803502063df445e82091246367466d812901321d3437d876523da48cc269845b089a36f414988371fbd248e01790110eb21c0c4538ddc8cd3379c208942109d247b43f58765005a1bec5454079a04a017449180790cd22f146becca120ce320a5e2c29908523eec3a987670e9a4b7c6be407980b201e45e288889f6308b455a40799fa201e49838e8b082217343f684dd1c3d3a2e4fc8d93044e367203ccfd10ada091403c821f260e475c37e875308224cc43f684dd1b6d248e02e90250cd2248c7458fab8b9a3272745ce8b1e6717347074e8b9fde026c04e802d026a366a667d3051839017602e90250676333c2e68bf2999f333c2e68bb2999f4c0c55349d7979611ac4eb4aa78b9a30724ebc4ad109522262e688888b2f2fec3a18bae8677173460c42d19d1606ba02ec56d048a1584507805d047a2b2c98f8c8d04b6245473780c5204a08466128072818b158450782d102a6112429f859f202a134400e83f3272219dc50240738a0a495a02ecfab204a1584507856d048a0164062807300b219a419d85971efa07e46038c0d17e213a402e846b0421165e1d985010d2a45dc7be433b8a32165a108c5c9199d03162b08a0f0ada091402c833b00e7087c0628c8d0ac2450c1048211122a3ccc01a9249017e2a9c9358589035e01ca334c059178903162e48c1480f3024c6468561141e01648a18209122a05240628f93269a275c186811b00464e4403c866924ba14fca0b433b980e3df40fc8c0d09ae11a45f8805d806210b44258779067601727d5d0251811309611e921b154e4f3a5e2c035020622f479449e5882227922caca29184a140c337852b178a16523d2c063042b3b148c682150bef0b2422545d3845a17da1cec5d30f4a4602149c25f0d2e0e741494c8d84be0e6c148495b945229fc28d821f12b52f563b28f2f19191e0609a812b18b517562ea93948a27040c01a82250336144c516902c8b2f30c45fe878118862f5421680310b2d3e9e290895a9f430eac282485d8ce221727ccc2530b513e5e12193509f27161c8b391309f1f101c23a91649f0b00dc081829924ca05344a44f8388d6212a7bac02d1a76455c6f64f6788f6448c761811c9eb7139c9d04f55825a2f42397c1410e5d3d2e28d8a28913f28a4293852d113d3d161248a7e9e7304ac7c14f0f9e1e3d6279ac2431c52008454f4f2d82964ada794c0c120b13c760ac8f449e1f460c7ea4a0591f62812784ca7b22ae3312779c22503353ba63e68ef29dcb4db46f24edb8a0a2332638c2231b051b3e65a8cad266e31c2340c6350d9e1a02142c7b3050a1ef26a4c09321c20ffa1a5cddb07160d2c6a4405b83560104048805b216a077c95580cf14b93b3e440855111093b2e5b8820304023642134c20304d13afe16182cf04364a7275cc02b22120f226ecc0931bb13ab68f98b9e9bb3030410c8045046a0adc6ec90b50a5245fa259cb47025612ca74ecb6d026a2dca74bc4070ac229fc7ae91649d2707e407042f98342069417c82909d0319dc4704e7f8cce17cc16f830706a938a615b845e9a2708d46894dd995f63f549b24dbf826204bc7174d7d826a35c6654812b04ad1fc63f882b702064fd26b5c4072621347e79392072745345609c813b2791344e92782b70029224e21b8879112533f6121945c99e717246284ce58486486a667d15117b533262b08a0f125528a62038a28998710c479a4c8d89ae50c2619c46b22390c26184811c94ab159452a4c25880e19bc5148503184913d627a9282984b14ac29283cf24551c6659885e51781095e6ef915118b5051612b87190289305e201898114512fde33d840307522544405895722892f1621790df0d221b8437283b10c552d9e8bb9142964b087c1168b0e9627140c7704b0f8ac229fc9948de295ef209c2534ae78d6a235a572ce6f1d9d2b8e09a8d8495c336dc3c68cda95b3004c8464ad1a31e3e5a566d15119bd2b2e11e919e959329ec5a74abf845a323254cc42d19412a468c58c46951f2b8496444b5887e12d2546cff11e852a2e93b8d9a92e3146c4b84a858a424c7253ec02b066906ce0d98ca49007200c59d4a778b7e16d471449a5934a4b7a382c4ff0e0929be7448dba94d7338c8488dd094c7040c9f98f9294bf3da452ed3ff2241277628e89dc94b704e47f14a5588f20ffa528d0c721ce43f2526c243264d28ee30d80c1282e3b0c7669365083a3f0a516c37f2245)) (q (ReplayFast.packedGroup 6 0x256c29084f38b923222254c02f18ce331480887590e0641dc9be8c6b0bde31b21c9c0791761096e0a4807921ae323a03cc14911ce017412d80790726104476989c705a212a44308cd089530b44691439380f2096c0a488e70726101c2b0879f08220b44254813b02461ec44ad8a1b23d912a62088cd519ba04bc0a087b123e50e4e03c825b0292239c02e8cc5080e15843cf82d11a5e349c094921321c50b460178411042229fc33784a880f3096c02e8bdf00f22fc212dc14911ce096c168839314b2435c27985ef0b9a0392279d421289e13cc04e812f1b350e4e0a482d104b60e4c20888e7109a17342cb85ef1c2233bc6c685d2909b10446d38cd70282174e8f981230f61165e473944f09e700b44538cfb01310e4e86b814885a305241688c0914b20fa43df42d18292096c1c988e721ae2f3c61880c5184d096e0a4805d21ae34e20a4c14904b613cc1688c9309eb00bc9cf42d189e6096c0a480590ac22ebc5dd803109e24cc421687551d1e4b545d58093024217242e6813317862ecc5da803501820b4424744f38292017463442d1a9162134168425b829215b4122825b0d46323a12dc25b029215b4122805d0ba6323a12dc14900ba2a2c5db8c6f18fe32bc6588229805a1034897414984b60524279822909ea2acc25584110ada091402c856100f22ac427b931315ae1d943b184290df639c49018cdb15c2123c0b18a1121b22a743ef44f589e24e3c3ad93030b2e414c5e3422984b605241148a5309e6104402e85071bee47b43f68765043e1bec3a89203129a4cc428d8cdb0182486c8c78dbd0c5a13d2279c14904b62a942798ab3150a4c52559c07917f513ce278938f25821d8c73887650ea23cbc9989305085a2fd4000813323aa13cc129937f18052a960a4825b0452294c542876523e6377c6db89c9825e2722542c6fb0ea2438c998812f1b39294e5fd8c4311f300c454242298292096c3d58228891f00d43694229a6062ff40a08596829315b412281490d46379c12d81490ada09143518229091e04c420892c1225e1d6c3d8802d20a6335a247c149072715b412286a3181108a66f3822902621044975912f0f6200b40a08da68453104402c8c3125d605043ad8763179e1d7c114843f006a1b4c0d6d0d907cd052612d841100ba123c0d683931c5630bc6d2822d02910e4e2b682450ba506b6247825b0ada091402e85d3072610440d6912f04a600b49bf85c91b5506b620892eb225e1d8c00081ac872701742b6824504b6123c2e9841100b2309c97581330ec61dac3c88e710e4e2f3c23d88f90726207c848856114a62a7609c84c71f324712529c6391d8646121c9d00509960e4c61b48f98822096c9758791179e016402e850d0d2a228c40fc0351565174e2b0840300720fa473e882b179a1eb42e8448f8ba6096c208805d0a0e37dc2478a8b1c562fac6d2448f891e30ba2e9c81f04b610442e981311516369c97581410f61207e12d8411290a174e12d805d0a0e13c420892eb0eca1d8c3b58f2f0ebe1c9c2478c27186204cc0a08073202d123e1f4881f1789096e208805d091e174c12d88f91a5a00c42e690111a961d4c2e487671ade10641d486710d2a134c372425b91f234b46aa825b17d123e69818bdc8ba715b4122805d0ba634e4351c05908064b0c97e83e90a4a0f84031882b12e627b48038e771f95174e24784110ada091402e85610d46174c6af8aa508064bf41f48a4f0ffa2f4c3ec45d380ba1a8c2b682450ba62a746938d29026a100c97e83e90fb21ff22e9c6a3005a23e42e98d5291f315b41228561080600e41f48e7d105617445e987ac8d4715b41228be514a6100c97e83e911f21ff2247c05d091e1a8c6968e751ad11a8e247805d0d462f769838bdc9567436436946a3a606123e247805d0ada091469c821580b2100c96192fd07d214941f080631056106c4b989ed0429123e02e856d048a15845598a9d1a5a2f746978d2709ae04d42478d29237e438a247c46908064b0c5278429198a1a8c2474beb805a08b43f54bc580b21584201803925860fa482783e1083a1a94730844b05924162559c05d156634dc018930317d2404478188a6959700c45f5829b85364042559c05d1a722a2e02c840325860fa41f08ec5200d293e2018d4925f9279627881270241239655991c4906f00c48ed9010829300b49dd40c5824a1a3c87f407989ee2392039d0cb0451017683d805d00b2409403980790bde20dc6f28a8b018901e603988e7080e01748128ddb00f23d140a480c513ca32046c88cd9044e04a48eb874d0df210a434793091b5d27966ed825b8a4208b47b541499c72172c7064079843201e2039c9e500ba40945e28a4f00e6031412d8aaf1b5a36d421684eb0291096e8338abb1bae385c275842d1849031660d85cb188101ce812805d13ca2f145278561047a2b2c98f8219141e323412d89151cde03140394a4f8ac221745078a4f181631745578dad1b5e10b426a81498b32052466c4c5da0ce2aec70b8e19085a1354612c599029233c2527ca4f047a4c7c6128c8d1229279602e902513c92f16812805d1bc927966058de527365252226c25326fd017602e8059204a27942264a8b880e15843cf49e5906e271e2f78888906f19ec99d88e71452140c1d591c90dca1ba429c853d0d2e382c956819e889b) (ReplayFast.packedGroup 6 0x4cc43aa8e8f0b9a46bc5e540b780f201cc02e85e526621d4c3b385cd278901e62b6824500ba179404880b700f20cea05bc05d0ada09140488c09042a2f12039c05d0bca01cc83680c480f300e42cb407380ea01742f2807900e602dc062c5cd17c102de9c6856d048a1794791906b016e054408485cd0ada091460e85c91bae1fd481a4073890601cc9c6856d048a3c8c83581390b9a00c42f28bcb183e4cc4235840d09ae1d3c3af933309720bec17989d70d12462444440ab953611c420385611c16414481c858522de183c12483a306a101e68bc8c0880eb01745f1807900ea01747c7803120221d643a987030ece17342f293ef22ae17949e2407980ba17942b080791cfa100c2e68dca80f301d402e85e50ac205247c785cd1c22383c1148c1880eb01747c789bf0bca15840a483930b9a153a039cacb17d1017603c805d006601cc0698ddb018a239c673812500f2324403c807311ce031402e808f19ce2a6c233803301a6023c52c858f1bb637bc09d84150a2613847a48dcc80bb031403988e7080e01e402e80ab01a2268c2f7867b03fe07b452c90f301ca12bc21492cd0f920884111852100e908863118c4083db239c4d185ef02d607b20ffccd902462fe20f6c8e703da048c8338cf083db239c5dc8bd11876306c290813b03fe21b43d7885b15363b0443784e110d6219424b807b10ce117441a40d180e6213405580c500e6239c03c80d119b22fe464089ab1b5d034603c8c9100ba01cc473816b0156031403c852121022f4409d883c815701cc03c90d71bc901ce03c805d018a01cc055858f0066034465a8dad1c2e07fc12d82a71a1204ec91e8ddb044207b212dc5610156023c20583ff006601cc1e1843481a302ac0198073018a01e402e80d1054e096c66c893319010a9e97a895c84b701cc01885610156023c20583ff08ce443c06241eda6623c6c3a78007001639c4736928a81a302ac2c7840b00e6031403c8abd2122376c09980d1190236446d7814109b63d3438f8f2f25c90346062807901562af46ed81330816158404783ff08ce445403940ab80e6031403c80ab01a236b461c8d090a424cf2068c0ab00e6031403c80d1005e04c40f6815d19b107b609892f082bb11ac88740d1815601cc062807917f22f44018910c815701cc03c805d015636b461c93310eb21c0c7ba40ab80e6031403c80ab02ba03443c28bf882bb11ec049807900b21584098813314ce376c7e180350182057424740d180e6148484080730a4202ac23d8093018a01e402c856114ce13b490f80350182123c0688ddb1f8605768c790e721b205741f381ed098e16a2068c0790c9e310434a90d9114502ae03980c500f202ac5fc92cb1b5d02ae03983c300f2017429080ab0d9e2ee2055c073018a01e402c80ab026230ec0a0846909b6123c9b984150ac239c43af80b10972094c34490d90b5102ae0398521210201cc01880c500f2445c61d4073818a01e42b08073011e102c2c7856f04b60ffc7068da3195a38c423381ff0156340c1ac8127070e034471984ed0b96494c2268e3881a3049c09d841509b6144c9de40ab8b1e38342058561157a42446ed8e33026608841c38141082a136c0c687250e3a1ccc3af82870e7e12e2039c0c500f20a9c0688c2d195a340c6d18e31027604c401691570df21bfc0398e711cda3cc47478e33236e001405584ed04a64e640c6937f0d8638e2068c07901a22b0c35140d188064b0c02c83e907c2106c41592fd00ba2f348038ec504321eb406842a780f215840a48de4835f49ac0d740738dfe3a3c79886f90ebe04c40a0841500e64e120a4c09300b2100ca218149209d031603c805d1a7501e602e8079011e163c06282a70ba6296436f85d08ba7017403c80c5054e174c2c787a50b9a31ec6508c59006227923d2c58f0816424436fc5cd18f623e465145d38b1e17462e68c6a8a271c7c38e87111ce246e2153c513054e239c03c808f14b200cc06980c50ac2102c1ff84670b1e17342088dc90ba233d46ca813b024a4cc43a78e711cda46e22e8d1f30eca1d8c3a8933119a60494347451380ba0a9c03c808f14b203142c785cd1a4a12a673a8d4c854f0a9c06280790b1e12a42e684110a2613dc41b8d928a271d6c96093cb19a512a606282a700f2163c2b0840b011e0ffc2338abd212217346e484a91c3e23e46c944a9a58204cc87c42a7818a158403c840b011e0ffc233858f00ba15b42548cc50b9a352c6928031109604b415386de895303141e1856100f2102c04783ff006610d602c847d091e43641f380ef11b9031603c80c50b1e15b4122825b1f5503162b080790816023c1ff805d095210d469c85cd0ac2102c04783ff086a296401980d311ce163c7088dc9018a33ba254c05d00f212a42b6824504b6163c28985cd13f6383a289c0790b1e01742b6824504b612a42058561011e0ffc20590911bee17443b18e710ebe144c20884670282471425c82530d12448a2e8d2eb1e65096e04780330b2e096a254c08f0066163c2b6824509520e4c2cbc3e910561742254c58f04b60e4e2e68d4684b71584205808f07fe163c02c92c307d210743d283e082934bf41f4882b21c101e602e814911ce01e412d83930952174c2f78596909b1eb452c45978b2e470c62a45d391ce12a42cb8c551392316a2cbc1232102))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c37d8e711f8204d40bd85cd081a009c3f5821f0956363c63d8d250806485c43d8ac101f2296a0fdc5cd03f615846c78c7b08064bac73e876515aa334a0fdc5cd1b2906de0ae814900ea06dc26b846925be1d943b186fb0ebe2aa4206805f012207fc86c85cd1b1e260c66941b79b0e222434a88a30a7e4e342b682450b9a02446c784030ffa24647ea8f5882bb052401380750ada091409f815d081a135c96f87eb0eca1d8c3b3821f0df639c43798aa9221615845078c7f18aa100c6a48fb682bb01d409f8027036e057427484f308224bac0f6c7eb0ec61d9c10f8e710de6442a0aec13f26fe094c0ae8c78836f01d46c3415d937628da0a4c075029205720bdc5cd1b9105760139361004e057498288d882bb0f0c02e8d8707d613a449d414980ea009c09f930518f10516024905f0aa6411203ac05d00ea2dcc03a8149005a158410081450092282c82286ef043e39c451b82530b46150413a805d267d05160a48145081a01d4016815d09ba09d43f5415d80ea05720a2c14900ea00b402e856103da1044024820124623a2430289b5208a172437786f30272087c1168e710ece28dc8f6825309a605ec2d18541036e4dfc4448d6f1bc60e9c0a241b7836e38ec72c8ddf080625420f6c07502ba01d42e68dce836f173470f415d827e324a071c26122ca02e4262912281a7131c7ab407581a60524016805d00ea057414d84d708221584507802d0ada091496f87eb0eca087c37d8a7b168e2dbc20180e282bb2dd4274802d082244bc8f687650df629ec5a3915116a501d6069807500ba2ce2071cd490b11034e03a814900ba164410080e3042e057420880490c0a456c03990451112034c4fc84890ce2221a0aec05d042e0804016815d0956103426b829b0b9a1fac43f8c9d043e27e42018ac10a09057602e821702ba13a4100887d0b9a21fc651850107d607b46eb415d8b9a080401681b718d5038e0a48075005a15b41228561141e038c20684d700e60a6c96f87eb00921d9410f86fb14f6323c2018fb71a92315a071c201029200b402e856101c6012450590450dde087c7388a3704a6168c2a0933e828b067c8d0828c81c7052403a80e309d205142b08a0f040200b42b6824500ba057420181fb114e29ec04d8257043e27b47db90df0a4a352462f8fd5217d07ee2018561141e08042b682450dfa1bfc37d86f31d1e1d9474485c90832001c1f681fb043e08b48b78fb70c9235249cc8c5f18ca217462d41fb805a1584395851b1f6e161411e86492732489409a825682bb32c41f5815d0b9232ca0a2c4e9040200b40fd8c6f18e6100c8488f09198a1bf4381812b08d61bcc3d0922500863a24214864907ae001c0a2916e83f7080401681b7a4d2455a0a2c21f21a9038e100814900ea00b4997852120821d5c84085fb000e1cb40988135043e06dc2e482a518d235c49c986711931034e208802d01a600b4208804922aa47b43b287630ece1bec73886f314f602b40578a0b01c60d9c0fd8144816f1af4476407580ba08a403a84d7081a4e340a4802d0ada09142b0829b0b9a02dc3f5841922b6087c4fc87650ece1bec3798a7b295603e469a8dcb19c6010c81b8f2d0182100c6a480d7068a4d7a03ac05d00ea08a609f93ea80eb13a403a4221825611ac6a2407582924e34048856d048a04fc11084030b9a374453587fd155204ac38180750f4108862e68dd11b961484840812b17c6338a0a4c149181908561f5887c8293052409f85cd180907fe45184b507cd07b620186231d4222120d3c029066a2ec20aec6950a020ecc8bb898a829303945d88125840200a420892c71415039602e8b2281a7088c3f540b780e6011c7de40ab80923a2203cc14309ae44fa03ac429259101ce4c48e8880bb41ec039805d012201e40698f8f14b202dc055807501ca33640ff8daf24061bfc798838d12b636d2072c0b700ea419c055407580ba01cc03a40d380f205d403980ab016e00bc06980e51b5a3364497815c81cb02dc03c805d00e602ac0699067005e05d42f28e1719e20d040ae40d3816e02ac039805d01a603946d68c7126d90396029848f034e088c83b87010e5a39e2069c0ab016e00bc03c807300ba179470b8131085a43bc5f18e18816f01cc605407980e602dc69d805d012252c403c40b780e601742f280b71a5636445fc8dad137e41b48bc8cd91b5e31c46d1812b005e034a05bc07300ba01d40558c0b1a7626fc05b40d3a6ce027a05bcded04463e9c0958ce68157017403991791bc901d62f28dcc80e741ec039805d0b9a01d203cc0911f1e4e3402985e5015501d62b682450bca02445f9807519a645e46c7807914b2365405b8d25024646b48f940b78bca2aac0298091015745f479180ab20d501e62f28d8f005e334c0628d9280eb17942b089bf1f1e05246928d9309ea363a039d07b00ba01d403980b700f200b42f2809120ca00b4290817521024c741a0812314b233d205bc073005a01742f2809100f202dc8368a5920ca153a05bc07900e600b483280b681a3195c05a40b780f201cc02e80750bca12a49c6856d048a014c2f2809122fa3c8c83580ab016e034406940ab953611cc26183130155034e2f28dce81a300b4062c46b0256212a05bc5e519c501e62e6805d0bca45e46e5407380ea01742f2809100e601e405b8a59154e) (ReplayFast.packedGroup 6 0x112c3ef4075809226d475c8139036d001e00380751b05017681e8e86800f0884003807500ba02bc2f78ecb042e095c07285ef0ac21fdc56187b328ed039603a800704ae2b0c071d38d036902be016800711ce02bc03a805d1bb608b407180e51d96085c08a87b3153611cc23881fb04b604a404f86f90446172c7a28cb70d1e393a111cadb0445096e4738a93152a4dc20fdcd03195a38347198129242629e2072c05d00ea001c47380e304ae339c2b08a0f043203946ed822d005a04a404f86f903f63242071c00701c604fc203916508e211cc9c68223027e3d1403a826884472aec9b840e380ea001c057813f1c1a172c7a28e38800f088402e80e3042e01d476580071bda339c095883e83f71a3c6f7406788063c3c2c2400780ba01d45b8825700ba038c10b80751d96001c1118067005a026c37e86f30ac21ecc8278403005a01d450781fb0b960a9c5848d4904b50a9e2b08a0f080601d433885851586352212dc8810ac23b3c2c285450bfe096c441422381c6017410b80751d9627e4124887483f7282c64f400781c601d4033800703f5019e1118dcc800f001c03a8dec800f095c02e80e300ea3b2c0338dcd0806001c134c5cb1be9001e016809b0dfa1bcc2b086710b0a146c39580071fad019e016809b04d201d46ed81350dfe3a3c201916508ce02442b0824922de162482b86490a36124422d806684d301d46e6425780ea02bc6f240e381c6088603a8c0a81c701d402e8b7100ea02bc100802d0ac2283c10c8269043e08b46ed80e3044237942018fb713da1ff488290df003a005c22283e1079e109a110c561141e08646f284031f6e35246738ded192237bc024897481c7098405c912302720a9c07182570806088471842a786fe4d0c8b784031bc909a603a813f04d109d637e86f3141509a6016809b0dfa1bcc1008a0b1921096e29f903c84af098405c80e302c2100c68140af80ea302c05781fb80ba01d45b840af815e01d499787590e0641dc6e640af80ea04fc9188c9080eb02bc03a8bf0834f00ac6bc4075815e01745af80af00ea069c0fd82570ac2283c2e68c7b1b1e0bec2b6824502fa222419d8d2484af101c8b2847108e64e342b6824504b6437c12b425b880e158413a42578b9a363a0fdc075015e069c473856103f6101c3cf817b0b9a334c63d8129028a1f0484041fb8ada09140488a59271a101c2b0879f03f6146c4a687590e06475c10f858b1d2e14fc81c41a7880e15b4122805d0ac217bc507825b04ae087c53f916f1f6e19d4331942101ca149486f81a71eda10bc00e801106d6109c1ec8ee72519095e2b08a0f00ba15b4122813f1e321be437d8e710eca095c072826923da172460b89ad1b8109a6473856d048a31546428f7b0b92319c19d8c8884af096c02e856d048a04fc4738c7f19ae28dc8f5825304ae369a12dc13f0bde239c20385610786096c10f916f1f6e19d428d8539129a4204287874f0b4639c41298a3718aa04a463e425b827e17bc473814518aa31f4094895b09e508a60a0812f1eb506d60489476822b296412487f88167045400280b2834f101c2b08e87207614ac7b640e58bde158452c846f0452095c00e80170a56149494382d0815f02bc0728075015e15b4122805d034e06d412d826914b21efc5b782a70cf611bc2038229079e129a153c9f904921ed212dc2a7081a00b42b0825b25090a9e206802d13f227aa134c5cd170106d62b083c304d20a9c0da4269880e1e7c20689f90fda134c4bd8888836b419c5c041a7834e00b403a88e7015e15b4122805d0bde06d419a949b10aa09a219ac561141e2964237822904ae007400b928716de14ac29282d183fe198c87242698bde2cf45c6949b08221fac2e48c17174506d62f7802d05a2404459a8b3b0eb21c0c9be41a780ea02bc203805d271a459409f847308e2069c2b682450b9a4dc45bd41a780ea017409f80af11ce101c0d38561036a148484081290f3e37220dac4070ac2088c7b5851b0f3e07ea0d3c5cd169102be13481a7015e01d40da8334867728a429585250b2a3db40088a9a866b1584507840d11ce00a42b6824504020cd419d85c9178642bc5ed433b8956239c514852b0a4a3db454d80110b2a05ac77687af027a3bfa19acbb7215e2f3a134c075271a15b4122840722ca11cc2389371036a069c09f833a834f06d40d381b500ea017409f82690b9214842e689950bf502be19a81b500ea01742b6824504022ec420880490052282c3778e71015e094c12b8c0e866b06d403a809114b2303a12dc21f13d506d603a81b504b60bee10f8a7f11110a9e52c82a587d61efa12dc20104b63d2c44442758b0a19ec0fdc40725d906d609f81b50bde080413a804903f6411213ac40d00522afc4f541b580ba15b4122813f036a08a428d820103f6096e821904484af08a452c8017003a11bc2b08a0f080e448c2d1869b0a7e07fc33a852b0c1a0fac24f84bd07c108a652c801f002e00742b08a0f080e161433a8663152e07fe23785f3088a0f84213842f07d506d60ff85ef1bbe229c37e86f30e021cb4116802904023a245058007036a32c20ffc2010a4217ec0fdc5c9164905260b680f31ead01d602e807502922d7a0dbc51b28bd052603a8d8500ea05245f8415d804e4c120a4c075029205740db81fb081a135c96f915b0eca)) (q (ReplayFast.packedGroup 6 0x1fa44af896508ae240a2cbc37b0d3e034a1bfc56106f6001c02081df00fa0054940891701ca4adc5e6886286f70dfc1bd85a4866b010410d81df004252d2172c007000615b412285950ac2283c020833503c200840d480d728e23da417245958ac2283c0208fd30806408497e80670b0a10cc00f88b5098a077c0f98eb6866b0cd4003856d048a158450780410412117c06d8019004202fc0ef93c7051616540cd44898912378a2cac1a51cf64fa2145ca0f05160ec43fa85459cd22582244c545091231222a2c1350252346229cc6e90a2737242e78de2898b1824768444d91e625144a18947030e250219ac56d048a158450780071fa60cd41c6c82100cd0cd6003856d048a15845078041066a0d9c02c93c701df02fc07780ff26ea03da1b3c0070082000c1b38bcd2562030406b92b51d6d0d9e428854510a615043148832866b15b41228561141e001c02090a703be00840d48015122e039417292b71292047c1f584c307c10b960208bcd066a0b941a84335a6ea0b7c172d3c105c9000e003823906ce000c19a844d0719039e1f5898e800708642b08a0f000e0d9c158909b2116039c104823903ee010466480031bb63f4c0a480d905a2107c28990bb098a4a3c32e86350fca37d2289c2190ac2283c00382b1213608e40fb804120660fdc2898022883f50e47aa8c3886cf039c0038239191a001c0738cc904721584507908b04bd0826144820882d340f408d40e78522001c02080031bb6158450782190472422c7e981f701ce05a40a482b11996244c84d90bb251e1f543e983190fae24a43688f1303e60d420b4c007008208e410c8561141e07dc06f80e70a5a000c6ed908b122e10f4072841f19960d9a073c007047208642b08a0f03ee01040018ddb211640cca38904b07ee332c0b6909b07ae4ad4011816901ce29749ba932d0a2706f443144f3922e13164b993e8896b4e2c07b42d18c064fa2030c4452485000e003804100c2000c16881c5047208642b08a0f039a0cd40fb82b12136008c947908b096a0ecc07e8edf122e036225ac00700c2000c1688239039a0a521c0c01f03b10b460038cc90ac2283c11c908b191a097e020821903ee035c1f5820980c63da2030c00300c215845078219000e08e4819858707ee3b1c16880412096097c0fb92b504120b7a12fc25f02b20e02104cf69041112a634a85010dcd1246304938a85a3001c11c85872116043422682d0891304b45ed444d84be448c34b8edc85a3001c84582392096010481983f7000633242b08a0f043207dc1eb92b505a10436020878f0219034e3f185a08007018400380d30522244c5e68561141e086411c908b000607dc244844d000e08e410c8561141e0a440fb80410fce20a484d844901ce4dd406c90bb265a1f843ee84570f9d12260b5844c83ef010400c8021017e1c3c0ec82b105be512c0fb444d84321eb41eb836b05620a5417a845e8007001c02080d3052201845e68561141e086411c908b2066412c2c3916707ee192422692b507ae0b7c09c816b268e039c06c8429122e40349bf900504a6134c24484910f42000c38691c5176d12465f488e51775000e3d087710e1a1c4c1e391c500062eb491d8baa89131d34244876b0f4247b465744898e1a4714647444d817e367a1ebc041256a0d42148c00704720a421a8c2df213603bc1f0916107d50436020845f22fe076c06f820d1d8a4fa2030c00704321584507809300c20f5c0608041256a04347e9908b047211ec205433386a226bc19989d3063e276a21ad38b07c1102e060804102920a8c48b80de821b030411c904b02190f5e12f81631ecd0436a468f9280c3001c0868cc900c10ebe76186e30a090e4e4fb8900871b07342c3436b8416426c73340618ac2283c10c80070472422c7e980c100c251c412f814d0a5a28ec8914367800e08e4420829110860ce418f88570e8a2112086c561141e086400382391fa604340a48366866b097c19a4367800e422c1068fd304321584507823903b614b481e833a86b3482c9248f3686a30e0c4e789ae86770304020912501bd043600380930082030495a810d0ac2283c10c823921160a4419d800704720a4484582fa86770ac484d90bb1f260b461f582d085f70fac44888a906720c7c46a8745116101860608041043208e40a480df01ae0fac76283e10036018438781d8821b001c069810d04320bea19ad12306e60a3217dc0930082030495a8ddf0ac2283c11c8fd30292037c06b842905f62cec5938b5515fa2e1217dc20d117603fca3d42e587d62122086c007047201948458561141e08647e9810c8523097c891837305210b462b08a0f054e097c51642a7a68e095e84d83e0821b03040208ddf021a052406f80d70a0e4a041f58849119a22a446984e509ae17e417287148293030404982bd056240f4873908d213642ec2c340d3800e08e484585e5257a098405c912306fe095c0a4800704c2448c05c85e52116034a0b6c2610172448c0038239257a1794048908b01a601041bf823902da40049ba81c5037a161c4ce828c84b73aec4f04257800e3b242b08a0f0432098405c8f8b0472082c14683af22460dfc95e91ff02c20c2c845891714b9088e21689c2844319dc2c641fb97aa4b7a0dbc04923390456096884a81cb3b0c94a830c800f41ec00340af85b2) (ReplayFast.packedGroup 6 0x19fc42040fd83aa15840338003000e010475f82ab05c605ec1eb82b10ac2249c1da80fd141e3fec84d852d0632122c1ee81a2863315844938a0f22de4e441fb82b10ac2426c1db90bb0186191c921417b800e019c17181d50006010475f82ab063a2d0c0bd831906360cc419288ae8637223418d888e863321144208319108d0c76033800703aa000c0208ebf055615841eb817b13662114423831d10ad0b8e0ea8003000e010475f8561141e019c2978fd305c610740ec801b09e6005220ec7cd05e607221c6c0c301be0fac20e87bf0af10b8e00181d5000e019c0208ebf055615841eb893102f50aae2b08a0f0a5a14bc7e9903d081509a63d985570f9107560ea800304d108265e6838c83ab15840038fd300ce14b450785810ada146c297821f087a01741eb857f03aa074c0e581b10d560aac171839f04122382171c56d000e000c03381d30afe3f4c2968561141e160428d852f043e10f402e83d7011205ee0bd8dda85572f344218857107e211417185fd05560c8c318865480bb024c02e443d848a2494532905f14810a2e14586c90d7623fa20fc36f111e506444d43dd83e63c042d2438d8a760e346e442a780c60a9a1edc6e50dd21a5c7a943d79d864a54489438d91e625044a3831d12850dfe0ce89a903490a763c5829c86df185460a4367805e4e2219ac47921c90cbe46a88d30d5a235a195c0410126030495a942c86434e343fb431f818240f408f41818302376a134c88904d23732187c30f063e47c2187c8a5065622ba172ca2f27b10a7614e873713cd0a7614e832f0646276214ec9cd063a2742145c8c30d6a231a0d1c1a303e6289c2d241a389161a040d141d18b0a161c1fb81d085133b3c2ab855311e90216167808484cb07cc13385a48337144c6ed41819bbe378c27188cc829314e46ed40898112060418e832f11490216161821b14d1019e2b08a0f000e3f4c042829d057a019c773837b0292099406080c3019617cc34e85a506de066c02c8041179a0a2484f81c707b2161c8b384d10cba141c50f4265800e021414e8561141e052402c902700ce0dec1328ee705620af402080031fa605a414582f10512040c04180d9085210f420e859710c614640c78303081a0dec0cf84d30a0a106434b86e30eca1d8c2d286490ea239c412981fb05ca32bc83a8d0485cb3eec6064289979a0a22145c1bd038e008c1fb858885130bc402c808100fa0f6406a91fa8293019c2b0837b000e021415882bd053a283c0018fd302920b9414480c3019617cc0cd828b14da1612172c561080640842c280d505150a2600380850ac2019c1bd82bd000605243e68ee705120f6c1ee82e50336035429e88c91196113c46942e585aa15845078a230ba10a262b0800705620af417281d107ee161414582890f7d0b9600382b1057a15842c3828b051214f48de428b833a066c36e86810975052600180670f9a15841bd8007010a0af45078fd3051603040a4428b853a05a40a4cbcd107e2f342a9885080cf021414e80070ac2283c158800300ce0a2c172814921363df2181c41f1bb50b96158829d21360af402081bd278e071c07f93cf0b120fdc05f900109690526042800700060a740a480678ac2283c7e984032042019c2c28433098a0b8618185a48517001c04282b1053a1584507828b017e0b4616f83eb00c50a2e0018085053a001c158828b0ac2283c104909b0082036416882e5053a001c15882e10ac2283c104801f035207041eb82670b0e448c735848b03490b9602080230f8e15443e442e18ac2283c00382e1017e0b7c13185410b450b860488041256a1d2c1eb428b8ac2000c042829d000e0ac40e48a0f1fa60e340a441c9927a151410d4149800e0214158829d0ac2283c0018fd3029202fc06082df179a1504575885082930ac41da829d21360104072801f03820f5c2c38149138a0c3c5e68845108e14ec77840e58da6008c5e687ac810b1584003800305160b34162837b0b2a0cd42e9828b0ac2001c0018085059a165419a80591bb60dfc072807b07c207240608ccb1091072602080df092216142c383f7039103966ed80070082158406d907311c2245c665860901ca210c1908844851715845078003000e0b941458a450b290a2e00180070ac2283c17282e106ce24f40ba80851bb601047e9856d14720824a3c88b508be036c20f80190042030c168891303c20a2c22685830c1251421b3c561141e001c02093db03be165410493f485cb409c1728207041e524c2ee80ef80b2010407742e580824f6c0ef80210352035c9e0909c85c3001c020800306ce4f6c2ca804105c102162b08007000615b4122859505ca0b141bd8085066a174e081819b031f0e7c0c785d186e6448a25dc18f0b490cd616282d30082086c170d0a703be00541f582d12379021617282c505a60b5400380030ada09142ca8041066a01641bf80850b0e0784010801501ae124403d894e810b001c001856d048a165417282d505a60b1419a80590ac20dfc02081b10376123c5e6808500f60f842e886a509761a7c75189110b4a1aac2ff836f06ea210c4228857108e23cc31882e08ba31eb401144bb8ac20074352869f0b4a0dbc1ba84bb22ee2164a5b8de28977143425d86e30b063a1a042c5611dce001c02080db11c20214400860907b216141f985970a0e))) (q (q (ReplayFast.packedGroup 6 0xa86003852d021a000c00d862b0afa1ba401b80590fe61e4c121856105420adc07f924b069e0b7c1a192948543006c02c8007006e01f20e4c10311bd043600d8059000e04343c48506821b001c00d80030afa090c156834f058a0b1c164803700b21fcc3c9810d000e006c00182ad041e3a6408382fe821b1b941ed864127520c4a00dc0070006090c2b0810d0b1207240038003021a006c20183eb00c6086c52641c9800e000c086801b058e3e5c75b8f34821b006c08680070006072415080070a5e0fac41587bf04ee3a1a110ca0505561ef495387c88393001c29781c90036043400185610afa0a8450782e3124e0d2416882208693000c0e483a3074a1432171c561141e001c001801b054215f41f9852f0392043417182d104420cf61bd869f09a10b462b08a0f000e14bc25e844505a21694921837506690cee19d86c30d9223f219dc8c30d7a2312171c0030afa001c12182ad06ad07260038003048615840e48589000e000c0e4801b021a0a8417183378a5a090c7e98561083a162c502834905e701041c042e3800e000c12181c91582006c08682a1000e3f4c171427788ee1d1a133c26704ee375a171c52d0ac2281419d82ab1bad09ee1798f968393006c0038003048609ec150810d1e2a0fcc7e985610b0e19dc33285f3088a132c1bd82e303922932171c10d1e2a001c001801b054209ec12185870cee3f4c33285f3088a100c17142d188920b42190ced71d46076a171c2ad22fe4fa2158c89704f2228213dc0070006006c150810d1e2a100c1f983f704861584296827b124e107415887df099613240eb869b0026490c21383eb26a610d2158c561000e000c00d82a1124e14b40868449271611141f5924300c6264417a8a5c84f7006c2be800700060a840868f1508060fcc1fb82430ac209ec3ef84cb06f60d5c0ebc2ad038a075c801427b800e158422283eb24860cd432086e51d321b346eb88bf0506224212bc3f30ac207cc31c85a522563c02110c3eb04ad006e001810d0ac2283c10c800721163f4c00d89ed2066490c2968445140a005c9f4401b800e000c086821905221584507908b04863f4c00d858726f619dc332909b0be611149f4401b800e000c84583eb0035043613d8221000e000c121810d1582158415082b10b1a19941a481f10642076a158c0070006090c0868ac1044214b4297827b054215841588e870a6a0adc171832185e60c8a158c01d056109ee1108007000604347e98561211627b481991e50432283c296804106920e342f94221800e000c121810d1582141408680070006090c2b08589066e001c0018243021a088413d852f0a5a0c8419e866509021094158c2b705610d5612d94a11acd0cf60038003048604348b74321800e000c121810d15820cdc6eb856107fe459400f87bd0f6a493c77482768443001c00182431fa615840498e87064211f423f82a1207a490c11042a184860a8416182cf0436493a13dc0070006090c08685610b120cdc00380030486043456085610a5e0cf433280411d7e283c19d92431d0e10847ae8f5704f50d4627384d91ac109ee00382430ac209ec77a82c504fb4d0c132427b851645b42cf87cd04fa09ec104433d800e14bc1f588d5119a1b1445f433ba526206219cc4fb1aea138c6b44337800e15845078219021a40cc00189ed2486030c2b08a0f0432001c845824305220a5419b870f002e111c9f443378ac2283c10c800704860a441b5829486633b5c31381da864f10fc87843238f9a24f410d8e6903ce16a213dc32309b213bc70c416d82da09ea191ce1f09c6385a18ec6910d2e490c84d8023018e108c3c0427d84fa0a0413d429d85e21b8a03bc07709ca4f5212fc6c70d7223fa104c8ed0aae21fa0b6c28104f221da05bc0b711dd006e03180070a5a1584507804108060fdc1218291043207dc1b5924f00360f8414a83a1054e0b7c07584b501b10436003800304860adc086835507ee0fcc201820900823f4c2b0858702da14b40f992b501863b32086c003000e0adc20182430cee15f454f810d00420ac20b6c561141e000c00382b704864de42c383570a5a05b420e82e282db000c0038243056e0d5c1aa836d26f2010412f83a102da05ac1a84209856e01049d480c11f864d9487392b507d64ddc9ba8ec510560a9c7d692011021000e0038eb10005070e02481a723d503f629e80591d8201f2065c0590f2600dc7f9802309363a1a033c0590f2600dc04183e1037e03d49e3400381fa0164003803700ce032c0018985039a01f2001c0fd0196001c033800300b200dc296852f0ac2249c0bd810311c105ee01b83b51e764da2072c03711c1032e07e8059000e00dc033817b039a071403e8f7d019603920a4c29d029105ee00380670a5e03f402c80370a5a000c0bd8e9911c2040c28681c3041215f476c9183122e007406f4209800e15849c8833b07ae24c40a441c38ac2072c0e1857f0da60f5c104417b800e03f401b80670a5a14bc0018fd30ac2238429e8103063615fc2be805d07ae2f34498817b1b910c6e37489e30dc5017602c879301263fcc02e431993660c9a171c0130563010406f83eb08be018c75b81d9003610d207bc44701ed0aae3de82830f6907563dd87b906461f2a0d1c1a3066e22b419e888a8347210c420833910ad004e00993b682f7) (ReplayFast.packedGroup 6 0x21400180071fa6158467e867b0a5e14b403386190c360e4c4918b0a810b000c4738407000e3f4c2b082390bde40cc8f28219141e0f5c53f82910a5a198c81c830b0c4a3bf414a87b5161e0734187405d8006101c003856100ba33f45149033010a031c16182cd076d031e042800700ba000c2b0801b080e40cc5148fd3018e198c81c81f10122249c13240c780ba158400184070b090216003805d0006006c20390331452021416687cd01a619d406340d3810a0b14001805d145218b4203800720661f34166856119fa05d4473856d016e175c7d4831107d6039205bc01b018d0216003805d0006101c8198085000e017405b800311ce158467e801b080e40cc51481751fa6034c0e3893d1d4604041fd84711eda18fc81c844b1f52184c19183eb092e4804588410191ce244c2b68a9b0f921eec3de87b9030e0c5c3e58de322da0a2a069c00700ba000c473856119fa244c00d8407206628a40ba856d018e19d47d483eb01a618b4072c8b1117e23540c388d281a7176c16482b30896429c1f040c7800e000c7e98f6d0c4a2a6c3e487b325521ef205bc0030ac2101c2c440819fa60b0c1758f6d05e62a6a03fc3d71eda2a6c0ea82851b91019e7b682a515350176003852d0a5e000c7e9801b00ba08647b6405d87d6000c3df8a9a803715845074003800e1584001801b00ba339405b806700fe09ec526820d01a501fe0038ce50a1a00dc121939d00b21e4c7e9807f0d3e020406385f3088a49ca063c243057219dc1a78377032501fe003807f041e00dc121939d021e01643c9902705be11241f0807b0b0e19dc15b80e480ff29340034067800e000c02e8ce5016e032c284801b020201fc16a810911da031c03d92cf0896106c03340c7800e000c02e8ce5016e032c28488cc80ff0404003800300ba339405b80cb0a12006c01b8243273a01643c990271fa604249e3807f07c201ec2c386770cca17cc06380f71f6640040de80e480ff016401b80eb00fe0f6447588ed0a8e23a2084c007000601745264101800e000c121805d19ca0c8205bc0070036000c02e87f08103158433283070669019e47686691071017600d80590f26001c01b80030486019c560805d01023a642868109041a083c05b83bd059a0dcc1b88277099902de0038243158214b47e98561030a0882040c05d000e006c033800304862b042b080b70102083410780d3924e0ef2065c35506720d4475a8d62816f001c001824300ce2b0402e85090036016401b8081039a06fc30080b701a6032c00e8fb30daa1ebc3de87c902fe1b2c12d8d6681a71994183834e816f001c121820d037e2b0428485610f1602dc332934305c2032a05bc00704862b0430081bf040e0734106834f0686034c35b8091102e099c4044081800e000c1218067158201742848e990f16082202ec0071fa6006c296803700ce017400182431582409c2b68081016e04341cb810102a609141b1892515fe2a4c58484eb1235054e02c87930ac2025c13b93c707fe054c00e901482030e5c080410d800e3324121803700b21e4c0868109032a0a7c7164195840e00dc02c879305ca158413b83ff003a06543329243088a0cf457284c104c90656121916e821b001c01b80590f263f4c296805d048604240df85610b16199406583fb1e3a0c4c71641098486158494e827707fe007c92740b78006019c00d80b7000e332401b80590f260b941cb80ee820300dc02c879304864a7404b88de81df090c2b0827d0b1502de00380030486019c5608505016d034e74386450195020e02c879300c639bc04140b7800e000c12180671582006c3c5852d01023bdc66485610b16199405b81bf0196202440b88190506375a05bc003000e072400d40819d320422033c0070a5a006c02c8793006e000c2b083f707e615f43f980b701de02042a4850d0d2a07cc080862b0636249c1d484fd00ce034c8648f00810301643c98037048615840408927012e065c03f807d01a6399c9e3869b13bd020604081cd06ad020602c8793006e020403e8597032a39bc06984bd0fbd042610782ad0746042417f40ef803602dc2be80070a5a000c2b080ef020218ac0d48927021a1e8c1de410d8ac2000c00d80b7000e040401b80590fe60fcc121820d021906a6003803700b21fcc2be83f307ee1e4c1218561021a0734733834f018602fc9218307278d043602c8793006e020403e8597268a11249084101800e000c00d803700b215f4121820f055a0d5c17a807c81df00dc02c87f307e60fdc3c9885d19923c7412b8e990d36490c22287df099639bc0eb8153278e0b7c1d182fe816f000c08680b71f42141a05bc0070a5a098c00d862b0ac20434493803700b21fcc2be83f70f26409c05b8101077a1b8418e81a9038a03bc16f4101816e098c2b0810d124e001c00d803700b21fcc2968793204e000c12185e5041a0adc0fb924f24960b7c1ac80ff096a4ea40b540b7800e14b41318003003618ac2b0810d124e00dc02c87f30afa0fdc3c9824319920eac3c5809711be081c0df93c72002289c05b82b11bad025e0808097249639ba131c10d000e006c0018243041e0bd4a08410d800e000c0868505113a141a086c0070a5a0434001801b0c5600dc02c87f30afa0fdc3c982430ac21ba4150820d039a081c733834f0686169405f82630721)) (q (ReplayFast.packedGroup 6 0x39c2c3852707360eb4947800300aa0fac04bc39b00b23f1c3c9809680ab20ac84d816f00a905fe18c817e81cf0604073807e8303039c001807b911201ea0bfcab51bb505262b2830d06ee3c9c32140e78022101c11c85870a5e000c9c8924501fa0fac07389690519039e98583df121e529206ecf6f0f11033e10680971fd10226282816a80f716cc2e58e1c80233ac40bd80110112016403d82390f121e2c28283b703360b541b680cf038e22aa067c03700fa01c4455407b811200dc8138059000605ec2c3852d15be3df498582ed00f60372044c17b00223a9c04482391d5e0a240448239002205ec75784b100063a9c297901f01cd02262c3852f01120fac41540898b0e149c008817b00060224757928f073605ba044c00302f6004404484b104de05b46e48319067e068a044c5870a4e14bc0018011075a0e6c84d83eb00ab0f8c8c3828e8023000c00886190c360e4c58585b5163100460bd800302fe08e400880370112060406781bb038e083c1038505029201541bb8fc4819f08e401b800301121414813805902063e140c781c103261a94067845483270aec0e8418f8a0a05248fa891706210606001817f002202240e5878b0a0a082202ac055122503761f386a527160372044ce991d463b5c01b805903be14dc312862d07ce176c2fb401182fe08e40bd8011038e1f3449e819b01120cac489401183020a240d880030ada061c00886a70d420b142eb8ef6830f4b3481040119dae00420c0c17f0472000c0bd81b10ada14bc0e9819b01120de4008c3eb002105fe0bf85870a5a05ec0cd81810c4e0bb419d841e8303161c29681810c4a0cea0c0c17f0006375c135816c82ff161c29685270a5e05ec001928f248a05fc0fc862705da05bc0c083930d520ccc2f1850510bd06062c3851b2722378c199832d06ee3f0c6fa818121022ccc3198bc2830332cc71f8e3d134a341a0bfd2450b0e14b4293852f00060a348c3817f058a3bdc073417f8006161c293828d230e0df4296939102f605fc1c985270a5e102c244854c82ff504c77b417b8486161c297817b10561e4c02c83ea82f7090c086800302fe090c2c3852d20ba0ff4293852f0f1614140bd80590392398c35f8e6682ff090c2c583f70b0e149c29780030f1614140bd80590392398c8388e6682f70fac466416f837e082c731870f039e03d445c416b84be23c435a88ec82bf2b9c4694153812a12ca090c22d15c5043e04a8340821b28f40f74109944a434a080cdbf1ad903f674c832081ef187c4b940b7859e02da077c093130503961af82a881a74e340af40c7879e1c5a05bc2d9065102160499118810313a4090406787d206e200fc2cb05b6086a00ec0371dae3bd485382fd00f9006e469854b11a1004646a88a911ae22fc31786b312cd001e0179112800715b41098003003629640088007003e198c33a801d08de01643c98fd30be610c485e401f8006006c52c809111ce007c0338f2b132e3c349bf40678006006c52c8407000e479400f87cb0ac2020494987bd0f921b042fa82e91bae019c444834a80cf120c0d8856d062a090c67e82970f6a1ee413f81cd0f65007e00184071c0e006e2b682130036004402c80070006007c033866f0cf602dc1dd4067803e006c00880590006001c2b08067010229fc493824302f5020600380810005019e00880590f26001c0018fd300ce28a42968f6d15d1019e003801100b21e4c001801f0036019c54d801d010a02de3c4818f076d02161218397012e38a2033c01100b21e4c0038003080e158402e401f8036000c473801f00ce021433780d3002201643c98003010a19d40038fd30cc617cc033801d006e330a042c067000e004401b8003010a28a453f852d039603f413440858006101c2b08585000e14b4033801b0c4a382403fcdd70b9a37d2033c01100b21e4c0038003080e3f4c2b0903907fe017623984712486161200fc0070006158403f401b802201643c980070006239c2038fd30ac208e42f2820d14ea24ac81991e500ce0a340b5852d0cc640e42f9801d0036512c07f80f68037007c7bb40118ada084c05b80030036296404280170f26007c008801d000e3f4c2b0805d018e05bc19a81ff0a5a28a43fd83bb22d20eda063c4070ac20cdc67e40b78006006c10c805d2882000c00d8a59000e02dc7d482a4816f0214063800300362964003821900ba005c3c9801d11ce3f4c2b081ff066a244c3e680b6818f001c001801b14b2158467e852f05490176001801b14b2005c3c9801d000e3f4c33a805c810b000c00d8a59002e1e4c00e8407000e3f4c81991e5043214b402ec66303fd006e00180070ac2017400d8067010a0b0c166807f07690216003800300ba006c03384071fa61584042889f1452283c493841d01de14b47b683b515360bdc1344085800e000c02e801b00ce02062b083bb00ff090c9424067880e158411c85ef2066283c4938a7f0a5a0ee4105808080370864042800311ce001c7e98561003628a453f866f12ae14b412181cb03a601fa00dc08500ba000c4738407000e3f4c2b080670036031c81c80d39f661ebc3de838b253e33140a18d3e818f001c00188e700ce006c042805d1fa6031c7b689a11f52142c1f58181057a0222063c8e7080e2a6c8b28fb30f7a1ebc1c58cc51dfe331c09487ac80cf) (ReplayFast.packedGroup 6 0x1747e886950a0205ec1d584a9159e45dc336853d231a063468692231c6906361158ee482f737c46ed8227090601747e88303049e420c6f283e91121017605a907b016a000c02e81718206054620183e925fa463402c85251cc60f8a02ec05d016a000c0a88c1b02df16d461141518b9a017405a80030b6e30fa02ec05d016a000c0a8817102de375a0a8c05d02a202d202ec0b500ba05ec0b88dd70a06000c0c68003038210344bd41c192f606fe20894868373140c4bd417b82e2017405a800302f606362da8e1482f7000c2da801a82e3173402e416f8a0619bc4b78053012200d40818f7f1f461fbc574914b033a0e7c1d884c3261622e20a8c00300a600d40818f7f271a45cc4868a8703ce05444bb80db02f649ac9a5405d816a37d402e8dcc81cf146c90d405d8006039c281866f12de16dc2038e37160e419c6d9805d0949039e00185b71c8e393471b842d09aa419c2cc8db31f0a343a00dc02f0036329a06ec731050d02d60c081bf1ba502c60738181037e386c2068c210162353c06e81711706009c7bd8cf702de457491f8047194a2bb405a416f9c3613940b781b282e3386c6108d4f09ca103486b81b31c2602a44d58cf708ea2b5c214817081bb06040df8e1b184202c46a780e7081a388406e915b170503760df8181184202c46a78e2101ce141c06e83e91a9e386c27288cc81bb386c0d987ab1c2502c60df81811bae039c0588e1b09ba140c610840d15ba08640c68b83004e10643b187eb1ce206e406e889512b106e66108b83004e386c0d991551f3621ea0c6cc21031a435c709418d89ba103456b93d108524cac18040b1837e060470d821901ce388405884d71842103456e90251706009c20c87650fd61bec7e08a7b026a33dc6f0809301823f3493184868163386c7108c21081a4ba4709405180564282027c4e50371002620a84db08d248e402787730ab60022027c14108d248e409987730ef639c43af80090e4e426402780b10972157c0c6805123020da416041bf830216fc6e641bd9fba15da0ddc1b7176506e66508b7f02df050489f40dd8ce60eac4ab80dd02dd06a62b89112834718741f2419b87563e8a0ccd20f0df228220cbcb37027a2cd20cac001206105c67e190e7279e05c20c9c51f1b01063e2108423023d06062e68180830f2bb4793416b8a060eac0b5880d265506062e08df082ff3a0c1d58503285603720bdc6a527ee037a0b7c3ab02d619cc17890b882db04d4923898682d7140c3398962829b176c7bc411d829a0c1408e415f88d21354329848c81cf039c6e8415d81220f3c217881502933d3c411411b887210c441840e79bde171c6fe40dd8ce63ea40228401075621a4995850308e611c47b686e90a6206ac178880103bd033e2818894818f100c97e80c71381025e6998dbb02623002044d03f079e12ba03fc1e5203901f6297934e80f3196c1ff4075a4da3402038c50b1dc10156114812f1dc5008611e810c803f16cc00185c91be500760018dd480374c147114011a3d61e0c34540079d620044003807e8023006c01b800700060044777801d0206007c331867b0cea371401085f3248606aca568a63093a3e8c3fd837e80431bb4145401f8022006c00e80030111007600f8ef90039007e01b857f0c023bd476b80dc8037001c0088003003619ec817801f1bae0dbc6fa85bb0041007e00d801100063bbc8178675003e1894145402198a6397c9e88e40803f4a841f5815e8037001c008801b048615ec2c1857f003e061c282878b11d21544476401f80063bbc02a801f25423abc144401fa4fa0a2a00dc007000609ac0088eef003614bc2019021030e1414304843302d6416c6eb801f02d9006e003800300223bbc02a80e701fa0a2a003c2390022000c00384070cea40bc01083310b12158c0388097019e398c1f5801a80e308e420385890ac619d4198902f000649140388e6300e900860088041000e40bc11c800300424a8403c83eb0e6a4c2c00d40218022001c010867b205e046c6f18239000601f40a482ed1261052611c9245205e000c14683eb12d1046e008823902364a840a4809707d62e9a0a4c01102364a841cd80070cf608e4001804100f217246ed81491df60bea0a4c3eb0e6901e61cd820d00f25244147411b802208e40018eef00fa0a2a03ac3eb140501c69228f9f07d6497a010c67b0cc63b1c3a2847505ae0a8a003c0030022001c810852f047222cc31b8563201a0e9c8b38a4d1cc60084716900c80434dec022834522fe0784010807102360c4c16b8fd480e308141bb9348800f01c411c8075012e37d411c8003000d033e55b899a80f30e6c1d680ce80eb08e492280031bea001e2da8c531cbe330472d8e411752001c017840d00f2154c03a8d20800f314c72f8e5b000e3902073c505254205aa038c01100e2000c95080899dde0222038c01100063bbc11c807100fb3be4a4c8ef480e3141436640559bae37d42dd8c531982396c720815d17510046008840702f6000c02a852f2042061c2178fa90b0e161482e82390c7a1bb41c98ad280bb101c1fc805c80ab05ec073805500064fc40088ea7029201c40b7807e80e312c42038059006e1e241db82d502fe01f40cc807109460e3c76283e682ff072c0dd85850576528c838416f87d60cba0a4c4070b1605240bf40558472)))) (q (q (q (ReplayFast.packedGroup 6 0x542da819d033f16fc5bb419d80062de20cbc72f032d05a62d58b76828f08f4338829d06ad037e2c98b9e80fb010c96494af00fa037a00ac5b50029049607d8bec823b0d3417781a482270364a5791dd0f290386021821d0866112a039c433217d01b6013923f1a81012e0ab935503ca09749a0401583820054070804a809b049c5f18bd8809701cc2df938d01220864025804d09e2044c7009023189a03ec5f18bd908d6049c0f4842925fe1e843bb86f70ec201b42ab846482274e34089902301f626b43b3876b00861bcc393806d2956272c0fc8c0117b214bc11c904b13ea3e2c4864113989e03ec4d693010ece370c37994aa809b2fbc8118d76809702a40138d4309e2456409886f90dfa1bfc3818e6d0de61d8479894c701f633347b281e30f42062c026804b06ba0b9c215855708c6185c221876d0e361cf4089814681c304fc00a40c98e3e1c8438886f322360442039c13f00d63f9c609406ba442489c03586fb0eca4b7c6ff406b955233aa00ac1c11fce05b400a85bf043201ac5398c4f080601cc11c85a680e7012460092eb0ece1bcc744406b8092104410c806b00e64084297823925d61d943b187670df639c43798aa91f8202b45508135027207e48588a8301c218440d582b715de05a46804073962e4bac3b286fb15523f0468e8135019101ae0138049082208647008125157213a497587eb242e1d943b18043043e03e437d8e7115523f040568ce1026a04e4a3c8da1256e3f0c1a290e126bd0056024841100d6000c03980150b7e067410f811d25d61d943b187670df639c43798fc11e7a2a8409a825303f250f46f0411d8092104424184e925d6485c3b287630ece03e437d8e710de62aa47e080ad1d1204d409c8acd1bc214141d3819e802b01cc03582190b7e000c00a80030092104497587650ec61d9c37d8e710de63f0479e8aa1026a094c0fc89f11bc103266ec8de0802b0124208848309d24bac90b87650ec603e437d8e711f8202b409a81391bc20e9c0cf801501921412039c00300923f9c08e85bf1896074c0398bfe83a7000c538804908224b7c3b18e7123aa02b48f5825302722f5c6ec92b71f863b0c1fc85a4823b000c024841100d63f9c2df92eb0ec639c48ea80ad04a604e45468cf28193053c23d92f71e2e0c240648531023900561d38235283638b400a863b03a30b5c189411d846a11ec08e857325ed0056a0d8235056e38b431d867d0bb6176421d80150dad05b62df81cf192d035e119816c812f08d4a08406b9fce120c10c85bf03a2104402481d301ae2fbc01384e925d6485c3f587650ece03e410f86fb0de63f040358e89012e040408cc1f92821035e02484110906000c5f6802709d24bac90b87eb0eca1d8c3b3804301f2087c37d8e710de63f047848f3d015a01ac5c380c104a604e40fc80d728ce04620e9c1d3150201242088a73189e100c8ae875b233a00a45ec8c4d1802024c73e902114aa457a0e9ca81000601243ad913b233a2f5c09c878d189507460e484f1039e2f0465f915902621bf438186f301f61e8421490212956321a0e7c0031929072e631800318c1072663a800318ed071623d8a14838316d46f581bf8b7e000c6f4419d9fde3c620cdd227252e45ca0c6c6530a4644040c6875707de4eb20c6c493220105ee02c881e82e3050c5e4416f8cde140c21b84a2816711b40a180b282cb10340df4151844e3c7a03dc80520210176216874880370174001801b0d5601ea041c411081a2ef202ec0831ba601742e1801a810701742e7801a80bb37346f885c50037006c49180828037006c83d805d02a2006e041892302f6000c0b88165010605ec001805d20da05bc76985b5003638520bdc08300ba05940ce824702f616fc710417b80ba06740b28dd7031a040c28083ab02f6067a0c6c19d02ca2aec6eb805d22a2040c01a8083095a066c6108add19ee11ac02c83e9102646340c683e1261613a422492fd07aa0fcc214927f236a4f1c58a419d80ba05946eb8083033a0eac0e085bf1c4219cc5678a768383040c28083ab033e04e483685bf1c261d0c652419d82ca01748a88103010641b46e4819b1842384c6528cf7082204a487186fd0df61d4c3b28fbb083210a422d845901b60bc4482419b8b7e020a0bdc05907d246341f084c722ed05962e6808282a3140408181a507560542041c08320f637d402e85010336017404181518a0200cc754810303ea0fcc78a81a5033a028493f83b11fd2482412540839b9a302c041805d02a2059499d846f1bb62ba40bd416582a2020c02e81c11c9204ac0b241c18382140433883ab0dca1ba43498699038a07220a8c08300ba05440e58df4839b0b4c80f41cb88de2ba20a8cdf500ba0544280819a83930bc43ce41519bb6020c001810302a23794113940f06cd020e0418dcc838f10047fe91f8838b14040a781032355020e0418c0a83834544181418d8d2a016428083e9231a0f84031917708921fd20bdc12902cb454468840839bea37c4041816481ef053c0d0408380ba1404509869502f603dc5828e451e56265c8b4846f088a063471a90671b6200dc904808307b249bc2d0418d80720fa44098401054e020c29f820f12f103de0bd805d27ca016434a906d1bca00e41f4881307c214fc6f6916908021e6c13283d107fa15a4a2180f682f7) (ReplayFast.packedGroup 6 0x104401587530ea21d9c8f78f9c833b067400a81ed03be325a0f6c015161a06760ce804c839300ac91f8d3c833b2864062d0791bf1013600a804d018a000c09f8182818b013409f8015009a000c0158c0d0b7e01ae9828bbe809b03140ce8015009a088403581c883d30f0c08e41cb8b92397a035c1df00d600ac0e5801f2016438c8d381011ae635ec43891128397077c0358be30056402c78441c98442077c700404d818a00540158c0d0396077c5f781c90056013404041cb802a0314606802b2442072698d918a818b067400a802b0b6a07a40c18dfb161a072c6438239018a0724278813122b642041f6851b072a161a062c02b25a605948a880c518c5072e01585210536420465e812b0262072c8a881c883d316d400a802b07962a420efc40f25a5074609c80f923b1067600a819d0efa00ac2d78c4703a20fb498d922117de013488741d18efa4b4c623419d802a1df41e5802b0b5e2a420cdc409011e45ac2b3906909fe381c49c87d1088a265a02dc4011125005600a81e303be005600a805b16dd01f61a383eb0336480200ac05b002a01f47558b7280fb016c03e8003033d01f610c805b002a2dcca0a807d1f7e1e1c0e88b3901224e3481f4197833a2cc203ec0a9082216fc03e81871646074481781ed032e2d1c094812303ee2d520e8c5b5174906fe09184ce832f065c2da941d23d9065e3b286fb01521ec404c8197005a2d9203ec5bf21ba01f45bb81bf074e08f433d81d106a506fe817824721ba1044102949b09a61fac20c802d0ec62d845a2920f16c901f61238fbf086e28c459781f10a56149403e8f6d0d4a41220a4c8fb00e6052202dc05b002a3f9c0df41cd82761c2c86d41bf9d56379a0dbc03b0141033e57a8ce880db000c6a0405b80b604fc02d81bf019e016c00a800300da04962df8c9480db04942df800300d9049600181250b7e3254123800321ba37f44d88ce8824b000c2df8df8819f005402d8c09027e086460680cf000604942df8bbf189606dc5f641258802000c23785bf14e204945df8bed082210dc7df80731a2a454c0148bff0b9214c4628865f094d033e10c8c0d048e000c2df8bbf1896012453890dd17ae47ac38486f31d1217245ff80cf18a1066e203809108de0ffc2b1859d0172196c109411d87d60472090c20f0dc904761ad8a5724020b24163904c80b7016c2da8dea81c708e433783b3289a1ba43cb828d0a5a09c4315408789fe11bc971846f080e3bac32d87bf07fd016e0908015043208842df81e90436038c013805b00be010c21b8fbf043a021c1f38e9b0171021e0218437043a355c0e683e680b708a402f809106b6016c8b9890d05920eb410383e7023a16748c3917b0bce066c0434229881e30a208ec25f0fd5021e10f808706a6126408e421b8432038c60841f1880208f433d8af683d34e34048846f22f6086c0f48e012442103c048846f22f64e349b18073086e3efca54856b19fe07c47e084d30f85086e048846f22f64e3411481e9a28a07a2109c46f088a12fc8288675093d07367df81cd2111016e9c6805f01220d6c0aa9173121a0b24163820b040e0f9c8c38e9b00b508262d58c12840f130c8a441f18802477c8c1849e8243048400a821903e2084c1038c93192e009c2078c95041240bc2078027293a4cec10d80898cf61e1c0448fbe84131fac104824a840f005409081f1044216d40138247040d08862da8dfa8427084ca04421b8f261ac4023915c842707c40138a19048e16bc103d23f1a8507c610c85bf03e107d60a793a683e330341238c1103db3efc21b807308de1004103852b0a4a27cc82885f3002e198c0ff4121802a08642df812103e207b20d1c61f034507c60fa8229004e059412d825f0fd6087c0f841f5847a4ca48e581f5101507b60b2821303d907c612b841883db31140138e57197207c40f689ac842708f40b2821b0426106210dc23d09a61fa43c583a70ce21ba417893928427088412b82128243048410d82430b6a380212fc5b509ba397212dc5b5197d095e3b386f30ec639c4013910a848740bc0b28243156a009c6e3822d0fd6134c102424b8b6a17246604243804e0824896866f0802161c2c5939103ea129a10dc21b045316d4627421b82ee19bca29821b02de16d46008c4d17de00a4850421b8b6a2f020fac1f5228905de2da9192824337e46068165044204843f4841902ee34f2090c2210806303410d84d30f160ecca1582291f823c6410f85a7024108a602480270df21bf473886f3146e282c12981f9051a08e42da8a6e844316d465d421b804e100c0b284190fd61d943b3821f0df61bcc7e081210a5e3e243c985a6842716d462341f78cf608f45fb850b03ed07462018787086e3efc257808910f207420fbc40303ee213a107c6a9140e19c41a9420989a619bc4c0902b12de45149c14207886e25aa102c4371f7e3af403e852b0a4a3db400c879283ff129c3c98f6c83ef100c25284a3104e07d61e7882a83df1cbc43d4121824207ba0f9c4dd189507c626e8e5683df16d47174149a3be14c421d81491fa9078696f81e083cf04cc0968cc483c7000c05a4015802a078a0f2d15b1a6907860f08e2483c7077c00193fc83c3170c05841df8b6a37520ebc5c300110756490927a83a71bec38893d322ad038686c80e107cd06762d58b2e802b)) (q (ReplayFast.packedGroup 6 0x2ea200bc0791d56005c0078007002a086459180f70306000c07640f78786033a078c129168d005e03c846f09fe03c400b814f1e0a07d2078c00716d9005e03c80070432005c2b680f101065052078c015001e005c00391e91645005e03c800f000e005410c801716ed03b62da8b78802f101c27f846f07864b8c8498e070cc63b1c00b8239080e11bc775865b07fe0fac40387d9064a203a00bcb5f0862101c23783c31dd6196c2f980ed07fe143c00b935681db0ffc29087c680f3001c03c819e81cf14040d240d183062c8a058cb2b23d22e62050d483164501e60079079002a001c03c91511646054c3c28b7280f32c8c0018e9d21c616d437d8b9b275e2e8203bcb31005e01d60408b9a809f0504272802f240a1fb498e87b1043e146c09793251b91003e5b58007800e02d40078eab000e000c027819d001e005403a807700f2051408a4079983e06ec5f04077822a000c0ce84070a0619bc0a29317183e2f2c4d88bb280eb001c027800f002a01dc03c8003033a375c2dc8c231aa2042403a4079a2e6017c9c68091009e000c0078007043219bc03c90ed01a101e6203847500f24be203bc007001e005410c8115271a024420383c30a0619bc57484a307f20d1c08d850f2055013e0278eab001d013e0278007002a01dc0158d35247e322a03bc007001e000c10c846f080e02441ff8563271a243402f80ed0cb6084c1f3404f801e001c00a933b1b9211bc2038003261245442148ae91bae16e46118cf902521d32007c007001e02d2023c03b011e3aa405083f301e1003e83d8007180a001c007804700ee00540588d4b1c3e10340278a2b23e61fb4046851b0eca087c08a86fb21c604bc90d8dc8816301dc01583c301ce000c058915b0fda353c0d48d4c81cf06740f24047800e003c00a802b008e3074073808d199e2eca073c007002a00ac00180f6808f039c6a58047000602347108ca103d605f2023ce23081e352c015923f22ba47dc65080470eca4dac37d810f21c5039e015939f0a9d02c6208840d057d003e0588007001e375c00a802b01ce307460f842d119e007c09b40e78162001c00a802b01ce387c4d693d10eca1d441e481170ae2388208bc007001e045600f8dd681cf02c4003801501ce4ee40f040e7800e005401580b1000606748c540b1800e003c6eb8015016230747ec87530ece4bac2dc8bb31846000c04640b1800e003c08b8dd7002a02c407385c31c41039e003800f1bae000c2dc8e22816300ac1e192d307da104408a8003011a06cc54c864b0ef1003e0588007002a05dc001819d0056066c00792d31c3e26b49e88765043e1d4407383c8833b103c2068e26801f3724015800f1b9d05de0588003000e00540158177033703dc60e4177800e373c0588003000e0054015918b022b103c8a88785025633e207bd407184502c600380f70d5602c207bc015000e02342808115075603dc0bb81a103a206920bbcca11766316454c812b0e9904560038dc9002a00ac2df8e211842003e09a8080800f003c7558006818b102423a8f9515b21292003c007001e005410c80c502ee0454001819b034e16d4512819d00eb101c00187ed0832087c3b28f710df619ec8719203025e01d20d6c6fb0ea2438c1e4812f0a36472c6f141a780060514207819d881a37fa0cdc11502ee007c60a8003263600ac33784f708321d943a883c7079210a428d89e9205505de08a800303d205c62da8d42828b19bc4bd84d3083220943f6411d8b6a2fba08ad38d080e024423783ff0ac6295432d90bf212617ca062c219002a001c0628115023a37f451591f309ca1d9c379876107860fac90080fb1eca10fc2aa8462823b04fc2d5877d182504562df83c31a82033e09f811c818b003c0039363018a16fc60880cf027e3802067c40f019d031600380152442021e6a0877d17bd001e0078eab000d020e27f846f1dd6066a003c00f002a086404380830306000c0b28007018a04542da8c7723e613943b287ed0df6087c8718f71025e19ec6554115800616d465e40c5805601240a281a7043e3ee43b481390792146ca2680c51e4e07ba062c0030b6a072a003c183000605940dc824b018a070c0c1800302ca01240d38fb9027229f40dc85b5000e3c9c67040c58306000c2da8dfe81072ec404380830092303c8ce8bde8107021c0078015018a000c0bb84070092020c281866f262e069c7dc8171181d031600780870b7e312c0f9913f0272050c9e44087801e005404381831da6000c2da85c91c05021e5d88087002a00ac91f8bde810f16fc007801504320f0c1f58087182101366fc80031bf5003e0ce813f022a01340ce8015043241e4062802b001e08a48c5400f818a003ca36805f26d600ac83c8873010104560ce813f009a402400a804d033a04540e483c3043203ce9c680f300be45cc9b7825900be00ec06094af035e1b4a079c08f0076017c48680d101e606b480041c9822a01340ce8015143251b45f185af19d616bc0158081024e079c6ad4115809a51b4026900904320054026819d001e2864330802b022a444c2918d8a822b377c08a85af1a350456015807f88d60452007d14f001e4d5412e81571d520fcc49f939700fd06760ce81c90b7e073a0efc2012671072600a802b260a0674026801519260724001900903be3a5453e8db883bf) (ReplayFast.packedGroup 6 0x17243b187670ed61e4462892c50ec21c9c5eb8eb318961184231818b0d2a10a431081390dc64b0c8c283f51ab103360668007019f08fc75240cd804a000c6088c07000e02c4050805d181a0094001805907d20f8401c881321b214fc55683f724b603d428882190ca603341f4805903463d0c460944b122a041c8c640cd8d0614344ff40578a02284c1498056818f0ecc34a850116cd02c686b8006804b001c86b802480eb100457c406780fa1412012c5bf00ce38042df802500ce01d2056ca9f2616493a03ac5bb1ba5019e0638006804b088403380a10b7e00942da8d43000e179403a89c10852325c57e8dfe80eb04c402c83e9197e397419383e0804b001c2f2806702ca004c05085bf004a0fa402c81a300ca16d4626871917de313c4e0840308523b542928fd5135a1e443a08bd902662bec61540678b7e16d402685b50142350c05085bf0b6a019c00383e900b20f842228025034604c403a84030efe1f6452a4075814216fc2da8067000e179465f80ad00ea087c0ea40ad800e179405085bf0b6a32fc2088067290a370a033c0070026179401283e900b2068c03283cb0e322fbc6278067149e4bac3c88bd881434094003407980b20fa47f0407782f6204a03ac00707d2016401c820d213e497c0ec80d525560fdc961405d89d213dc5f4401387d20164409808f1cca4854985881d019a43d4752400f8b3a0ffa006c43714bd001e00385c70019001e003805c801b003c006946d002501ae0358c4480df11d404980c10082439c95a94af1e221a1c16f405d96ee000c0038b790b76054c001800716f216ec00940078b9a001a00ac2790502145c79e4013802600340078007002a01740378b2329062c8c33d823d00ea000c7b8876523e62e8420785b9083226645d140758cf608f45ac840d1ee21d944d3406f800e2c8c00a8007001e0034009805d00de045408d84f5002901be283806f165610b45968003166208f42dc81fb166619241d4812080df00bc001806f00ee2e6c2dc807480ef00bc8978131081e01da03acb97173a21c498e406f96ae501c5ae405d802600340078007002a0174037807503062c7c5978b1b08224c4c3b287630ea239c47468899288e00040569139027201e203ac06f027e01d40cb877d16b603cc3b286fb24064d8c5a340799e4e2c72037c0031da601e202ec00700260054007805d023613a403780a103062c7c58d89330e86414c58e40a18956003418a800f002a0f0c10c938d00be059c13080bb07d648041538445098e19e41d082af13de280407289d480df046c050847b17c63f0c09c806e814301d4486819702721df45ad90fb169d0176001805d08f62f8c7e1813916e601be087874316350176001805d16ae2cac5a68b9b228e480a02ec00300ba2d1c235806f024e1edc58f406f821e01bc58d405d80060f0c02f9173121a0fac1a383e1230e111433c926b00b901f611e8017841e051a009c00d001e51b4006800f000e005400980170006489c0684017802e489c03a4017847a489c00b867b16264cec0b2807d0eca1d447b8933101ee2c8200bd151047a0e9c10783c307d6051c9c38eda8027086400a8007001e003400980a10006005c06840a1802e034433d933b047a24dc0b28b4700fa1d943b187511ee239c4a4f8b1b032a2cb203ec5b508322e842718ba8802f0f0c91080ce8027003c0038015014200340078007002a086400b807501224e3402f835b150e01f444c823504160ab4009926280fb4884084807d0161037e08282af233239ec06d407d80624b7c88987650a461bec5648b2e802f00340078007002a005c5a38b23047a00bc2da8b9b16d229ec7818cec802f001c00a85b5002d01d60c18b31030616bc597401780622cc45cd8b51025601d2006c0df1d5603b4001800d002e003c003801500fa2c8c0a7805f04c2519408b8b23000604bc87186fb0eca1df475640ed800e2db400a8007002e03b45a98b23025e438c37d87650b6a47cc5d040ed801a037c0078007002a2f8c068840708ea2852006c0df1d5603b4006800f000e00540a78b2281db001c076400d801e001c00a80a1001901f6a308b26801b005c0038015001a037c0038015078608640788b890b5601f46f040f181be005c0078007002a08641e1807d032e03c487186fb0eca1df4079407da71a01f2079cba525ce2d6a06fc00716e6051409b8017001e001c00a80df027e03cc5a98113277e200a089c00316721044099817d02822dd2079c015000e003c09b80df027e1e3409c87431671037e0a28137002e003c0038015043203cc5a981770226037c5d28b89149629245d081d71681037e1e085af01bd044e10c8015002e04dc0a2847b0f1a431c0b1830d0f1a030401d83c30bbe245c089417d89e244dc3b2876b1e5e1d44393818b01f2252c2148385078e2cfc000879882ef05140a9d079001d03ce1e1805f26d640240794145800e05145b9414f8006060a0a2c017000e00540a28b55164e00bca228080828b005c0038b5316460054099878481bf037c59f4137800e2dcc0038b47000e003c00b813716a61d6c59c4137827e03b2006cb53168e2c8c5bc800d16e9046e595877d1731028600180a0822f000c58f81158efa2d6a06fc5af01bd043e2da8b9b16821eac5ae4109965a47a45cf40f7946224b203cc5c90b6a))) (q (q (ReplayFast.packedGroup 6 0x86c0188027080210dc20b930921ba00442d5821d02de0884080806b026d088621b84012612041a10ec1bf26460492008d0dd086e1004984804301d604740a1883b01f2036406d86a505e2115426985030022039a10dd0d70041084e0e491e9032908460e091e90211082e2d5817c840f16ac0e0409f8466027a102c4f926b107f64b69334802f19ec20383a921e6005a0fdc10f03fa026a000c001060507de0008eca83eb000468541f3800225520f8c001238107be0008f8083db000451f41eb800239420f4c0011529079e0008b0083cb00046ed41e1800230fa0ecc0011879075e0008b2883ab00045f341d180022c2a0e7c0011605072e0008aa2839300045c941c3800236c20e0c0011be106fe0008e4a8377000472941b9800235920d9c0011c3506b60008e0c8353000470b41a7800230e20d2c0011c89067e0008e48833b0004721419b800230ea0cbc001172106560008b8a82fb000471a417b800238c20bbc0011c6505c60008e3882db00046ae416b80022bc20b3c00115e505960008e3682c70004726415980022e520a9c0011c8d053e0008e548293000470c414780022b120a2c0011a0504de0008ce6824b000468641218002343a08ec00119b1046e0008d08822f0004688411580022d2a089c00119e1043e0008dcc821300046f24107800237ba080c0011be903de0008c9081eb00046f940f380022e3a078c00116f903b60008a4281d700046d740e7800236d206ac00116c503460008d2a813700046c14081800236b203fc00117f101ee0008db280df0004557406d800230b2035c4df0021013e00080251bd900c60008d3a804b3aac003402180022dc200ec0011bd9001e60580018b6a00042e680070bca0072000c5b502da173400085b5004210440188003004a05d404087ab009e13dc8f68ad70eca06fc21486fb1a2e4d9408090e2809f009404080310b6a0004035804f1da62222035c001005e16d40108411006215b4122800326261d940df86fb0ea2438c7dd9447025e10a4577806f1a01009601880030b6a001c012801b1aa10096010800700b2415403540018b9a00840188eb1004a00c400185b50042001c6118c35041a08e402c8001188e10b40368bef26261d6c3b28bd90ea2123c1e28537009b146c03d81da800300942da8031000630d45398021082215b4122806d17de4c4c3b287630ea239c403f851b078a0f24214800100de013203fc031000616d40108239289a464a03dc2f1133501b60368020803b00740184021804216d427b8031010201ec208800308321d943a885cd2662366203dc07f004201ec0988785004216d4208803100060094a428da880f701fc01880210822020403d801f09ee00bc01887eb0832087c3b28f710cde06b203dc07f010200bc2da80210062000c6dd807b262501fe003807f0061013e208803100060094713804f1c290086010806b8062000c0b8402180d61044010808101a216d4017800700361044018856d048a000c99885c90eb21d4c38187670136106410f84d301aa4c1472d40d58766450ca1582f881a300bc01880030b6a462c6dd4081804a0702010c4110102034401780070036104401880030b6a06e42e4821116320082068c031000606e46e3408180620094003801b000616d42e48fa51c8101ae0408031000e03442c7899300d503460188003023902060038031003601fe2c780030b6a304a035c031000617346a840318b9a16fc6e9800701a228d40c180e7000e034451a85bf00fe3294208806b00620254243943680ff03440038a35030600c62df8dd30b7e00c46f0946d00fd00c6035800701a228d42df80d502663254068842d0b7e24cc04087430e8200c409c8a1681ab001c0688a350b7e03545df8eab1971035606885bf26261d943a880d51d564cc46dc40d581a216fc9988bfe80d7001c0688a3501aa060c06a806b01cf402403fc5bf182101ae06a807f28da001c0688a350b7e2fb45ff803101da01aa03fc0d501ce001c0688a350b7e03ac03f8c75260634c2073c5bf01ce2fb2076c5bf02d633ca03fc5bf1bc2034407380eb1d520fcc07680f1006201fc67440f18b7e3622076c0071f220094528829881d716fc0038f911bf1039e2df8de101a20914012800714e22ffc01880e7188a00d4081807f17ae454414c8f2928f2089493589170ffe466494882b5075e0c7a073c5bf000e040c8548cf281cb00cc92a40d58b7e001c00d8d4e81a300942df8de881631a5c48a40a180b21e4c019818502064304779406da846001a026d13917b1009602681e3004901760478405029101360038025000601342f2812480330e9c702810302b20064860404d800e2984026806d000e0fa401288130a7e000c01c897907e601742df813108224bac3c887b1225e04e40168fc319bd01b601280a10b7e01b2026c0250b7e1644058804c80c70e9c1cc84a900c619b429e40cd8276500a02ec025000602c4003805d28d216fc62284e90bca2efc10c83e900b20f84409843f0a7e02845f693130eb61d8c3b38bd7258a1d846258445019a118c07c909f103d03360018a710c42188c62883a910360c6a031c3a701cd006600c8ad080bb001c0669301041a009405080b104321794001805d0b7e31146f08bed14e22efc099841107d2016403183e1231a10fc07c80eb25d6) (ReplayFast.packedGroup 6 0xb410384070026005400885910432042404d85212102051c091812f026e07947708d6b047a196c00b8e7d0a1500b6103821b0042270402c8429005a03bc86c8812805b004c00a809b005a007409b84ed14f63a4496a40198a3652040264013802641ec00340138032004c008804f037205f45638126809f0064009804f00a22b1c08440518026013c07d8019000e028411b80a702f600ac028883b033a04e409d878d023502860248025010207f40bd404f8ab600640098011082e022c027816d07823f643a78e710e76119c2358cc521d23f0a00cc0070026004420b8119037203eca3481e5024e13b409980190142429409281390f1a06fa093c0250349046600384050026105c00a80fb28d2079402784ed0266006405090a50272042c346811d0f1a03aa085c653026613b401490850de23cbc0bc8485092902b66ec93a905ba0b2c08540a18e163ee200cc1270399005600880308027004c00a81d720f605a200ac011000e163ca368eab03ca005400c84ed02660704030c51d06c900662d581b8802b16ac0d24013804204242c88013000d004600a81ad085a0184056802f023205d405480950022120c00c8417003605240db813503ca00847ec8751113a141405041b7a0263fe208cc0ad0232009c024817501520254008804103ba00542418061035a3f643c28759026a1bdc0f2806928360adc07c8e80835b06b4056411982ea02a40568095002207cc01040ad800e01842db8118802b07c402780ad036e008400a810e83e300740548175009e02b40308095002208e449b806b03ba0fac4698623020106de02781ad82ea02a404a81f0815b05d4054804f012a08a2050c0271f3901860308095009e028405681ad036e072479f81b2836f0254027801902920f04045855b21a21d3c7ec8020835b018480481ac8293052479f8196835b02b403080a103820254027842d07820064045855b020e11a486882210e9e3f6406a40ad80c2006c804801b00c203940f28095009e028400c808b038210b41e0855b0ca602b407584d507e102b62919101045e0e22050c0611fce0422030c175015207740308273003602b4116804e80c3018408780a1078205d405481dd003206b40c1819b009e07642348fd90ab6150c3a741ad8426075a050c3c101520064050819b009e0764234855b0a861d3c4ee40a18306006a030c175015207740d6821100d900660db8273003201840508eb103f502860508020836f00640308119a0f2043a00cc061012a013c08c80a1036e3cfc00c41b78382018404a804f02320f0420b808b0ab608947ec874f0e7611ac0db803b22a2495408941b780c202540278119082e022c1e0855b044a3f643a7873b08d607943299151022640240db811d043e1bd2112c061014203c4112946d03c908960308095009e10b405091512012045406a812d031904660848fe700c100560178255082e005413640e381f20462030c1750152077405080610212038c79f802081c702840038061015a038c11381e526760072071c255082e09b401040ad84aa09cc20b8257044901860ba80a9000e096401781dd00220284071842d1f761d64381806114f64544089406182ea02a40ee80a1043200441f582450b2208e412d925f1056506c0568a9f0cca01841ef425b82ea02a40ee80a104b2001c00880e3085a3eec3ac870303ca04d4871424584b2001c05080a903060914078425982ea02a40f8c1dd0211028605481750452028400d418d845e0632059c415016501ae74f806a830f43740c340b7858e02da094c3c10cb103f602283d281c70424017841707d6038c07881a909fe3e740f88751080e3a540d940e38b22060c11c9151003a04dc23784ff2676038c0f280fd020204a42cd422d845a01b2114c01103e7508c00d41dd800e004420b81dd003608a4010802704b214bc0f98f3d123a1c1c07c86fb1e6a026409a81e484b3006c0108245882e091412a825784da092e11581c0848b16ac0d94229882e08a401380b503e63cf438486f3141640bc10181a88453006c079902f044907760038011008a081c2978239201e0914114904b0c5600840ee81350256090c0f241dd8b2218140fc81dd0a6e14ca122d02f0039090e0a38dd9026d08fe8a8812484430f0420b808b0ab60882116cf3f164508a6295843b25910046018809b000e004400d810f20ee1be47388fe50041089607880198b620722008c09b000e004410c822504520062081c18302110066081822d003248c408440198032059c2ea85f1085a148446d40198b2200841d380350032019c7d1422d83ca04d41168fa7021108a600382250432026c812802d082e08a4103823d047e080405589b50c0a1bc409c812b1e5e051c09b91511f86041c23390e126be1354547423fa04a0082114c1e51b2e1bf437980ab00410896008801c84431f14880421d8ca63ce4034420b804e454a0f8c02708de13fc7d78f9c803f006c01040118022120c027801f00ca0fac10581f101a248c40b6420b83ee411a0f8c4170136040c1058027040248c44da813903e23c9c0a2420b880e4cec98481e5085208b40b7cf070211040e0c1820a803f00c40088483009e007c00d819501e2419c06a401f8906013c0108103215205bc08190a9003e04020b7c1830b6605c2035ced7259a036a008c483009e)) (q (ReplayFast.packedGroup 6 0x51b40f28eab021200ce00e842d1fb21d54747815f020d00a61df821703ee2634011c51d032500460088fe70031004601480230022022c0198195032e03b40f680f3022a10b420a846909aa050c4ee851d02521d3c3aa855d0abe39c4736875f1d1e12dc25c84530fb630cc22092b90ca20e7405940338012006c00c80e503ca00740fa81090ca600cc024c12d026d00ce28e8222805b1a0ca64801c8053002400c80230042006c83e856f006601641f983f50f2622f4928944b0052141498682df0a821f7c05785a90686063a014c7a901621692011c0191f22008200cc01903b200a40048023003606cc0e482030092009c55086f10df6013c0d28a7b047d008e00c81d900520174004804f034a008c81281c880470024024802722a204940958a7b23ce181437e86ff038607e43798e8f00d203e479c80970c9207941cc8022803300a402b8019000e013c01680550b7a375a016c0090a023f440138049001201540d4811314f61bf437f86f31d1e01a410e80f924b2079200cc0570092013c003807700c6009c00c81e5000208cc04f801d19361c0437e86ff0ca61ce43798e8f00a23ce41f7811709d6261a00cc05700920174014804f000e01dc00c8063004e01d40168a7b02561bf437f86050de63a3c0fc8069270203e404b80e6805b00240f3802d00e601e2031c057009e00a4004806307320ecc25485ff1fa2009c0f280010d0a027c2b484790df23d0c4168e71238d018e0148063001101e60228219074e08d4a0d82b71c5a18ec33e853108763c8202bc009003e0084014805d0012015c2de810080ef00248a8802880af0864063806300ae0942027c02900ba091c00440298052070201bc01b01e100a605a8107005213542348007009e035c0f2805d0092009c4ba803700eb0064121811c806f00a426a8469000e013c06b81e5082a002410c805d0086030457d8fcd00ee509401b826d0df2094c738899f10f604e47e183f908fa168c057853f00e901de6ec9365056e08d44158793079e45fa03acfd51ed23c42014c01d000e086402e804f00ee01d403c81cf003200a4075407980ee01e420a80a90c3e0b7416b861903d207440b984370286188c4be897f08a2082a03cc219003200a408e8e73006d00a621b8fbf08023ea42948f6d094e00a40f288e304663d4464d80f9105d01d603a805c80ef002410c83b30a0650ac03a807700f2225400c80ea80ef006403b4079a3d6066438381e50df605fc01b4077912a0472027c05d009e008203ad0dd0011018626f89fc80bb0424030800700ba0704375809b004e0124020810f045648b47b58f0719361bf428d842901f21bcc3a993b515423d1c1278e9280c3002400f805d800e08440044055804e3ed4101827480a3009c32981bc809f01641f48a61200e0f8403c814d1cc1002601880090029013623a809307fe196c4b5400980060022023c42d0c16063406a403f8212182c010400983020022005c4e109da0672004c0091d56002a014c6af0ccd0026087801d001200a400583c3015200fc02389330249011ea3680330182011c23d900921ce047c18685d7122e3fac7b9403f89da51b40f2813300c100a600e8ac700410026004810e8047193c0dd40098012002c06781088017008c003400980120694004802303b205f40e480fb009210142768723024a51a40f28133214607140df40098046013408480090432008c010803f034e10140f3804928d201740f281c5010207bc08d8029045e080428f8e89027626d439486f107da002c523403f800e101401f804f080a13b407d804928d207940e2805102764ecc619405189da07a402e811d0a3e3a240bc86f08013008c028805501e6075c0f680ed028251a40f28133247200243ba8f5a80ab012496d87090de601540d384050d1a3a240404055a14a04cc0f29469000d01460cd819d032e1014a3481e502161a34075404f814a04cc11d81e4809b00440b2815903c2054c27680fb0022013c0b1804d0e460482026c40500220134042807a809f03ec20290a525de04cc01494690d1a35fa026d46902160792011c0230152060c08740238382013c0118109021e014402684ed041a463407c81370276074c38f80cc80a301341f48059034637640f2823300a23a4493d4023809e042401180750039008e0988023284a0272011c015006a1be4736807700b2204c29f90d9155a0fdc01180bd28e604da028c12f09da247c4b88384809f00840848027215a00740c390850de204dc37d9274806f509478c402d834a020400cc5e11f0e02aa00ac0f5002316dc00840139fce001a008c10f0022006400a80fb0026009c20b9153027600b409b401980320052016c027082e3a1200cc013215a007200bc4f909da067a008c0170042004400c8013002a4b5c08440198b56409c0e04011809a00740548013009e00b411c8185041a005400885910212006401b81e50cf63dc43b794291a260adc35788bb282214b42938429249603e407f820503a239fa01bc239030a08340098015025e42043a681470202146c214805525324a6c0ed810703560af485f9050803301642038239041a00dc04a866f289a00649c8858b0f2642042b2805105461b6a028c2390219013e00980a90ada040a026d0d7003900b60c1817c802f00b400b8013002a042496b801c802f) (q (ReplayFast.packedGroup 6 0x21c097943f1eb5000601f800102963d7c79280468003061c01f801b0006000200dc03d00321a0c0f2801b005a06ec0d2864f2155006e01f801909a6006c065402d8032143400c803d005a0792011cfe700a608dc83d803d03ca006402780550d06008a02ac03f007a4312027d07b0381008e02783bf004623da029c03f0cc23a9483d803d0032029c34181e520122f8c1df81c10a12032c0278023143900f601f803d00a63ef411d926080a7001c01f803d06c200fc01e82610006025400c85e500be519402a85090196014c08483eb010e1df4a35895280a700fc10c8261271a014c02f94650bca02b407080ee80ab00f401f826100be519401f80190a16000c2f2818700d604241f5877d037e01840dd403d807a0154020403d807e015c0a58047007a006403840579e4e011a02ac5bd0b6607aa020c019029e16ac0dd40338d2215a42d24019807e006409f80468033015c02a84d300b2061c084806300660794793813900823aac00c4041807e1794010877d037203ec097805c806700fc0318057030e042402c803d0bca468c00c877d037200fc01083eb276200cc02081c280c7051c10c804d880e013202cc187007e179401e8a0d043209844cf805300ae04240318059004203ec033800303b2034c03f8e8d0eb21bdca554067807e406c7ab4063807e015c506810900b20864130899f00a6000c01e85e500421df402f93e92036034c01981c280b3000c0434055807e17940c38055043209844cf8053007a017c9f4844b203617a48e88d1e80ab00fc01a805508ea015c01e82192632006402c81cb0372017c3be8109080245ec25284a10ce6197c335842f0be61454838908c80b300fc01e805508ea4c6401d80190bca008407d84e1030e3c9c9d1810902721aa402e812f00b2079202ecee3031501661d486730dc900ee01d81be80af00fc0a583b31ebe000428181a080ab468c0624053807e0b2416a815b116d006e0b080b904c2006a028c13f007d012e486803e807b2f8c01f403980be00fa01ac091007d00ce0ef932e805f06d401f4025a44200fa00dd44906f21d72009c0130035007675580468027179401f40118022008401f801d000628d40098108803b00940234011804200fc2f280090022079400e802f086e011c001824b021d00be10f803f021228d40018047271a043200ec021001210a400e8047086e05ba00ec021007e000c00e402981fa3ea40ae4011804200a4004843702123aac01f84290bca00440198006805300dc01f801d8bca02d2008c029000d002601c803f00a200e40848009002200fc51a801d018602f40258053012200d43f780550bca006c20380910062051c0038137005e3c2c083846f07fe424c82e401d8012012c01a803d00aa00fc2f2801b01b203e40088057146a00c407a8007026e480c09186ff1e6206440808a21020e104c00e405780720422025c009007e00e4008896b009500f601e803e80ab3aac023803f00720146001804b946a0422023c009002100e60048047007e17ac01c801107d20f441fa8a0f01d101260248909137a11744db40498092241c22b89b880931144227890a808f1004961403f801203da01ec5e5021d00568ac86ff1e62005201dc5ab02c500de0048003002100ce09783668057036406d80bf285d00a6113810e803b138409e90e30df21bfc3af8f312756432c3a6401181ee000600e8011000202dc486938d00be0864a36803b03ca00a47f380c11f161b4ca579009035d00a6014890d027241e42f28fe7026613b401f817d21f60492014c03128da079402f9079043217943308fe7229e0d6c804919909a60084014812d024a00cc0a2402983ea00a40238108805300ac0be401984120762000c011000e00a400084ed02620062000c001006100a62f28020802b13b47b04001a44e00dc01480010432024402f835b121a45cc157810501be036c90083e7079a167400a83fe80031b640009221000e07942f28021004e07d44868139020e03d420984d5007a15d4092403d8382156ca0f809e805300dc0218029007a08649aa8157220e02dc49f825d028e0b7a01ec3a7043201f4282919906b500a636c80370432488400081e501ea041c2098137028e024448680150272413c2ac85650ac61e9c7ea86f9204200a201bc03d006e0e9c024814b22a2019c0d04049806e0e9c10c804902ce01b40a2812b0096059411e807d041e14140bb878b232a05c2024c3a7085a001c09b859909a613548a68106807b0844003402b885a00ac8cb80a309aa194c0df40378db2000408485e500423f643aa8e8f25ca48840834029800e04dc9be809a803f089c91b401981f6456437f8f312809004600880f4802b017c9109173121a17b42618f8c802316dc0874009802a000c0e080191fce00a40f280090032004400f803d006e454400e8051021100de2048e07006e029c38286490ab2087c0b586f500dd00a600c803d003e0194a3683eb005100f600f80110032002401e915100923e5400e810903ca0146329813708d604b405140498032007c0288108806f023c204916a803f002401b8273003d00de00c8fe70012006401b821900224024a36808303ca454400e809b021210b4024818c802300647f3801080a300ac1208ced0eb21bdc7e480e31415013e3268653033d004600c801103c6) (ReplayFast.packedGroup 5 0x401b800f000a00440328007080e000c0a380431f7e1e1c0128016800f001c019800502ea004400c82530072008c02581470036042400481e5001617040ec400b870e054406e801e8013010c012801d25e5001e002820300210016002801327c100160028203004100160a38005146600bc00040058066001c00493e100260fac1158005005500260048043004a002c0a3800d005e00542e081c2802b10dc2008027008600947df80391f5200a444a85290a06181c0ff400d81a240bc018400980660034009800903aa4b74084400d87d60014016400b83620054010800d0016010c10a40158066004c86b81d520ce0422005c1b100ca00340128215001a00cc43a81470016022400a40339d5600dc00040318b8206e2016c01b021100ae00d817c805300d402d4001800202d2013c03510f10096517803e80472a1c01f401d806a52a200dc03f0002023200bc035207d00560008248801f0004087400d8002085a005c24d000300fc9c68001027e011c20382190bca06d4001c3eb000500162038003807e00d49008a5722e62434261800e800300340008025020d00060188001038216ac07a4001807e179401080fb0006070413080270002048c04c86ff1e6202e409c8015031606242698383000a002c00b80330d2a008c8bb8f4113e20202002c03f000607042f28021004e000409180990dfe3cc407d8261017204e40c584d30efa04243808739271a0864002801b0052010c00e4029801a070401180ea803b00d4200846f22d62a242ac81c680370704a128002800b00fc2008003024607042f28021004e026437f8f3101f606241c1818b09a6098437e86f30df239b43808739043201140148fa9126a33347b28529000a07e47b6811107de071c10f828c801b00fc10c80030382006c09f91e906b6011c00681650b5a00740b8400d803612ac01f813f008e02dc02f815504320d6c9c681c1000602540218105001a10dc7df94af284a42a40158e990d4a0944024401b8002006c0184023807e000c2f282310041006e00d803e8003000409b401d8a06466200dc00302461794010802708da3d8c09e80c8803345cc01f4003800e014400e40018046001c01f8001004600f40f280190bca0084013801b000600b40848087025e026437f8f31007604e40b0877d03763d6c0df403b807e00f40f2801b000600b401180010212021c09785e50042009c04c86fd0de6098496c80ba805b0d8401f401b8432051c023801b009a010200dc03f008e000402b814b0212051c0b081390bca00840138023007a079410c804d0076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30995 : (runProg 6 (evenMask 217) (s30995,get4 s30995 0) p30995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h52 h56 h72 h74 h78 h85 h99 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s30995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4302,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1005 52),(R Z5773 u36 36),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1936 101),Z6957,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2974 121),(R (R Z7630 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4793 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u56 Z1214 56),Z6146,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2325,(R Z7087 u104 104),Z2325,Z2325⟩,Z3207⟩,⟨⟨Z596,(R (R Z4903 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1469 u21 21),(R Z6608 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2471,Z7351,Z2471,Z2471⟩,Z3378⟩,⟨⟨Z789,Z5318,Z789,Z789⟩,⟨Z1603,Z6824,Z1603,Z1603⟩,⟨Z2798,(R (R Z7491 u21 21) u85 85),Z2798,Z2798⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4578 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z5851,Z1106,Z1106⟩,⟨(R u121 Z2102 121),Z6979,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3052,Z7675,Z3052,Z3052⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4819 u8 8) u72 72),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6304,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2377 u78 78),Z7112,(R Z2377 u78 78),(R Z2377 u78 78)⟩,Z3258⟩,⟨⟨Z670,(R Z5073 u78 78),Z670,Z670⟩,⟨Z1506,Z6717,Z1506,Z1506⟩,⟨(R u52 Z2557 52),Z7397,(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3471⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5410,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1643,Z6876,Z1643,Z1643⟩,⟨(R (R Z2853 u103 103) u120 120),Z7520,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R Z4753 u8 8) u72 72) u78 78),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1138,(R Z5998 u104 104),Z1138,Z1138⟩,⟨(R u44 Z2171 44),(R Z7015 u104 104),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z3144 121),Z7768,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R Z4852 u8 8) u72 72),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1377 27),(R (R Z6410 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,Z7172,Z2418,Z2418⟩,Z3277⟩,⟨⟨Z733,(R Z5115 u78 78),Z733,Z733⟩,⟨Z1528,Z6746,Z1528,Z1528⟩,⟨(R u99 Z2639 99),(R (R Z7420 u21 21) u85 85),(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3591⟩,⟨⟨Z914,Z5493,Z914,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6899,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7560,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4771 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1184,Z6062,Z1184,Z1184⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7065,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3188⟩,⟨⟨(R (R u74 Z511 74) u78 78),(R (R Z4875 u8 8) u72 72),(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R u27 Z1395 27),Z6494,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2442 44),Z7318,(R u44 Z2442 44),(R u44 Z2442 44)⟩,(R Z3311 u120 120)⟩,⟨⟨Z765,(R Z5171 u78 78),Z765,Z765⟩,⟨(R u27 Z1564 27),Z6795,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2729 101),(R Z7462 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3666⟩,⟨⟨Z934,Z5674,Z934,Z934⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6934,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u121 Z2936 121),(R (R Z7585 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4342,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1021,Z5789,Z1021,Z1021⟩,⟨(R u101 Z1940 101),(R (R Z6961 u21 21) u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2978 121),Z7638,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z4799 u8 8) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1232,(R (R Z6242 u21 21) u85 85),Z1232,Z1232⟩,⟨Z2345,Z7094,Z2345,Z2345⟩,Z3211⟩,⟨⟨Z608,Z4958,Z608,Z608⟩,⟨Z1483,(R Z6626 u104 104),Z1483,Z1483⟩,⟨(R Z2485 u104 104),(R Z7371 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3385⟩,⟨⟨(R Z798 u8 8),Z5361,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1621,Z6837,Z1621,Z1621⟩,⟨(R Z2802 u120 120),(R (R Z7498 u21 21) u85 85),(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4662,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1110,Z5866,Z1110,Z1110⟩,⟨Z2117,Z6986,Z2117,Z2117⟩,⟨(R Z3101 u108 108),Z7685,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z300,(R (R (R Z4828 u8 8) u36 36) u72 72),Z300,Z300⟩,⟨(R Z1330 u10 10),(R (R Z6350 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R Z2381 u78 78),Z7122,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3263⟩,⟨⟨Z679,(R Z5083 u78 78),Z679,Z679⟩,⟨Z1510,(R Z6723 u104 104),Z1510,Z1510⟩,⟨Z2577,Z7401,Z2577,Z2577⟩,Z3489⟩,⟨⟨(R u65 Z859 65),Z5432,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1647,Z6883,Z1647,Z1647⟩,⟨(R Z2858 u103 103),Z7529,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4758 u8 8) u36 36) u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1142 u85 85),Z6021,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u99 Z2214 99),Z7026,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨Z3158,(R Z7807 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1381 91),(R (R Z6428 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2429 u103 103),Z7297,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u56 Z3282 56)⟩,⟨⟨Z751,(R Z5127 u78 78),Z751,Z751⟩,⟨Z1539,Z6767,Z1539,Z1539⟩,⟨(R u52 Z2651 52),(R Z7426 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3616⟩,⟨⟨Z921,Z5586,Z921,Z921⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6919 u21 21) u85 85),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u56 (R u52 Z2876 52) 56),(R (R Z7567 u21 21) u85 85),(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4776 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R Z1196 u85 85),Z6078,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2278 37),(R (R Z7069 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3195⟩,⟨⟨(R u91 Z546 91),(R (R Z4883 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z6522,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2446 44),(R (R Z7329 u21 21) u85 85),(R u44 Z2446 44),(R u44 Z2446 44)⟩,(R Z3316 u120 120)⟩,⟨⟨Z771,(R Z5178 u78 78),Z771,Z771⟩,⟨(R u27 Z1571 27),Z6804,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 Z2740 101),Z7474,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3692⟩,⟨⟨(R u91 Z970 91),Z5693,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u99 Z1848 99),Z6940,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2940 121),(R (R Z7594 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4478,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z5805,Z1032,Z1032⟩,⟨(R u37 Z1962 37),(R (R Z6968 u21 21) u85 85),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2982 121),Z7647,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1251 u72 72) u120 120),Z6256,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2353 u38 38),(R (R (R Z7099 u21 21) u85 85) u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3239⟩,⟨⟨Z640,Z5026,Z640,Z640⟩,⟨(R Z1498 u85 85),Z6662,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2519 121),(R Z7376 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3443⟩,⟨⟨(R Z803 u8 8),(R Z5379 u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1629,(R Z6858 u104 104),Z1629,Z1629⟩,⟨Z2806,(R Z7504 u104 104),Z2806,Z2806⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4730,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,Z5956,Z1114,Z1114⟩,⟨(R u74 Z2150 74),Z6996,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z3112 57),(R Z7742 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z324 u8 8),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u74 Z1347 74),Z6380,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2392,Z7132,Z2392,Z2392⟩,Z3267⟩,⟨⟨Z686,(R Z5089 u78 78),Z686,Z686⟩,⟨Z1514,Z6729,Z1514,Z1514⟩,⟨Z2587,Z7408,Z2587,Z2587⟩,Z3546⟩,⟨⟨Z883,Z5462,Z883,Z883⟩,⟨Z1651,(R (R Z6888 u21 21) u85 85),Z1651,Z1651⟩,⟨(R u56 Z2863 56),(R Z7543 u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4762 u8 8) u72 72) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1146 u85 85),Z6040,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u44 Z2227 44),Z7035,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3175,(R Z7815 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u74 Z499 74),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1385 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2434 u103 103),(R (R Z7307 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3294⟩,⟨⟨Z755,(R Z5146 u78 78),Z755,Z755⟩,⟨(R Z1549 u78 78),Z6777,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7432,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩,Z3633⟩,⟨⟨Z926,Z5601,Z926,Z926⟩,⟨(R Z1760 u97 97),(R Z6924 u104 104),(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u57 Z2915 57),(R (R Z7573 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z4782 u8 8) u72 72),Z175,Z175⟩,⟨(R Z1200 u85 85),Z6092,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2307 101),(R Z7074 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3199⟩,⟨⟨(R u91 Z555 91),(R (R Z4888 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1424 91),(R Z6538 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2450,(R Z7335 u104 104),Z2450,Z2450⟩,Z3352⟩,⟨⟨Z775,(R Z5190 u78 78),Z775,Z775⟩,⟨(R u91 Z1585 91),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2766 56),Z7480,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3727⟩,⟨⟨(R u91 Z979 91),Z5735,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6946 u21 21) u85 85),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2944 121),(R (R (R Z7609 u21 21) u85 85) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4542,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1039 u116 116),Z5820,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6972,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7662 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4810 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6272,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,(R (R Z7106 u21 21) u85 85),Z2358,Z2358⟩,Z3247⟩,⟨⟨(R Z665 u78 78),(R Z5065 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1502,Z6712,Z1502,Z1502⟩,⟨(R Z2537 u97 97),Z7387,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3465⟩,⟨⟨Z822,Z5401,Z822,Z822⟩,⟨Z1636,Z6871,Z1636,Z1636⟩,⟨(R u56 Z2813 56),Z7510,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4744 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1134,Z5986,Z1134,Z1134⟩,⟨(R u74 Z2162 74),(R Z7010 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z3137 121),(R Z7747 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4846 u8 8) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,Z6396,Z1351,Z1351⟩,⟨Z2406,Z7160,Z2406,Z2406⟩,(R u56 Z3272 56)⟩,⟨⟨Z724,(R Z5099 u78 78),Z724,Z724⟩,⟨Z1518,(R (R Z6735 u21 21) u85 85),Z1518,Z1518⟩,⟨(R Z2591 u116 116),(R (R Z7413 u21 21) u85 85),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3570⟩,⟨⟨Z909,Z5478,Z909,Z909⟩,⟨Z1655,(R Z6893 u104 104),Z1655,Z1655⟩,⟨(R u56 Z2867 56),Z7554,(R u56 Z2867 56),(R u56 Z2867 56)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R (R Z4767 u8 8) u72 72) u78 78),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1180,(R (R Z6052 u21 21) u85 85),Z1180,Z1180⟩,⟨(R u44 Z2235 44),Z7056,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3182,Z7836,Z3182,Z3182⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),(R (R Z4869 u8 8) u72 72),(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨(R u91 Z1390 91),(R Z6462 u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2438,(R Z7312 u104 104),Z2438,Z2438⟩,Z3302⟩,⟨⟨Z760,(R (R Z5155 u36 36) u78 78),Z760,Z760⟩,⟨Z1553,Z6788,Z1553,Z1553⟩,⟨Z2700,Z7441,Z2700,Z2700⟩,Z3641⟩,⟨⟨Z930,Z5656,Z930,Z930⟩,⟨(R u99 Z1799 99),Z6930,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u121 Z2932 121),(R (R Z7578 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4150 u36 36) u78 78)⟩⟩,⟨⟨⟨Z183,(R (R Z4787 u8 8) u72 72),Z183,Z183⟩,⟨(R u56 Z1205 56),(R (R Z6118 u21 21) u85 85),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z2316 101),(R (R Z7082 u21 21) u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3203⟩,⟨⟨Z565,(R (R Z4895 u8 8) u72 72),Z565,Z565⟩,⟨(R u91 Z1428 91),Z6550,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),Z7341,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3372⟩,⟨⟨Z780,Z5221,Z780,Z780⟩,⟨(R u91 Z1592 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2784,Z7487,Z2784,Z2784⟩,Z3746⟩,⟨⟨Z989,Z5751,Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z6951 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2950 57),(R (R Z7620 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4314,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z1008 52),(R Z5774 u36 36),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1937 101),Z6958,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2975 121),(R (R Z7632 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z191,(R (R Z4794 u8 8) u72 72),Z191,Z191⟩,⟨(R u56 Z1216 56),Z6150,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2329,Z7089,Z2329,Z2329⟩,Z3208⟩,⟨⟨(R u74 Z602 74),(R Z4914 u78 78),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1470,(R Z6612 u104 104),Z1470,Z1470⟩,⟨Z2477,(R Z7354 u104 104),Z2477,Z2477⟩,Z3380⟩,⟨⟨Z790,Z5331,Z790,Z790⟩,⟨Z1606,Z6826,Z1606,Z1606⟩,⟨Z2799,(R (R (R Z7493 u21 21) u85 85) u104 104),Z2799,Z2799⟩,Z3757⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4610,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1107,Z5854,Z1107,Z1107⟩,⟨(R u121 Z2106 121),Z6980,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 (R u44 Z3069 44) 52),Z7676,(R u52 (R u44 Z3069 44) 52),(R u52 (R u44 Z3069 44) 52)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4824 u8 8) u72 72),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6320 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2378 u78 78),Z7113,(R Z2378 u78 78),(R Z2378 u78 78)⟩,Z3259⟩,⟨⟨Z673,(R Z5076 u78 78),Z673,Z673⟩,⟨Z1507,(R (R Z6718 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2560,(R (R Z7398 u21 21) u85 85),Z2560,Z2560⟩,Z3472⟩,⟨⟨(R Z828 u72 72),Z5411,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1644,Z6877,Z1644,Z1644⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7523 u104 104),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4755 u8 8) u72 72) u78 78),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1139,(R Z5999 u104 104),Z1139,Z1139⟩,⟨(R Z2196 u35 35),Z7022,(R Z2196 u35 35),(R Z2196 u35 35)⟩,⟨(R u121 Z3149 121),(R Z7803 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4856 u8 8) u72 72),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1378 91),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2421,Z7293,Z2421,Z2421⟩,(R u56 Z3279 56)⟩,⟨⟨Z739,(R Z5116 u78 78),Z739,Z739⟩,⟨Z1531,Z6764,Z1531,Z1531⟩,⟨(R Z2642 u116 116),(R (R Z7421 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3596⟩,⟨⟨Z916,Z5508,Z916,Z916⟩,⟨Z1712,Z6900,Z1712,Z1712⟩,⟨(R u56 Z2873 56),Z7564,(R u56 Z2873 56),(R u56 Z2873 56)⟩,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4772 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1193,Z6064,Z1193,Z1193⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7066,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3192⟩,⟨⟨(R u27 Z518 27),(R (R Z4876 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1396 27),Z6496,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2443,(R (R Z7320 u21 21) u85 85),Z2443,Z2443⟩,(R Z3312 u120 120)⟩,⟨⟨Z766,(R Z5172 u78 78),Z766,Z766⟩,⟨(R u27 Z1565 27),(R Z6798 u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2732 101),(R Z7463 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3689⟩,⟨⟨Z935,Z5675,Z935,Z935⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6935,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u121 Z2937 121),(R (R Z7587 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4362,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1026,Z5793,Z1026,Z1026⟩,⟨(R u101 Z1941 101),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2979 121),Z7640,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4800 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1238,(R (R Z6244 u21 21) u85 85),Z1238,Z1238⟩,⟨Z2348,(R (R Z7095 u21 21) u85 85),Z2348,Z2348⟩,Z3219⟩,⟨⟨(R Z616 u108 108),Z4963,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1494 u85 85),(R Z6628 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7372 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3386⟩,⟨⟨(R Z799 u8 8),(R Z5375 u36 36),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1622,(R Z6840 u104 104),Z1622,Z1622⟩,⟨(R Z2803 u120 120),(R (R Z7499 u21 21) u85 85),(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,Z5868,Z1111,Z1111⟩,⟨(R u44 Z2118 44),Z6990,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7691,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4831 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1331 u10 10),Z6356,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2382,Z7126,Z2382,Z2382⟩,Z3264⟩,⟨⟨Z680,(R Z5085 u78 78),Z680,Z680⟩,⟨Z1511,Z6725,Z1511,Z1511⟩,⟨Z2584,(R Z7403 u104 104),Z2584,Z2584⟩,Z3491⟩,⟨⟨(R u65 Z866 65),Z5441,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1648,Z6885,Z1648,Z1648⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7530,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4759 u8 8) u72 72) u78 78),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u85 85),Z6023,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2219 u108 108),Z7028,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3172,(R Z7809 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u74 Z488 74),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1382 91),(R (R Z6430 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2430 u103 103),(R Z7299 u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3283⟩,⟨⟨Z752,(R (R Z5128 u36 36) u78 78),Z752,Z752⟩,⟨Z1544,(R Z6771 u104 104),Z1544,Z1544⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7428,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩,Z3619⟩,⟨⟨Z922,Z5587,Z922,Z922⟩,⟨(R Z1737 u38 38),Z6920,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u56 (R u52 Z2877 52) 56),(R (R Z7568 u21 21) u85 85),(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩,(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R Z4777 u8 8) u72 72),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1197 u85 85),Z6080,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z2285 37),Z7070,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3196⟩,⟨⟨(R u91 Z548 91),(R (R Z4884 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1421 91),Z6524,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),(R (R Z7330 u21 21) u85 85),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3322⟩,⟨⟨Z772,(R Z5180 u78 78),Z772,Z772⟩,⟨(R u27 Z1572 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2748 u85 85),Z7476,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3696⟩,⟨⟨(R u91 Z971 91),Z5700,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6941,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2941 121),(R (R Z7595 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4502,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5808,Z1036,Z1036⟩,⟨(R u37 Z1972 37),(R (R Z6969 u21 21) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2998,Z7649,Z2998,Z2998⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4804 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z6262 u104 104),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2354 u38 38),(R (R Z7101 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3240⟩,⟨⟨Z643,Z5029,Z643,Z643⟩,⟨(R Z1499 u85 85),Z6666,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2523 121),Z7383,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3449⟩,⟨⟨Z809,Z5385,Z809,Z809⟩,⟨Z1630,(R Z6860 u104 104),Z1630,Z1630⟩,⟨(R u56 Z2808 56),Z7506,(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4733 u8 8) u72 72) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,Z5966,Z1115,Z1115⟩,⟨(R u74 Z2152 74),Z6998,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z3118 57),(R Z7743 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z326,(R (R Z4840 u8 8) u72 72),Z326,Z326⟩,⟨Z1348,Z6382,Z1348,Z1348⟩,⟨Z2401,Z7136,Z2401,Z2401⟩,Z3268⟩,⟨⟨Z687,(R Z5090 u78 78),Z687,Z687⟩,⟨Z1515,Z6730,Z1515,Z1515⟩,⟨(R Z2588 u116 116),Z7409,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3550⟩,⟨⟨Z896,(R Z5467 u36 36),Z896,Z896⟩,⟨Z1652,Z6889,Z1652,Z1652⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7544 u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4763 u8 8) u72 72) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,Z6044,Z1148,Z1148⟩,⟨(R u44 Z2229 44),Z7036,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z3178,(R Z7816 u104 104),Z3178,Z3178⟩⟩,⟨⟨(R u74 Z500 74),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1387 91),(R (R Z6448 u21 21) u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,Z7308,Z2435,Z2435⟩,Z3296⟩,⟨⟨Z757,(R (R Z5150 u36 36) u78 78),Z757,Z757⟩,⟨(R Z1550 u78 78),(R (R Z6780 u21 21) u85 85),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7434,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩,Z3635⟩,⟨⟨Z927,Z5606,Z927,Z927⟩,⟨(R Z1761 u97 97),Z6926,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u57 Z2929 57),(R (R Z7575 u21 21) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z4783 u8 8) u72 72),Z176,Z176⟩,⟨Z1201,Z6096,Z1201,Z1201⟩,⟨(R u101 Z2310 101),Z7077,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3200⟩,⟨⟨(R u91 Z557 91),(R (R Z4889 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1425 91),(R Z6540 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2451,Z7337,Z2451,Z2451⟩,Z3353⟩,⟨⟨Z776,Z5199,Z776,Z776⟩,⟨(R u91 Z1586 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u56 Z2768 56),Z7481,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3742⟩,⟨⟨(R u91 Z980 91),Z5736,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z6947,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2945 121),(R (R (R Z7610 u21 21) u85 85) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1040 u116 116),Z5837,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2093 121),(R Z6974 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7664 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4811 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6282,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2366,Z7107,Z2366,Z2366⟩,Z3251⟩,⟨⟨(R Z666 u78 78),(R Z5066 u78 78),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1503,Z6713,Z1503,Z1503⟩,⟨Z2541,Z7390,Z2541,Z2541⟩,Z3467⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z5403,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1640,Z6872,Z1640,Z1640⟩,⟨(R u56 Z2815 56),Z7512,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3874⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z4748 u8 8) u72 72),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1135,Z5988,Z1135,Z1135⟩,⟨(R u74 Z2163 74),(R Z7011 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z3138 121),Z7754,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4847 u8 8) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u74 Z1352 74),(R (R Z6402 u21 21) u85 85),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2409,Z7161,Z2409,Z2409⟩,(R u56 Z3273 56)⟩,⟨⟨Z726,(R Z5100 u78 78),Z726,Z726⟩,⟨Z1519,Z6737,Z1519,Z1519⟩,⟨Z2592,(R (R (R Z7415 u21 21) u85 85) u104 104),Z2592,Z2592⟩,Z3575⟩,⟨⟨Z910,Z5481,Z910,Z910⟩,⟨Z1656,Z6895,Z1656,Z1656⟩,⟨(R u56 Z2869 56),Z7555,(R u56 Z2869 56),(R u56 Z2869 56)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4768 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1181,Z6054,Z1181,Z1181⟩,⟨(R u44 Z2236 44),Z7057,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨Z3184,Z7842,Z3184,Z3184⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),(R (R Z4870 u8 8) u72 72),(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u91 Z1391 91),(R Z6464 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2439,Z7314,Z2439,Z2439⟩,Z3303⟩,⟨⟨Z761,(R Z5159 u78 78),Z761,Z761⟩,⟨(R u27 Z1554 27),Z6790,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2703 37),Z7442,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3661⟩,⟨⟨Z931,Z5661,Z931,Z931⟩,⟨(R u99 Z1801 99),Z6931,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u121 Z2933 121),(R (R (R Z7580 u21 21) u85 85) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4154 u78 78)⟩⟩,⟨⟨⟨Z187,(R (R Z4788 u8 8) u72 72),Z187,Z187⟩,⟨(R u56 Z1208 56),Z6126,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2317 101),Z7083,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3204⟩,⟨⟨(R u44 Z583 44),(R (R Z4896 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1429 91),Z6562,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,Z7343,Z2455,Z2455⟩,Z3373⟩,⟨⟨Z781,Z5279,Z781,Z781⟩,⟨(R u91 Z1596 91),Z6819,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2788,Z7488,Z2788,Z2788⟩,Z3749⟩,⟨⟨Z992,(R Z5754 u36 36),Z992,Z992⟩,⟨(R u101 Z1902 101),Z6953,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2952 57),(R (R Z7621 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4322,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1016,(R Z5776 u36 36),Z1016,Z1016⟩,⟨(R u101 Z1938 101),(R (R Z6959 u21 21) u85 85),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2976 121),Z7633,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4796 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u56 Z1219 56),Z6162,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2341,Z7090,Z2341,Z2341⟩,Z3209⟩,⟨⟨(R u74 Z603 74),(R Z4918 u78 78),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1476,(R Z6618 u104 104),Z1476,Z1476⟩,⟨(R (R Z2482 u104 104) u108 108),Z7356,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3382⟩,⟨⟨Z793,Z5338,Z793,Z793⟩,⟨Z1618,Z6833,Z1618,Z1618⟩,⟨(R Z2800 u120 120),(R (R Z7495 u21 21) u85 85),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4614,Z35,Z35⟩,⟨Z1108,Z5855,Z1108,Z1108⟩,⟨(R u121 Z2109 121),Z6981,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z3099 u108 108) u116 116),Z7679,(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4826 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1307,Z6328,Z1307,Z1307⟩,⟨(R Z2379 u78 78),Z7115,(R Z2379 u78 78),(R Z2379 u78 78)⟩,Z3260⟩,⟨⟨Z674,(R (R Z5078 u36 36) u78 78),Z674,Z674⟩,⟨Z1508,Z6719,Z1508,Z1508⟩,⟨Z2573,Z7399,Z2573,Z2573⟩,Z3473⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5417,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1645,Z6881,Z1645,Z1645⟩,⟨(R (R Z2856 u103 103) u120 120),Z7525,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4756 u8 8) u72 72) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z6006,Z1140,Z1140⟩,⟨(R u99 Z2207 99),Z7024,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z3150 121),(R Z7805 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4857 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2424,(R (R Z7294 u21 21) u85 85),Z2424,Z2424⟩,Z3280⟩,⟨⟨Z747,(R Z5124 u78 78),Z747,Z747⟩,⟨Z1533,Z6765,Z1533,Z1533⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7423,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩,Z3613⟩,⟨⟨Z918,Z5556,Z918,Z918⟩,⟨(R (R Z1733 u36 36) u38 38),Z6917,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u56 Z2874 56),Z7565,(R u56 Z2874 56),(R u56 Z2874 56)⟩,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4774 u8 8) u36 36) u72 72),Z141,Z141⟩,⟨Z1194,(R Z6070 u104 104),Z1194,Z1194⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7067,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3193⟩,⟨⟨(R u91 Z541 91),(R (R Z4880 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z6510,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2444,(R (R Z7321 u21 21) u85 85),Z2444,Z2444⟩,(R Z3314 u120 120)⟩,⟨⟨Z768,(R Z5175 u78 78),Z768,Z768⟩,⟨(R u27 Z1566 27),Z6801,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),(R Z7465 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3690⟩,⟨⟨(R u91 Z964 91),Z5677,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6936,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u121 Z2938 121),(R (R (R Z7589 u21 21) u85 85) u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1027,Z5796,Z1027,Z1027⟩,⟨(R u37 Z1960 37),(R (R Z6965 u21 21) u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2980 121),(R Z7644 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4801 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1249 u120 120),Z6252,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2350 u38 38),(R (R Z7096 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3233⟩,⟨⟨Z618,Z5021,Z618,Z618⟩,⟨(R Z1495 u85 85),Z6654,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7374 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3390⟩,⟨⟨(R Z801 u8 8),(R Z5376 u36 36),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1626,Z6843,Z1626,Z1626⟩,⟨Z2804,Z7501,Z2804,Z2804⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4722,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,Z5872,Z1112,Z1112⟩,⟨(R u44 Z2128 44),(R Z6993 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7720,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4836 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1344,Z6358,Z1344,Z1344⟩,⟨Z2388,(R Z7129 u104 104),Z2388,Z2388⟩,Z3265⟩,⟨⟨Z681,(R Z5086 u78 78),Z681,Z681⟩,⟨Z1512,Z6726,Z1512,Z1512⟩,⟨Z2585,Z7405,Z2585,Z2585⟩,Z3495⟩,⟨⟨(R u65 Z872 65),Z5443,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1649,Z6886,Z1649,Z1649⟩,⟨(R u56 Z2861 56),(R Z7540 u104 104),(R u56 Z2861 56),(R u56 Z2861 56)⟩,(R (R (R Z3978 u8 8) u72 72) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4760 u8 8) u72 72) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1144 u85 85),Z6030,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u44 Z2224 44),Z7029,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3173,(R Z7810 u104 104),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z489 74),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1383 91),(R (R Z6432 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2432 u103 103),Z7301,(R Z2432 u103 103),(R Z2432 u103 103)⟩,(R u56 Z3284 56)⟩,⟨⟨Z753,(R Z5135 u78 78),Z753,Z753⟩,⟨(R Z1547 u78 78),Z6773,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7429,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩,Z3620⟩,⟨⟨Z924,Z5591,Z924,Z924⟩,⟨Z1749,Z6921,Z1749,Z1749⟩,⟨(R u56 (R u52 Z2878 52) 56),(R (R (R Z7570 u21 21) u85 85) u104 104),(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩,(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4778 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1198 u85 85),Z6082,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u37 Z2291 37),Z7071,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3197⟩,⟨⟨(R u91 Z550 91),(R (R Z4886 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1422 91),Z6526,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),Z7332,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3339⟩,⟨⟨Z773,(R Z5181 u78 78),Z773,Z773⟩,⟨(R u91 Z1580 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,Z7477,Z2753,Z2753⟩,Z3724⟩,⟨⟨(R u91 Z973 91),Z5705,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1879 37),Z6943,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2942 121),(R (R (R Z7606 u21 21) u85 85) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1037 u116 116),Z5814,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1973 37),(R (R Z6970 u21 21) u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7650,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z247,(R (R Z4805 u8 8) u72 72),Z247,Z247⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z6264 u104 104),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2355 u38 38),(R (R Z7104 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3245⟩,⟨⟨Z644,Z5033,Z644,Z644⟩,⟨Z1500,Z6670,Z1500,Z1500⟩,⟨(R u121 Z2525 121),Z7385,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3456⟩,⟨⟨Z810,Z5388,Z810,Z810⟩,⟨Z1634,(R Z6861 u104 104),Z1634,Z1634⟩,⟨(R u56 Z2810 56),Z7507,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4734 u8 8) u72 72),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1132,(R (R Z5978 u21 21) u85 85),Z1132,Z1132⟩,⟨Z2160,Z6999,Z2160,Z2160⟩,⟨(R u121 Z3132 121),(R Z7745 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4842 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u74 Z1349 74),Z6390,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2403,(R Z7146 u104 104),Z2403,Z2403⟩,(R u56 Z3269 56)⟩,⟨⟨Z691,(R Z5091 u78 78),Z691,Z691⟩,⟨Z1516,Z6732,Z1516,Z1516⟩,⟨(R Z2589 u116 116),(R (R Z7411 u21 21) u85 85),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3566⟩,⟨⟨Z906,(R Z5470 u36 36),Z906,Z906⟩,⟨Z1653,Z6890,Z1653,Z1653⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z7545 u104 104),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4765 u8 8) u72 72) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z6048,Z1158,Z1158⟩,⟨(R u44 Z2230 44),Z7054,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3180,(R Z7817 u104 104),Z3180,Z3180⟩⟩,⟨⟨(R u74 Z501 74),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1388 91),Z6450,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2436 44),Z7309,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3297⟩,⟨⟨Z758,(R (R Z5151 u36 36) u78 78),Z758,Z758⟩,⟨(R Z1551 u78 78),Z6782,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u52 Z2662 52),Z7438,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3637⟩,⟨⟨Z928,(R Z5610 u36 36),Z928,Z928⟩,⟨(R Z1762 u97 97),Z6927,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u121 Z2930 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z181,(R (R Z4784 u8 8) u72 72),Z181,Z181⟩,⟨Z1202,Z6106,Z1202,Z1202⟩,⟨(R u101 Z2311 101),Z7079,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3201⟩,⟨⟨(R u91 Z558 91),(R (R Z4891 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1426 91),Z6546,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),Z7338,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3355⟩,⟨⟨Z777,Z5214,Z777,Z777⟩,⟨(R u91 Z1590 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2771,Z7482,Z2771,Z2771⟩,Z3743⟩,⟨⟨(R u91 Z982 91),Z5737,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),Z6948,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2947 57),(R (R (R Z7611 u21 21) u85 85) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1041 u116 116),Z5841,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u121 Z2096 121),Z6976,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4812 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6296,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2367,Z7108,Z2367,Z2367⟩,Z3252⟩,⟨⟨(R Z668 u78 78),(R Z5067 u78 78),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1504,Z6715,Z1504,Z1504⟩,⟨(R u52 Z2553 52),Z7395,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3469⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5405,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1641,Z6873,Z1641,Z1641⟩,⟨Z2845,Z7516,Z2845,Z2845⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4751 u8 8) u72 72) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1136,Z5990,Z1136,Z1136⟩,⟨(R Z2164 u108 108),(R Z7013 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z3142 121),Z7758,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z406,(R (R Z4848 u8 8) u72 72),Z406,Z406⟩,⟨(R u74 Z1353 74),(R (R Z6406 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2414,Z7165,Z2414,Z2414⟩,(R u56 Z3275 56)⟩,⟨⟨Z728,(R (R Z5105 u36 36) u78 78),Z728,Z728⟩,⟨Z1520,Z6743,Z1520,Z1520⟩,⟨(R Z2593 u116 116),(R (R Z7417 u21 21) u85 85),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3579⟩,⟨⟨Z911,Z5485,Z911,Z911⟩,⟨Z1657,Z6896,Z1657,Z1657⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7556,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4769 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1182,Z6056,Z1182,Z1182⟩,⟨(R u44 Z2239 44),Z7062,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3186,Z7846,Z3186,Z3186⟩⟩,⟨⟨(R u74 Z509 74),(R (R Z4871 u8 8) u72 72),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1392 91),Z6484,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2440 44),Z7315,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3306⟩,⟨⟨Z763,(R Z5162 u78 78),Z763,Z763⟩,⟨(R u27 Z1559 27),Z6791,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2706 37),(R Z7445 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3663⟩,⟨⟨Z932,(R Z5663 u36 36),Z932,Z932⟩,⟨(R u99 Z1811 99),Z6932,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u121 Z2934 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u56 Z1210 56),Z6128,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2320 101),Z7084,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨(R u74 Z592 74),(R (R Z4901 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1430 91),Z6566,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,Z7347,Z2464,Z2464⟩,Z3375⟩,⟨⟨Z784,Z5282,Z784,Z784⟩,⟨(R u91 Z1597 91),(R Z6821 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2796,(R (R Z7489 u21 21) u85 85),Z2796,Z2796⟩,Z3750⟩,⟨⟨Z1001,(R Z5771 u36 36),Z1001,Z1001⟩,⟨(R u101 Z1903 101),Z6954,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2953 57),(R (R Z7624 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4330 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1018,(R Z5780 u36 36),Z1018,Z1018⟩,⟨(R u101 Z1939 101),(R (R Z6960 u21 21) u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2977 121),Z7637,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4797 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1222 u8 8),Z6238,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2342,Z7093,Z2342,Z2342⟩,Z3210⟩,⟨⟨(R u74 Z605 74),Z4957,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1477,(R Z6622 u104 104),Z1477,Z1477⟩,⟨(R (R Z2483 u104 104) u108 108),Z7361,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3384⟩,⟨⟨Z796,Z5354,Z796,Z796⟩,⟨Z1620,Z6836,Z1620,Z1620⟩,⟨(R Z2801 u120 120),(R (R Z7496 u21 21) u85 85),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4638,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1109,Z5856,Z1109,Z1109⟩,⟨(R Z2112 u97 97),Z6982,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z3100 u116 116),Z7680,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4827 u8 8) u72 72),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1329,Z6340,Z1329,Z1329⟩,⟨(R Z2380 u78 78),Z7116,(R Z2380 u78 78),(R Z2380 u78 78)⟩,Z3262⟩,⟨⟨Z675,(R Z5082 u78 78),Z675,Z675⟩,⟨Z1509,Z6720,Z1509,Z1509⟩,⟨Z2574,Z7400,Z2574,Z2574⟩,Z3475⟩,⟨⟨Z830,Z5431,Z830,Z830⟩,⟨Z1646,Z6882,Z1646,Z1646⟩,⟨(R (R Z2857 u103 103) u120 120),Z7526,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3883⟩⟩,⟨⟨⟨Z88,(R (R (R Z4757 u8 8) u72 72) u78 78),Z88,Z88⟩,⟨Z1141,Z6010,Z1141,Z1141⟩,⟨(R u99 Z2211 99),Z7025,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨Z3155,(R Z7806 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4858 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1380 91),(R (R Z6426 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2427,Z7296,Z2427,Z2427⟩,(R u56 Z3281 56)⟩,⟨⟨Z750,(R Z5125 u78 78),Z750,Z750⟩,⟨Z1537,(R (R Z6766 u21 21) u85 85),Z1537,Z1537⟩,⟨(R u52 Z2649 52),Z7424,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3614⟩,⟨⟨Z920,Z5584,Z920,Z920⟩,⟨(R (R Z1734 u36 36) u38 38),Z6918,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u56 Z2875 56),Z7566,(R u56 Z2875 56),(R u56 Z2875 56)⟩,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4775 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1195 u85 85),(R Z6072 u104 104),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2276,Z7068,Z2276,Z2276⟩,Z3194⟩,⟨⟨(R u91 Z544 91),(R (R Z4882 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),Z6512,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2445,(R (R (R Z7324 u21 21) u85 85) u104 104),Z2445,Z2445⟩,(R Z3315 u120 120)⟩,⟨⟨Z770,(R Z5177 u78 78),Z770,Z770⟩,⟨(R u27 Z1570 27),Z6803,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2738 101),(R Z7467 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3691⟩,⟨⟨(R u91 Z967 91),Z5691,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),(R Z6938 u104 104),(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u121 Z2939 121),(R (R Z7591 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4474 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1029,Z5799,Z1029,Z1029⟩,⟨(R u37 Z1961 37),(R (R Z6966 u21 21) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2981 121),Z7646,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4802 u8 8) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R Z1250 u72 72) u120 120),Z6254,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2351 u38 38),(R (R Z7097 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3234⟩,⟨⟨Z621,Z5022,Z621,Z621⟩,⟨Z1496,Z6656,Z1496,Z1496⟩,⟨(R u121 Z2516 121),(R Z7375 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩,⟨⟨(R Z802 u8 8),(R Z5377 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1628,(R Z6857 u104 104),Z1628,Z1628⟩,⟨(R Z2805 u120 120),Z7502,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4726,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1113,Z5954,Z1113,Z1113⟩,⟨Z2148,Z6995,Z2148,Z2148⟩,⟨(R u57 Z3106 57),Z7721,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4838 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u74 Z1345 74),(R Z6370 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2389,Z7131,Z2389,Z2389⟩,(R u56 Z3266 56)⟩,⟨⟨Z685,(R Z5087 u78 78),Z685,Z685⟩,⟨Z1513,Z6728,Z1513,Z1513⟩,⟨Z2586,Z7406,Z2586,Z2586⟩,Z3542⟩,⟨⟨(R Z878 u85 85),Z5452,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,Z6887,Z1650,Z1650⟩,⟨(R u56 Z2862 56),(R Z7541 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z4761 u8 8) u72 72) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1145 u85 85),Z6038,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2226 44),Z7034,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3174,(R Z7811 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z495 74),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1384 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2433 u103 103),Z7304,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3293⟩,⟨⟨Z754,(R Z5136 u78 78),Z754,Z754⟩,⟨Z1548,Z6776,Z1548,Z1548⟩,⟨(R u52 Z2656 52),Z7431,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3632⟩,⟨⟨Z925,Z5596,Z925,Z925⟩,⟨Z1752,Z6922,Z1752,Z1752⟩,⟨(R u56 Z2879 56),(R (R Z7572 u21 21) u85 85),(R u56 Z2879 56),(R u56 Z2879 56)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4781 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1199,Z6084,Z1199,Z1199⟩,⟨(R u101 Z2304 101),Z7072,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3198⟩,⟨⟨(R u91 Z554 91),(R (R Z4887 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1423 91),Z6528,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z7333,Z2449,Z2449⟩,Z3351⟩,⟨⟨Z774,(R Z5184 u78 78),Z774,Z774⟩,⟨(R u91 Z1584 91),(R (R Z6808 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u56 Z2755 56),Z7478,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3726⟩,⟨⟨(R u91 Z977 91),(R Z5710 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),Z6944,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2943 121),(R (R (R Z7607 u21 21) u85 85) u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4526,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1038 u116 116),Z5815,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1974 37),Z6971,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z264,(R (R Z4806 u8 8) u72 72),Z264,Z264⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6270,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,(R (R Z7105 u21 21) u85 85),Z2356,Z2356⟩,Z3246⟩,⟨⟨Z656,Z5039,Z656,Z656⟩,⟨Z1501,Z6704,Z1501,Z1501⟩,⟨(R u121 Z2529 121),Z7386,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3458⟩,⟨⟨Z813,Z5389,Z813,Z813⟩,⟨Z1635,Z6869,Z1635,Z1635⟩,⟨(R u56 Z2811 56),Z7509,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4743 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,Z5982,Z1133,Z1133⟩,⟨(R u74 Z2161 74),Z7000,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z3136 121),(R Z7746 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4843 u8 8) u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u74 Z1350 74),Z6392,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2404,(R Z7151 u104 104),Z2404,Z2404⟩,Z3271⟩,⟨⟨(R Z694 u10 10),(R (R Z5092 u36 36) u78 78),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1517,Z6733,Z1517,Z1517⟩,⟨(R Z2590 u116 116),(R (R Z7412 u21 21) u85 85),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3569⟩,⟨⟨Z907,Z5473,Z907,Z907⟩,⟨Z1654,Z6891,Z1654,Z1654⟩,⟨(R u56 (R u52 Z2866 52) 56),Z7552,(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4766 u8 8) u72 72) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u21 21),(R (R Z6050 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 Z2233 44),(R (R Z7055 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z3181,Z7834,Z3181,Z3181⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R u91 Z1389 91),Z6452,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2437,Z7310,Z2437,Z2437⟩,Z3300⟩,⟨⟨Z759,(R (R Z5154 u36 36) u78 78),Z759,Z759⟩,⟨(R Z1552 u78 78),Z6787,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7439,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩,Z3639⟩,⟨⟨Z929,Z5636,Z929,Z929⟩,⟨(R Z1763 u97 97),Z6929,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u121 Z2931 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z182,(R (R Z4785 u8 8) u72 72),Z182,Z182⟩,⟨Z1203,Z6112,Z1203,Z1203⟩,⟨(R u101 Z2313 101),Z7080,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨Z560,(R (R Z4892 u8 8) u72 72),Z560,Z560⟩,⟨(R u91 Z1427 91),Z6548,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),Z7340,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3359⟩,⟨⟨Z778,Z5215,Z778,Z778⟩,⟨(R u91 Z1591 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2778 u38 38),Z7486,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3745⟩,⟨⟨Z985,Z5750,Z985,Z985⟩,⟨(R u101 Z1893 101),Z6949,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u57 Z2949 57),(R (R Z7618 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4562 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1095,Z5845,Z1095,Z1095⟩,⟨(R u121 Z2100 121),Z6977,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7673,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4814 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6298 u21 21) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,(R Z7110 u104 104),Z2376,Z2376⟩,Z3257⟩,⟨⟨(R Z669 u78 78),(R Z5072 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1505,Z6716,Z1505,Z1505⟩,⟨(R u52 Z2554 52),Z7396,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3470⟩,⟨⟨(R Z826 u78 78),Z5409,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1642,Z6875,Z1642,Z1642⟩,⟨Z2850,Z7519,Z2850,Z2850⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4752 u8 8) u72 72) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1137,(R Z5997 u104 104),Z1137,Z1137⟩,⟨Z2170,(R Z7014 u104 104),Z2170,Z2170⟩,⟨(R u121 Z3143 121),Z7762,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1355,(R (R Z6408 u21 21) u85 85),Z1355,Z1355⟩,⟨Z2415,Z7170,Z2415,Z2415⟩,Z3276⟩,⟨⟨Z729,(R Z5112 u78 78),Z729,Z729⟩,⟨Z1527,Z6745,Z1527,Z1527⟩,⟨(R u99 Z2632 99),(R (R Z7418 u21 21) u85 85),(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3589⟩,⟨⟨Z913,Z5487,Z913,Z913⟩,⟨Z1658,Z6898,Z1658,Z1658⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7558,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4770 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1183,Z6060,Z1183,Z1183⟩,⟨(R u44 Z2242 44),Z7063,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3187,Z7848,Z3187,Z3187⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),(R (R Z4874 u8 8) u72 72),(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R u91 Z1393 91),Z6490,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2441 44),Z7317,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3309⟩,⟨⟨Z764,(R Z5165 u78 78),Z764,Z764⟩,⟨(R u27 Z1560 27),(R (R Z6793 u21 21) u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2708 37),Z7447,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3665⟩,⟨⟨Z933,(R Z5670 u36 36),Z933,Z933⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R Z6933 u21 21) u85 85),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u121 Z2935 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z4162 u78 78)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4792 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1212,Z6130,Z1212,Z1212⟩,⟨(R u101 Z2322 101),Z7085,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨(R u74 Z593 74),(R (R Z4902 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1446,(R Z6606 u104 104),Z1446,Z1446⟩,⟨Z2465,Z7350,Z2465,Z2465⟩,Z3376⟩,⟨⟨Z787,Z5289,Z787,Z787⟩,⟨(R u91 Z1598 91),Z6823,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2797,(R (R Z7490 u21 21) u85 85),Z2797,Z2797⟩,Z3752⟩,⟨⟨(R u52 Z1002 52),(R Z5772 u36 36),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u103 103),Z6956,(R (R u101 (R Z1904 u97 97) 101) u103 103),(R (R u101 (R Z1904 u97 97) 101) u103 103)⟩,⟨(R u121 Z2973 121),(R (R Z7625 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z4286⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30995 ok30995)
