import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s27357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 33538124898341) (lf 9372026945722454507560) (lf 33538124898341) (lf 33538124898341)) (node (lf 1108003719927611542) (lf 8560289126291302236172) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13577380161132323242064)) (node (node (lf 11610988677) (lf 1144019867797536832) (lf 11610988677) (lf 11610988677)) (node (lf 1564823) (lf 1080987069293920352) (lf 1564823) (lf 1564823)) (node (lf 105785658228184424664186910) (lf 114354578341920) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 1153058410315284712)) (node (node (lf 120409073901723) (lf 9297969744653746339864) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084401006900703232156) (lf 12013830180) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681061) (lf 140750776959046) (lf 130307497681061) (lf 130307497681061)) (lf 2105473)) (node (node (lf 10625756967207516225564) (lf 8855247889082935050268) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1794187) (lf 114354578259976) (lf 1794187) (lf 1794187)) (lf 16846266603) (lf 3277077))) (node (node (node (lf 1335429) (lf 3309929) (lf 1335429) (lf 1335429)) (node (lf 129754989961380) (lf 9371810775139363586092) (lf 129754989961380) (lf 129754989961380)) (node (lf 1794139) (lf 90169483231246) (lf 1794139) (lf 1794139)) (lf 1153054011597586640)) (node (node (lf 1704078) (lf 7822122132363240767512) (lf 1704078) (lf 1704078)) (node (lf 12953526441) (lf 9372026976508780085344) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 1071971067906097184) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 17114816699)) (node (node (lf 2214830093) (lf 7896161310237346398232) (lf 2214830093) (lf 2214830093)) (node (lf 12953575583) (lf 16577691740) (lf 12953575583) (lf 12953575583)) (node (lf 128108608643271) (lf 129757942218856) (lf 128108608643271) (lf 128108608643271)) (lf 70926889394241)) (node (node (lf 88255274414891845003001860) (lf 8855464061865049227292) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027448463) (lf 14764703752) (lf 14027448463) (lf 14027448463)) (lf 130307900350637) (lf 3195173))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 130854635823246) (lf 9372062976718496792620) (lf 130854635823246) (lf 130854635823246)) (node (lf 1810525) (lf 8191246159524894654478) (lf 1810525) (lf 1810525)) (lf 1859763)) (node (node (lf 1237015) (lf 900812294651707416) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 135800692178952) (lf 1548349) (lf 1548349)) (node (lf 70925010313249) (lf 130852890460196) (lf 70925010313249) (lf 70925010313249)) (lf 139105067180221)) (node (node (lf 1302559) (lf 8855464059666025971736) (lf 1302559) (lf 1302559)) (node (lf 15369674953) (lf 1044949474772582480) (lf 15369674953) (lf 15369674953)) (node (lf 66527500754985) (lf 9445732885811436437596) (lf 66527500754985) (lf 66527500754985)) (lf 9482770506747171700960)) (node (node (lf 3154452519) (lf 8486276985408123666472) (lf 3154452519) (lf 3154452519)) (node (lf 15101206735) (lf 639588115048153100) (lf 15101206735) (lf 15101206735)) (lf 110621361578709332567638062) (lf 3391797))) (node (node (node (lf 1188963496369373188) (lf 864774700667502616) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702859460773) (lf 9298023806540972556346) (lf 134702859460773) (lf 134702859460773)) (node (lf 123709890928797) (lf 108861986488346) (lf 123709890928797) (lf 123709890928797)) (lf 16443416757)) (node (node (lf 12349284502) (lf 8264916047727113371672) (lf 12349284502) (lf 12349284502)) (node (lf 95507501207548606221221916) (lf 999897532962947084) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 990906273405468714) (lf 15772459235) (lf 15772459235)) (lf 9335178535360133824700)) (node (node (lf 999886538786652302) (lf 6862945485923151052828) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1035945575462789254) (lf 9529573384) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 132506789388457) (lf 3326217)) (node (node (lf 57727112224777) (lf 7896161319033439420456) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852499029) (lf 8191093036038052151308) (lf 7852499029) (lf 7852499029)) (lf 9372026984762366017710) (lf 3260743)))) (node (node (node (node (lf 548869) (lf 3244381) (lf 548869) (lf 548869)) (node (lf 59927477723179) (lf 6862999537914772619308) (lf 59927477723179) (lf 59927477723179)) (node (lf 5839167513) (lf 6936669404126758780942) (lf 5839167513) (lf 5839167513)) (lf 132507192107217)) (node (node (lf 9961593097067773902854) (lf 1117015862219309152) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 2023575) (lf 1117018065336205412) (lf 2023575) (lf 2023575)) (node (lf 140202833862871) (lf 13959299104) (lf 140202833862871) (lf 140202833862871)) (lf 1153058410315186360)) (node (node (lf 8043618171440365453450) (lf 7822284261949826400280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 1112503468176310308) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132901) (lf 129756331606096) (lf 130307766132901) (lf 130307766132901)) (lf 70927023841345)) (node (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 6376005711) (lf 129749620097032) (lf 6376005711) (lf 6376005711)) (lf 1941613) (lf 3195163))) (node (node (node (lf 1204363) (lf 3309933) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1080973873275338796) (lf 1433647) (lf 1433647)) (node (lf 6241869851) (lf 936826793187688462) (lf 6241869851) (lf 6241869851)) (lf 2056437)) (node (node (lf 221203) (lf 9150287705672744402968) (lf 221203) (lf 221203)) (node (lf 16711622809) (lf 8855473108646722584676) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 1044957166320730144) (lf 53332690051105) (lf 53332690051105)) (lf 2072701)) (node (node (lf 51131384602653) (lf 9150539907251877609496) (lf 51131384602653) (lf 51131384602653)) (node (lf 17114325179) (lf 16577708126) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 140753327095916) (lf 131407143526599) (lf 131407143526599)) (lf 70926084087873)) (node (node (lf 125905424130211) (lf 9372026939125384740892) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040845519) (lf 15972810760) (lf 16040845519) (lf 16040845519)) (lf 139104396091565) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3187075) (lf 1543577607) (lf 1543577607)) (node (lf 417827) (lf 1117002670428586030) (lf 417827) (lf 417827)) (node (lf 68725718556701) (lf 8560289127390813863950) (lf 68725718556701) (lf 68725718556701)) (lf 8121131061)) (node (node (lf 14429659287) (lf 8412471985918548705304) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311931) (lf 2023432) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010214945) (lf 9445624768634053771300) (lf 70925010214945) (lf 70925010214945)) (lf 141304224719037)) (node (node (lf 52229017165851) (lf 9150666008041444212760) (lf 52229017165851) (lf 52229017165851)) (node (lf 14228717700) (lf 76967961526280) (lf 14228717700) (lf 14228717700)) (lf 66528037642281) (lf 9482770504547611443392)) (node (node (lf 11745435815) (lf 8264952085320225423400) (lf 11745435815) (lf 11745435815)) (node (lf 16174948553) (lf 7674539165976971395084) (lf 16174948553) (lf 16174948553)) (lf 132507192090799) (lf 3522875))) (node (node (node (lf 106507) (lf 1008889885857701912) (lf 106507) (lf 106507)) (node (lf 1098979476296319140) (lf 9150593972437638709312) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008927827197329564) (lf 127553684439066) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 974935)) (node (node (lf 1507481) (lf 9150359763266782461976) (lf 1507481) (lf 1507481)) (node (lf 103916399599773) (lf 1112497969141694478) (lf 103916399599773) (lf 103916399599773)) (node (lf 15772442787) (lf 120958896275516) (lf 15772442787) (lf 15772442787)) (lf 115457138711704186634747966)) (node (node (lf 18144022470681) (lf 8264898035527627112476) (lf 18144022470681) (lf 18144022470681)) (node (lf 128107132035271) (lf 1071934784021839880) (lf 128107132035271) (lf 128107132035271)) (lf 9150666052579048063176) (lf 3260685)) (node (node (lf 101166412513444) (lf 8265105207707556298792) (lf 101166412513444) (lf 101166412513444)) (node (lf 14832804051) (lf 108861046964236) (lf 14832804051) (lf 14832804051)) (lf 9372022478413690945710) (lf 3195211)))) (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120967253) (lf 738668406630514702) (lf 8120967253) (lf 8120967253)) (lf 141303419347177)) (node (node (lf 11745222791) (lf 5829873772398985314328) (lf 11745222791) (lf 11745222791)) (node (lf 4362543145) (lf 1135039060915486832) (lf 4362543145) (lf 4362543145)) (node (lf 140202699612375) (lf 15838576672) (lf 140202699612375) (lf 140202699612375)) (lf 8523833451)) (node (node (lf 18143888236557) (lf 9298023787849274884120) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523358271) (lf 13288128563) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 127558113624156) (lf 134706081079461) (lf 134706081079461)) (lf 70927023743073)) (node (node (lf 29139809902627) (lf 1080973872201596956) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449731143) (lf 999889283538255880) (lf 7449731143) (lf 7449731143)) (lf 13429788193594314408036) (lf 3326235))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 8265096202707324796972) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846135515) (lf 120955809267726) (lf 16846135515) (lf 16846135515)) (lf 2056439)) (node (node (lf 945853788618670227) (lf 7084261376612771282968) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665770) (lf 9298276037806919712880) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329681) (lf 846766893926006820) (lf 70925010329681) (lf 70925010329681)) (lf 70926889361469)) (node (node (lf 103914386186381) (lf 9150548914451132366872) (lf 103914386186381) (lf 103914386186381)) (node (lf 70922862567457) (lf 15839158380) (lf 70922862567457) (lf 70922862567457)) (node (lf 9076843046387410583718) (lf 8781641079862801956934) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 141304358969569)) (node (node (lf 125906229502117) (lf 6346436652957855711262) (lf 125906229502117) (lf 125906229502117)) (node (lf 1513271053890756686) (lf 990900775847247880) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1135039063399415980) (lf 3244331))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 8265006135112823734324) (lf 1466531) (lf 1466531)) (node (lf 12839492372788973043740) (lf 10335027226) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16712114405)) (node (node (lf 14429642887) (lf 9297915701458217795608) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860077) (lf 135804584968200) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474257) (lf 9445732855025110859812) (lf 141302345474257) (lf 141302345474257)) (lf 139104664527069)) (node (node (lf 86441664369572064459407374) (lf 6641539521041959993372) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12027664488512300269574) (lf 891789696731021320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132506789404901) (lf 3227907)) (node (node (lf 15503515811) (lf 9150449844055423057960) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 738667307118886924) (lf 14698586323) (lf 14698586323)) (lf 140203907735727) (lf 3375425))) (node (node (node (lf 1155211) (lf 109961632899100) (lf 1155211) (lf 1155211)) (node (lf 1564857) (lf 9298239982621621616704) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 8117504225823265783834) (lf 1826911) (lf 1826911)) (lf 2023639)) (node (node (lf 85232590831888008332066826) (lf 8264925054926368129048) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 139101174472885) (lf 1062947927880466446) (lf 139101174472885) (lf 139101174472885)) (node (lf 59930430971941) (lf 130854501072956) (lf 59930430971941) (lf 59930430971941)) (lf 141304358985951)) (node (node (lf 53328528793625) (lf 9297915703657241051164) (lf 53328528793625) (lf 53328528793625)) (node (lf 876623) (lf 891797393312530440) (lf 876623) (lf 876623)) (lf 9150666052579047833768) (lf 3211535)) (node (node (lf 127555698237604) (lf 9371954888128416448552) (lf 127555698237604) (lf 127555698237604)) (node (lf 5839151175) (lf 127552744914956) (lf 5839151175) (lf 5839151175)) (lf 62129856946257) (lf 3178833)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 900825490133614636) (lf 130304812884133) (lf 130304812884133)) (node (lf 1549291054145634328) (lf 891790796242812942) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 1153054011731837160)) (node (node (lf 14026924173) (lf 6641530511643681980440) (lf 14026924173) (lf 14026924173)) (node (lf 12953526453) (lf 9150593983432754987092) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 990900775847247904) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 16980599003)) (node (node (lf 4093878299) (lf 1080973871933161496) (lf 4093878299) (lf 4093878299)) (node (lf 8523341871) (lf 13960110160) (lf 8523341871) (lf 8523341871)) (node (lf 1892455) (lf 127558247841886) (lf 1892455) (lf 1892455)) (lf 70926889590881)) (node (node (lf 55528894341157) (lf 8412724189696705167388) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731087) (lf 127550328487944) (lf 7449731087) (lf 7449731087)) (lf 13429788193594314358828) (lf 3211553))) (node (node (node (lf 106501) (lf 3391859) (lf 106501) (lf 106501)) (node (lf 131404458745999) (lf 9371954890327439704108) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070875) (lf 130851414065166) (lf 14967070875) (lf 14967070875)) (lf 2056419)) (node (node (lf 10182981059645553180690) (lf 8855148807692109463576) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 855787295844221082) (lf 98415686025224) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8657838173) (lf 120957285662756) (lf 8657838173) (lf 8657838173)) (lf 114852675792889672658288700)) (node (node (lf 103364630364300) (lf 9150593950447406153752) (lf 103364630364300) (lf 103364630364300)) (node (lf 140750441922744) (lf 16577839214) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500755045) (lf 9445732879214366670928) (lf 66527500755045) (lf 66527500755045)) (lf 141304224751809)) (node (node (lf 8412490009117514285188) (lf 6641602578033813061672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1513271053890756686) (lf 1062977062656868360) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 62129856897071) (lf 3440943))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 7852236853) (lf 8486511179185817124916) (lf 7852236853) (lf 7852236853)) (node (lf 139103053766869) (lf 7305649328194964455450) (lf 139103053766869) (lf 139103053766869)) (lf 16980549845)) (node (node (lf 2214797321) (lf 7084324427007554584600) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311925) (lf 140754065293320) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942032) (lf 14764703786) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872513900345131228)) (node (node (lf 122608365592731) (lf 8264852999531353325596) (lf 122608365592731) (lf 122608365592731)) (node (lf 127008023044231) (lf 1044912086343319560) (lf 127008023044231) (lf 127008023044231)) (lf 132506789404873) (lf 3211529)) (node (node (lf 1384489) (lf 1035937876733116456) (lf 1384489) (lf 1384489)) (node (lf 14698569875) (lf 990868890009731084) (lf 14698569875) (lf 14698569875)) (lf 140203773452495) (lf 3547567))) (node (node (node (lf 1206980094170578948) (lf 1116985075893731368) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564851) (lf 9372081002112122585152) (lf 1564851) (lf 1564851)) (node (lf 69825364451415) (lf 936838887815544864) (lf 69825364451415) (lf 69825364451415)) (lf 113643749955258445950943288)) (node (node (lf 102815008792731) (lf 900818891721572376) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996946589) (lf 16577151002) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132963) (lf 122059079008326) (lf 130307766132963) (lf 130307766132963)) (lf 9445881521099734106334)) (node (node (lf 53330676293661) (lf 9297933718055750565916) (lf 53330676293661) (lf 53330676293661)) (node (lf 12175328519692063621130) (lf 1062934181702746120) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 7315742763) (lf 3326223)) (node (node (lf 90068884532267570048622602) (lf 8855473075661373751336) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118211661586583) (lf 8117414146134136815628) (lf 118211661586583) (lf 118211661586583)) (lf 70926084186217) (lf 3293521))))) (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 9298275998224501112872) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568553853078) (lf 8707908114877520871436) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 13577380161132323209296)) (node (node (lf 11611119757) (lf 131954818244720) (lf 11611119757) (lf 11611119757)) (node (lf 2023615) (lf 1117015866312949856) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 120952453414944) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445854497302812360888)) (node (node (lf 6862900449933387776138) (lf 8264979098121896673304) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697964) (lf 16577232932) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 120960238452816) (lf 15369789605) (lf 15369789605)) (lf 70927023841401)) (node (node (lf 10625756967207516209176) (lf 7084387479601361141788) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1925259) (lf 120952453333000) (lf 1925259) (lf 1925259)) (lf 16040943843) (lf 3293461))) (node (node (node (lf 1138823) (lf 3178861) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 963880282963492908) (lf 129753983254668) (lf 129753983254668)) (node (lf 6376104027) (lf 7305649321597894688782) (lf 6376104027) (lf 6376104027)) (lf 958563)) (node (node (lf 1704076) (lf 8264843990133075312664) (lf 1704076) (lf 1704076)) (node (lf 16711688377) (lf 9298276029010826690656) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 1153035862406725664) (lf 1843297) (lf 1843297)) (lf 16846250171)) (node (node (lf 4093911069) (lf 8265096191712208519192) (lf 4093911069) (lf 4093911069)) (node (lf 17114341567) (lf 14898937907) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777095) (lf 130857453863016) (lf 131407277777095) (lf 131407277777095)) (lf 70926621089889)) (node (node (lf 88255274414894044026257412) (lf 9150611967044938924060) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14966972615) (lf 14898937864) (lf 14966972615) (lf 14966972615)) (lf 139104127639725) (lf 3227941))) (node (node (node (lf 1351813) (lf 3408249) (lf 1351813) (lf 1351813)) (node (lf 1071961176664227982) (lf 9372080991117006307372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057749) (lf 8117504219226196017166) (lf 68725987057749) (lf 68725987057749)) (lf 1728691)) (node (node (lf 2080563219) (lf 7822176175558769311768) (lf 2080563219) (lf 2080563219)) (node (lf 35738222026805) (lf 417800) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657838161) (lf 140748495257636) (lf 8657838161) (lf 8657838161)) (lf 139105067049149)) (node (node (lf 18144022454295) (lf 9150611964845915668504) (lf 18144022454295) (lf 18144022454295)) (node (lf 14295834757) (lf 1112516666208354398) (lf 14295834757) (lf 14295834757)) (node (lf 66528037642341) (lf 8707908158857985982556) (lf 66528037642341) (lf 66528037642341)) (lf 9482770506747171700928)) (node (node (lf 3154436131) (lf 8855211866882985787432) (lf 3154436131) (lf 3154436131)) (node (lf 16174948559) (lf 78074720927756) (lf 16174948559) (lf 16174948559)) (lf 110621361578709332299202606) (lf 3359031))) (node (node (node (lf 1188972292462395396) (lf 109961363873816) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 846777897163571364) (lf 1117002671636545600) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218653) (lf 114359544709146) (lf 139103322218653) (lf 139103322218653)) (lf 991351)) (node (node (lf 1253526) (lf 8412490000317058220056) (lf 1253526) (lf 1253526)) (node (lf 95509714830349899516968988) (lf 12013649934) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789603) (lf 999913472794427434) (lf 15369789603) (lf 15369789603)) (lf 9445872510601273245884)) (node (node (lf 999903581552459926) (lf 7084306414808068325404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035945575865442438) (lf 846754799297871880) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 136904835899593) (lf 3178765)) (node (node (lf 57728185999369) (lf 8265096200508301541416) (lf 57728185999369) (lf 57728185999369)) (node (lf 761941) (lf 9395585036) (lf 761941) (lf 761941)) (lf 8855513644349823500462) (lf 3293511)))) (node (node (node (node (lf 90119) (lf 3277149) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 7084360466799689891884) (lf 59926403964941) (lf 59926403964941)) (node (lf 8120967255) (lf 7305604285601620901902) (lf 8120967255) (lf 8120967255)) (lf 141303419363561)) (node (node (lf 9961593105863866925062) (lf 1144037459983581280) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9076653869361316282518) (lf 1080990367828803686) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025162911) (lf 14764703776) (lf 123710025162911) (lf 123710025162911)) (lf 2056315)) (node (node (lf 8043618172539877081226) (lf 8265006119719660945432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808193998979228) (lf 1466410) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 130855843250256) (lf 16443580645) (lf 16443580645)) (lf 70927023808625)) (node (node (lf 15235080355) (lf 9150449837458353291292) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 140746078552072) (lf 7449747535) (lf 7449747535)) (lf 68727060930661) (lf 3244315))) (node (node (node (lf 1335435) (lf 3342701) (lf 1335435) (lf 1335435)) (node (lf 61026049810471) (lf 1117002670294368300) (lf 61026049810471) (lf 61026049810471)) (node (lf 6376087579) (lf 103363622961166) (lf 6376087579) (lf 6376087579)) (lf 2007267)) (node (node (lf 679955) (lf 9297861658262689251352) (lf 679955) (lf 679955)) (node (lf 9150449853405299277976) (lf 9150621013826612281444) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338129) (lf 1153043558988234784) (lf 6510338129) (lf 6510338129)) (lf 68727732019293)) (node (node (lf 4093878285) (lf 9298113859841822457880) (lf 4093878285) (lf 4093878285)) (node (lf 17114325167) (lf 15570722920) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 140753461313646) (lf 131407143297191) (lf 131407143297191)) (lf 141304359002361)) (node (node (lf 125905692565667) (lf 9298275991627431346204) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972559) (lf 17180917768) (lf 14966972559) (lf 14966972559)) (lf 139104127590573) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 417811) (lf 7084387492795500675124) (lf 417811) (lf 417811)) (node (lf 12839492374438441861204) (lf 8707863079980758712334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8389566517)) (node (node (lf 10671546515) (lf 8486258962213521129496) (lf 10671546515) (lf 10671546515)) (node (lf 33539064504365) (lf 108863664209928) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212113) (lf 8191291207615796346916) (lf 123710025212113) (lf 123710025212113)) (lf 141304224653533)) (node (node (lf 52229017165839) (lf 9298239960631389061144) (lf 52229017165839) (lf 52229017165839)) (node (lf 15302459524) (lf 738667307118723080) (lf 15302459524) (lf 15302459524)) (lf 13282196226605860044900) (lf 9482761497348356702400)) (node (node (lf 11342766215) (lf 7084387486198430908456) (lf 11342766215) (lf 11342766215)) (node (lf 16175079633) (lf 8117261023746805940236) (lf 16175079633) (lf 16175079633)) (lf 140203907735783) (lf 3195197))) (node (node (node (lf 122891) (lf 1080947482781679640) (lf 122891) (lf 122891)) (node (lf 1098981675319574692) (lf 9298167925027583557696) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1135030266232520860) (lf 129752707727386) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2040055)) (node (node (lf 1269787) (lf 9297933715856727310360) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 999897533097164814) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 122058407919676) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 115457138711704186634616894)) (node (node (lf 35736342749213) (lf 8412471988117571960860) (lf 35736342749213) (lf 35736342749213)) (node (lf 15638077641) (lf 84664543035400) (lf 15638077641) (lf 15638077641)) (lf 9150666052579048063144) (lf 3293453)) (node (node (lf 1044936279962468516) (lf 9150548923247225389096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16443482325) (lf 114358605185036) (lf 16443482325) (lf 16443482325)) (lf 1974385) (lf 3244363)))) (node (node (node (node (lf 155659) (lf 3211615) (lf 155659) (lf 155659)) (node (lf 59927477723149) (lf 7084387488397454164012) (lf 59927477723149) (lf 59927477723149)) (node (lf 6510256153) (lf 78068144406542) (lf 6510256153) (lf 6510256153)) (lf 132507057856721)) (node (node (lf 11745353871) (lf 6198808653873847435288) (lf 11745353871) (lf 11745353871)) (node (lf 4362543129) (lf 1135043458961997944) (lf 4362543129) (lf 4362543129)) (node (lf 122610245099679) (lf 15972810784) (lf 122610245099679) (lf 122610245099679)) (lf 8523833403)) (node (node (lf 33537319477275) (lf 963880281621315608) (lf 33537319477275) (lf 33537319477275)) (node (lf 4228341807) (lf 13289021510) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 129757136912476) (lf 15906676901) (lf 15906676901)) (lf 70927023743041)) (node (node (lf 55528088969251) (lf 1117002669220626460) (lf 55528088969251) (lf 55528088969251)) (node (lf 5302181903) (lf 1062939679260966920) (lf 5302181903) (lf 5302181903)) (lf 13429734148749317144620) (lf 3440927))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (node (lf 61027123585039) (lf 9150539918246993887276) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832853147) (lf 122055320911886) (lf 14832853147) (lf 14832853147)) (lf 2023651)) (node (node (lf 3557007385) (lf 900806797093486616) (lf 3557007385) (lf 3557007385)) (node (lf 94905178124558541550665754) (lf 9372063014101892137072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332689952801) (lf 103365099356196) (lf 53332689952801) (lf 53332689952801)) (lf 68727329366109)) (node (node (lf 121506572230797) (lf 8412724187497681911832) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 15838666860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870067985174806694) (lf 8560289158177139441734) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 141304358904033)) (node (node (lf 125906229436549) (lf 6420223629252828135454) (lf 125906229436549) (lf 125906229436549)) (node (lf 184724396580942) (lf 999920069864292360) (lf 184724396580942) (lf 184724396580942)) (lf 1135037413930598572) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 8486367063997741006900) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 936833390257373210) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16712114389)) (node (node (lf 7895918115861830975622) (lf 9371702677753190219800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860061) (lf 127555362160648) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564942032) (lf 12616957994) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 139104664527037)) (node (node (lf 87421577519247) (lf 6862900449926877265948) (lf 87421577519247) (lf 87421577519247)) (node (lf 12027736546106338197510) (lf 936825693675814920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136904835916005) (lf 3318163)) (node (node (lf 11745419399) (lf 9371810772940340330536) (lf 11745419399) (lf 11745419399)) (node (lf 14295916691) (lf 9395503116) (lf 14295916691) (lf 14295916691)) (lf 140203773485287) (lf 3408193))) (node (node (node (lf 1171595) (lf 864777999202385950) (lf 1171595) (lf 1171595)) (node (lf 1515687) (lf 9372026958916594040896) (lf 1515687) (lf 1515687)) (node (lf 69825498701911) (lf 8560280126788628873242) (lf 69825498701911) (lf 69825498701911)) (lf 2039929)) (node (node (lf 85232590957989897477251082) (lf 8855220865286147522584) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557073053) (lf 1153019920428040206) (lf 106115557073053) (lf 106115557073053)) (node (lf 64328745918501) (lf 140750105870396) (lf 64328745918501) (lf 64328745918501)) (lf 141304358887647)) (node (node (lf 53330676293663) (lf 900814493943431196) (lf 53330676293663) (lf 53330676293663)) (node (lf 647179) (lf 990876586591076360) (lf 647179) (lf 647179)) (lf 9150666052578913616040) (lf 3244303)) (node (node (lf 32438747504683) (lf 8486529186987256873000) (lf 32438747504683) (lf 32438747504683)) (node (lf 6376054855) (lf 129751768203276) (lf 6376054855) (lf 6376054855)) (lf 70926084202601) (lf 3211601)))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900407449786155032) (lf 999877188910317582) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 1085498367919587536)) (node (node (lf 1163404) (lf 6862891440528599253016) (lf 1163404) (lf 1163404)) (node (lf 12416622761) (lf 9150593984532266614870) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 1044943972181000224) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 16980598971)) (node (node (lf 6241361947) (lf 1117002668952191000) (lf 6241361947) (lf 6241361947)) (node (lf 8523341855) (lf 16577593424) (lf 8523341855) (lf 8523341855)) (node (lf 61029942616135) (lf 129757271130206) (lf 61029942616135) (lf 61029942616135)) (lf 70926889590849)) (node (node (lf 88253503491431971867082756) (lf 9150593952646429409308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027448519) (lf 12616957960) (lf 14027448519) (lf 14027448519)) (lf 132507057873125) (lf 3244321))) (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (node (lf 104465350049934) (lf 9150666019036560490540) (lf 104465350049934) (lf 104465350049934)) (node (lf 14698569883) (lf 140747018862606) (lf 14698569883) (lf 14698569883)) (lf 2056403)) (node (node (lf 10182981059645284696068) (lf 6346436649659320827928) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1126004373065261234) (lf 98416625664008) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510321697) (lf 122056797306916) (lf 6510321697) (lf 6510321697)) (lf 141304224768221)) (node (node (lf 120956816408716) (lf 9298167903037351002136) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441906360) (lf 17181335680) (lf 140750441906360) (lf 140750441906360)) (node (lf 57731273498665) (lf 8707908152260916215888) (lf 57731273498665) (lf 57731273498665)) (lf 141303956250817)) (node (node (lf 8412526037914533249156) (lf 6862963506918730334248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 184725470445649) (lf 1071984262045827080) (lf 184725470445649) (lf 184725470445649)) (lf 69826572574767) (lf 3457327))) (node (node (node (lf 891803995751956615) (lf 702645106632753163) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93091568025198314593337380) (lf 8855473082258443518004) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510733455517) (lf 10335109146) (lf 121510733455517) (lf 121510733455517)) (lf 16980549813)) (node (node (lf 270361) (lf 900814493674995736) (lf 270361) (lf 270361)) (node (lf 68723839311917) (lf 12013633548) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668560) (lf 14898937898) (lf 140752589668560) (lf 140752589668560)) (lf 9445872513900345131196)) (node (node (lf 122606218043535) (lf 9371657643955939688476) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035945575865450695) (lf 693632409685573640) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 136904835915945) (lf 3227913)) (node (node (lf 22542605918217) (lf 1080973873006903336) (lf 22542605918217) (lf 22542605918217)) (node (lf 981902380739747986) (lf 999876089398689804) (lf 981902380739747986) (lf 981902380739747986)) (lf 140203773452463) (lf 3162439))) (node (node (node (lf 1206988890263601156) (lf 837768491234181172) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466535) (lf 1008923977697722454) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 990882084149297184) (lf 69825364418591) (lf 69825364418591)) (lf 141303956283625)) (node (node (lf 120407194837147) (lf 8264952076524132401176) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100905971885) (lf 1466400) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241507) (lf 127556637229126) (lf 15638241507) (lf 15638241507)) (lf 9445881521099734106302)) (node (node (lf 53330676293657) (lf 7084360458003596869660) (lf 53330676293657) (lf 53330676293657)) (node (lf 1794255) (lf 90162369658888) (lf 1794255) (lf 1794255)) (lf 7449960491) (lf 3178773)) (node (node (lf 90068884532266470469812234) (lf 9150620980841263448104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 122609976533143) (lf 8560181039900245147660) (lf 122609976533143) (lf 122609976533143)) (lf 62129722695761) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 9372080988917983051816) (lf 59926403964965) (lf 59926403964965)) (node (lf 6510272597) (lf 693632410088325134) (lf 6510272597) (lf 6510272597)) (lf 132507192107241)) (node (node (lf 774704907278172292) (lf 136352864755832) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1368215) (lf 1035953272043389028) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 12616957984) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153058410315284664)) (node (node (lf 8043492070650799079562) (lf 8855274908481676066840) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697948) (lf 1112497970618089508) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081112293) (lf 122059750096976) (lf 134706081112293) (lf 134706081112293)) (lf 70927023841393)) (node (node (lf 2885984291) (lf 8264979100320919928860) (lf 2885984291) (lf 2885984291)) (node (lf 128657491869834) (lf 122052099178504) (lf 128657491869834) (lf 128657491869834)) (lf 16846282987) (lf 3326229))) (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 129754989961356) (lf 1008916279237279788) (lf 129754989961356) (lf 129754989961356)) (node (lf 6241869907) (lf 8191093037137563779086) (lf 6241869907) (lf 6241869907)) (lf 111830139851395718072385586)) (node (node (lf 1204243) (lf 8412417942723020161048) (lf 1204243) (lf 1204243)) (node (lf 12416524441) (lf 9372063005305799114848) (lf 12416524441) (lf 12416524441)) (node (lf 6510338141) (lf 999920069864292384) (lf 6510338141) (lf 6510338141)) (lf 16846119099)) (node (node (lf 6241394717) (lf 8412670144302153367576) (lf 6241394717) (lf 6241394717)) (node (lf 12819325103) (lf 14899634270) (lf 12819325103) (lf 12819325103)) (node (lf 131407277777063) (lf 140753058660456) (lf 131407277777063) (lf 131407277777063)) (lf 70926621089857)) (node (node (lf 88255274414894044227608580) (lf 9150666010240467468316) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16040714439) (lf 15570108424) (lf 16040714439) (lf 16040714439)) (lf 139104396091621) (lf 3260709))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 1026930677881012270) (lf 434227) (lf 434227)) (node (lf 53332555767837) (lf 8781587005880947834894) (lf 53332555767837) (lf 53332555767837)) (lf 9224480056518695862450)) (node (node (lf 10268893331) (lf 7895963151853741735960) (lf 10268893331) (lf 10268893331)) (node (lf 35738222026797) (lf 1466376) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510223393) (lf 8117459195324550135844) (lf 6510223393) (lf 6510223393)) (lf 141304224719085)) (node (node (lf 18144022454287) (lf 8855473066865280729112) (lf 18144022454287) (lf 18144022454287)) (node (lf 15369576581) (lf 1153057309863182440) (lf 15369576581) (lf 15369576581)) (node (lf 62129454227497) (lf 8707908159957497610334) (lf 62129454227497) (lf 62129454227497)) (lf 9482770506747171569856)) (node (node (lf 88859811084653856798556166) (lf 7084360464600666636328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353737) (lf 693631310576697356) (lf 132506252353737) (lf 132506252353737)) (lf 132507192090855) (lf 3424567))) (node (node (node (lf 9740061028098481635332) (lf 1008889885857349643) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 9002857885867424759972) (lf 8265105220901695832128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139103053717661) (lf 120956614574106) (lf 139103053717661) (lf 139103053717661)) (lf 1040503)) (node (node (lf 12349284502) (lf 8486276976612030644248) (lf 12349284502) (lf 12349284502)) (node (lf 106115557187757) (lf 16577052686) (lf 106115557187757) (lf 106115557187757)) (node (lf 15772475619) (lf 108864268189756) (lf 15772475619) (lf 15772475619)) (lf 2089087)) (node (node (lf 999903581552459918) (lf 900812294920142876) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14027399367) (lf 999877188910170120) (lf 14027399367) (lf 14027399367)) (lf 128108474212521) (lf 3195149)) (node (node (lf 128104447402149) (lf 9150539916047970631720) (lf 128104447402149) (lf 128104447402149)) (node (lf 958549) (lf 999876089398771724) (lf 958549) (lf 958549)) (lf 9372026984762365821102) (lf 3342663)))) (node (node (node (node (lf 155655) (lf 3293533) (lf 155655) (lf 155655)) (node (lf 33538124849165) (lf 900818893063749676) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510272537) (lf 7674539167076483022862) (lf 6510272537) (lf 6510272537)) (lf 132507192074449)) (node (node (lf 9961593105864873598986) (lf 1117024658312331376) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362543157) (lf 1117019164847833190) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862863) (lf 14898937888) (lf 140202833862863) (lf 140202833862863)) (lf 8523849851)) (node (node (lf 1286173) (lf 8412580072309605793816) (lf 1286173) (lf 1286173)) (node (lf 4362592303) (lf 12617932860) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 140751448047696) (lf 15638241445) (lf 15638241445)) (lf 70927023808609)) (node (node (lf 1017911383462019235) (lf 9298023790048298139676) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5436465167) (lf 11006148616) (lf 5436465167) (lf 5436465167)) (lf 62129722662957) (lf 3277083))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 61027123585067) (lf 1135017068803883052) (lf 61027123585067) (lf 61027123585067)) (node (lf 14967087323) (lf 108861181181966) (lf 14967087323) (lf 14967087323)) (lf 2007251)) (node (node (lf 10403111059) (lf 9371648634557661675544) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 9150666049822886068324) (lf 1531963) (lf 1531963)) (node (lf 8657838175) (lf 1062977062656868384) (lf 8657838175) (lf 8657838175)) (lf 70926889492573)) (node (node (lf 6241361933) (lf 8265105198911463276568) (lf 6241361933) (lf 6241361933)) (node (lf 17114325151) (lf 16577790056) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394310) (lf 8781695117560772362300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 141304359002337)) (node (node (lf 125906229436579) (lf 9372062967922403770396) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714383) (lf 1044938474622779400) (lf 16040714383) (lf 16040714383)) (lf 1135039063399416036) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 1482931) (lf 8264979113515059462196) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 8707908115977032499214) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 7852433461)) (node (node (lf 14429642899) (lf 8855193843688383250456) (lf 14429642899) (lf 14429642899)) (node (lf 33539064504349) (lf 135802974158856) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490653) (lf 8707863092075386617892) (lf 141302345490653) (lf 141302345490653)) (lf 141304224653501)) (node (node (lf 52231030448159) (lf 9372026936926361485336) (lf 52231030448159) (lf 52231030448159)) (node (lf 15302557828) (lf 9395339272) (lf 15302557828) (lf 15302557828)) (lf 13282160193960349040680) (lf 3162371)) (node (node (lf 15503532199) (lf 900822191330246696) (lf 15503532199) (lf 15503532199)) (node (lf 1080987069898670280) (lf 8191048000041778364428) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192058031) (lf 3326269))) (node (node (node (lf 221195) (lf 1080947480969371672) (lf 221195) (lf 221195)) (node (lf 93696104730989123072213014) (lf 9371954901322555981888) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135028616763703452) (lf 130852219371546) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2089207)) (node (node (lf 50031738740763) (lf 9371720692151699734552) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021021) (lf 1112511163281424398) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 127555966140476) (lf 1876069) (lf 1876069)) (lf 115457138711701987074490430)) (node (node (lf 53328528793629) (lf 8855193845887406506012) (lf 53328528793629) (lf 53328528793629)) (node (lf 127557309112518) (lf 10334978056) (lf 127557309112518) (lf 127557309112518)) (lf 8855486620552901755048) (lf 3326221)) (node (node (lf 127554691580068) (lf 9150593959243499175976) (lf 127554691580068) (lf 127554691580068)) (node (lf 134155184283858) (lf 120955675049996) (lf 134155184283858) (lf 134155184283858)) (lf 62129856946281) (lf 3260747)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 11068532865973856010252) (lf 8264979109117012951084) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8120868889) (lf 9529720846) (lf 8120868889) (lf 8120868889)) (lf 141303419347153)) (node (node (lf 13892837519) (lf 6346382606463792283672) (lf 13892837519) (lf 13892837519)) (node (lf 8120705081) (lf 8265105231896812109908) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 17180917792) (lf 140202699579551) (lf 140202699579551)) (lf 17114833147)) (node (node (lf 51129505521691) (lf 1008916277895102488) (lf 51129505521691) (lf 51129505521691)) (node (lf 4228341791) (lf 13288529990) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 130856648556636) (lf 16443547813) (lf 16443547813)) (lf 70927023611969)) (node (node (lf 29140078370853) (lf 8265105201110486532124) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 1071946878649925640) (lf 7449862223) (lf 7449862223)) (lf 13429788193594314407980) (lf 3490079))) (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (node (lf 11142328850567594819598) (lf 8855446056262632734764) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14967070931) (lf 127552879132686) (lf 14967070931) (lf 14967070931)) (lf 2023635)) (node (node (lf 10182836931263069306884) (lf 7822131139562495524888) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 105016045559963) (lf 9372081028500401651824) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329633) (lf 108862657576996) (lf 70925010329633) (lf 70925010329633)) (lf 68726792364093)) (node (node (lf 121508719730843) (lf 8486511163792654336024) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115624304824) (lf 16577822828) (lf 106115624304824) (lf 106115624304824)) (node (lf 1908841) (lf 8191345275000580702288) (lf 1908841) (lf 1908841)) (lf 141304358904001)) (node (node (lf 6641602578041397330052) (lf 6862945487022662680606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 184725470322766) (lf 1044957166320730120) (lf 184725470322766) (lf 184725470322766)) (lf 1135039063399366828) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 4094107701) (lf 9298023803242437673012) (lf 4094107701) (lf 4094107701)) (node (lf 123709890978005) (lf 1044919782924877850) (lf 123709890978005) (lf 123709890978005)) (lf 16712114357)) (node (node (lf 1253401) (lf 6641602569237720039448) (lf 1253401) (lf 1253401)) (node (lf 35738221977645) (lf 135805256138760) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709958095056) (lf 13288128554) (lf 123709958095056) (lf 123709958095056)) (lf 139104664395965)) (node (node (lf 105014032031887) (lf 7084261378811794538524) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 990868890009567240) (lf 127008023060679) (lf 127008023060679)) (lf 128108608659657) (lf 3383707)) (node (node (lf 15503581351) (lf 1008916278968844328) (lf 15503581351) (lf 15503581351)) (node (lf 14698602707) (lf 846753699786391564) (lf 14698602707) (lf 14698602707)) (lf 131407411994799) (lf 3440961))) (node (node (node (lf 1269899) (lf 109961767116830) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 9298276011418640646208) (lf 1515671) (lf 1515671)) (node (lf 53332690001951) (lf 11006148640) (lf 53332690001951) (lf 53332690001951)) (lf 8658034793)) (node (node (lf 85232590957988797898440714) (lf 6862999526919656341528) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139101174472877) (lf 10335182874) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134568226422340206628) (lf 114362497499206) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304358887615)) (node (node (lf 35736342732825) (lf 8412490002516081475612) (lf 35736342732825) (lf 35736342732825)) (node (lf 745539) (lf 999883785980035080) (lf 745539) (lf 745539)) (lf 1925227) (lf 3260687)) (node (node (lf 90067113590792198824411146) (lf 8855464068462118993960) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5839052823) (lf 130851279847436) (lf 5839052823) (lf 5839052823)) (lf 62129856913489) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 130304812884109) (lf 9150449846254446313516) (lf 130304812884109) (lf 130304812884109)) (node (lf 1549304248956272664) (lf 1044913185855111182) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 1153054011731837136)) (node (node (lf 13959807116) (lf 7084252369413516525592) (lf 13959807116) (lf 13959807116)) (node (lf 12416622745) (lf 9150666047623862812768) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 990906273405468704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 17114816747)) (node (node (lf 51129237069837) (lf 1135017067461705752) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953575611) (lf 14765416540) (lf 12953575611) (lf 12953575611)) (node (lf 61029808365639) (lf 130856782774366) (lf 61029808365639) (lf 61029808365639)) (lf 70926889525345)) (node (node (lf 88255274414894044227608610) (lf 9298167905236374257692) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14966989007) (lf 13288128520) (lf 14966989007) (lf 14966989007)) (lf 132507057873069) (lf 3277089))) (node (node (node (lf 303109) (lf 3473779) (lf 303109) (lf 303109)) (node (lf 130854635823270) (lf 9372026947921477763116) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846119067) (lf 7305757407988951777294) (lf 16846119067) (lf 16846119067)) (lf 2056371)) (node (node (lf 10182981059645553131524) (lf 6641584554839210524696) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1126003273486450842) (lf 12012748808) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 127554355527716) (lf 70925010313297) (lf 70925010313297)) (lf 141304224768189)) (node (node (lf 120958896808090) (lf 9371954879332323426328) (lf 120958896808090) (lf 120958896808090)) (node (lf 581699) (lf 17181892736) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 8560289170271767347292) (lf 66528037642343) (lf 66528037642343)) (lf 141303956119745)) (node (node (lf 8412526040113556504708) (lf 900814494748737576) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 123709085573321) (lf 1153049056546455560) (lf 123709085573321) (lf 123709085573321)) (lf 110621361578709332567834702) (lf 3522863))) (node (node (node (lf 22541666164743) (lf 711652313336627224) (lf 22541666164743) (lf 22541666164743)) (node (lf 103916265447589) (lf 9298194940028278063156) (lf 103916265447589) (lf 103916265447589)) (node (lf 139103053766813) (lf 936833390257455130) (lf 139103053766813) (lf 139103053766813)) (lf 16443547861)) (node (node (lf 204809) (lf 7822194189957278826520) (lf 204809) (lf 204809)) (node (lf 68723839311901) (lf 16577036300) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589652176) (lf 15838576682) (lf 140752589652176) (lf 140752589652176)) (lf 9445872513900345000124)) (node (node (lf 122608365592719) (lf 6346436651858344083484) (lf 122608365592719) (lf 122608365592719)) (node (lf 963883583378350214) (lf 78067473170440) (lf 963883583378350214) (lf 963883583378350214)) (lf 136905372803301) (lf 3260681)) (node (node (lf 57727112241161) (lf 1117002670025932840) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 1044912086343483404) (lf 1744981) (lf 1744981)) (lf 140203773255855) (lf 3211591))) (node (node (node (lf 1206988891270258698) (lf 1008911878976176192) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466519) (lf 1080981571735781462) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 1153011673150554144) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141303956283577)) (node (node (lf 120409073885339) (lf 8412526029114077249560) (lf 120409073885339) (lf 120409073885339)) (node (lf 139100905971869) (lf 2023456) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425509) (lf 129755660517446) (lf 128108474425509) (lf 128108474425509)) (lf 9445881521099733975230)) (node (node (lf 10625612834976808796184) (lf 7896017197248293535772) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1925327) (lf 262152) (lf 1925327) (lf 1925327)) (lf 16040960235) (lf 3195157)) (node (node (lf 90068884532267569981440010) (lf 9150666016837537234984) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1108007568553951430) (lf 8191291194421656813580) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926084186193) (lf 3211609))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (node (lf 33538124898317) (lf 900815594528817196) (lf 33538124898317) (lf 33538124898317)) (node (lf 8120885333) (lf 84671925010446) (lf 8120885333) (lf 8120885333)) (lf 141303419363565)) (node (node (lf 1171471) (lf 1080987063388209219) (lf 1171471) (lf 1171471)) (node (lf 2023591) (lf 1080989268317175908) (lf 2023591) (lf 2023591)) (node (lf 140202833862875) (lf 13288128544) (lf 140202833862875) (lf 140202833862875)) (lf 1121531563521933496)) (node (node (lf 8043618172539944263818) (lf 900825488791437336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401632412) (lf 936847139790258212) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906709733) (lf 127557308317776) (lf 15906709733) (lf 15906709733)) (lf 70927023841377)) (node (node (lf 6644080675) (lf 7896071240443822080028) (lf 6644080675) (lf 6644080675)) (node (lf 5436465223) (lf 127550328406024) (lf 5436465223) (lf 5436465223)) (lf 1126030764565946594) (lf 3162395))) (node (node (node (lf 1335431) (lf 3260781) (lf 1335431) (lf 1335431)) (node (lf 1062952877763625100) (lf 1026930677746794540) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8255152219) (lf 9529802766) (lf 8255152219) (lf 8255152219)) (lf 2023669)) (node (node (lf 188435) (lf 8855139800492854706200) (lf 188435) (lf 188435)) (node (lf 16711622825) (lf 9372081019704308629600) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 1044956066809085984) (lf 53332690051153) (lf 53332690051153)) (lf 9372081034554964132026)) (node (node (lf 51129505521677) (lf 8855392002071987912728) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325087) (lf 14899142750) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 130857722298476) (lf 128108608413863) (lf 128108608413863)) (lf 70926620958785)) (node (node (lf 99517145063587) (lf 9298239962830412316700) (lf 99517145063587) (lf 99517145063587)) (node (lf 13893165199) (lf 15838576648) (lf 13893165199) (lf 13893165199)) (lf 132507057823917) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 483379) (lf 1035937877135769646) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 8560280120191559106574) (lf 68725987057693) (lf 68725987057693)) (lf 8121131109)) (node (node (lf 10268893319) (lf 8264898033328603856920) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026781) (lf 974856) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838113) (lf 8191246171619522560036) (lf 8657838113) (lf 8657838113)) (lf 141304224719069)) (node (node (lf 34636831121435) (lf 9150620972045170425880) (lf 34636831121435) (lf 34636831121435)) (node (lf 15302557896) (lf 693631310173929480) (lf 15302557896) (lf 15302557896)) (lf 66527500738601) (lf 9482770506746634698944)) (node (node (lf 11342766243) (lf 900818892795314216) (lf 11342766243) (lf 11342766243)) (node (lf 15101206729) (lf 84671790792716) (lf 15101206729) (lf 15101206729)) (lf 140203907735787) (lf 3359035))) (node (node (node (lf 1188972293469052932) (lf 1008889888743620632) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1098981675520925874) (lf 8855446067257749012544) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1135030266232520916) (lf 122056126218266) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 974951)) (node (node (lf 12349284502) (lf 8855211858086892765208) (lf 12349284502) (lf 12349284502)) (node (lf 106115557187741) (lf 891811142040076302) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 114361826410556) (lf 15504007331) (lf 15504007331)) (lf 70927023726687)) (node (node (lf 999903581552427150) (lf 7822176177757792567324) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15638012103) (lf 1062927584632881160) (lf 15638012103) (lf 15638012103)) (lf 132506789159081) (lf 3244301)) (node (node (lf 128105521160357) (lf 9298113868637915480104) (lf 128105521160357) (lf 128105521160357)) (node (lf 7852499029) (lf 103363488743436) (lf 7852499029) (lf 7852499029)) (lf 9372026984762097385646) (lf 3162443)))) (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 59927477723173) (lf 8264952087519248678956) (lf 59927477723173) (lf 59927477723173)) (node (lf 8120885273) (lf 8559982882616152113166) (lf 8120885273) (lf 8120885273)) (lf 141303419363537)) (node (node (lf 10671480967) (lf 1144050654123114616) (lf 10671480967) (lf 10671480967)) (node (lf 8120639541) (lf 1117024662405972080) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 15570108448) (lf 140202833862815) (lf 140202833862815)) (lf 8389615675)) (node (node (lf 2214830107) (lf 8855301930079440338968) (lf 2214830107) (lf 2214830107)) (node (lf 4362592287) (lf 16577429564) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 122060555403356) (lf 16443613413) (lf 16443613413)) (lf 70927023808577)) (node (node (lf 1351717) (lf 1008916278163537948) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 990882084149297160) (lf 6375989319) (lf 6375989319)) (lf 68727060930605) (lf 3293467))) (node (node (node (lf 729663413244969092) (lf 3309935) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 61026049810447) (lf 1144024268058640428) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832853203) (lf 114358739402766) (lf 14832853203) (lf 14832853203)) (lf 2007219)) (node (node (lf 14161240211) (lf 6346391613663047041048) (lf 14161240211) (lf 14161240211)) (node (lf 33539064422427) (lf 9150666050922397696102) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510338081) (lf 11006197796) (lf 6510338081) (lf 6510338081)) (lf 70926889492541)) (node (node (lf 6241624093) (lf 8855401009271242670104) (lf 6241624093) (lf 6241624093)) (node (lf 1581121) (lf 15838576691) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 8560280150977884684358) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304359002305)) (node (node (lf 125905692598437) (lf 9372080982320913285148) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712209) (lf 1071960072789655560) (lf 1712209) (lf 1712209)) (lf 1080994218402152620) (lf 3195179))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 1532083) (lf 9297996781644673400884) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 9445777878926756741134) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16980582645)) (node (node (lf 14429708439) (lf 9150341748868272947224) (lf 14429708439) (lf 14429708439)) (node (lf 68723570860085) (lf 122057803939848) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490641) (lf 8781650068370359042084) (lf 141302345490641) (lf 141302345490641)) (lf 141304224522429)) (node (node (lf 52228882915343) (lf 9298275989428408090648) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 846753699786227720) (lf 1630279) (lf 1630279)) (lf 13282196226605860028456) (lf 3195139)) (node (node (lf 11745419427) (lf 8265006128515753967656) (lf 11745419427) (lf 11745419427)) (node (lf 14430150867) (lf 8559982881516640485388) (lf 14430150867) (lf 14430150867)) (lf 140203907735759) (lf 3350935))) (node (node (node (lf 352267) (lf 774704907143184412) (lf 352267) (lf 352267)) (node (lf 1515699) (lf 9150666030031676768320) (lf 1515699) (lf 1515699)) (node (lf 1135030266232471708) (lf 140747824168986) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2023655)) (node (node (lf 85231410240267290920763402) (lf 900815593186639896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557138605) (lf 1044933529370951694) (lf 106115557138605) (lf 106115557138605)) (node (lf 59930162520101) (lf 129754989428796) (lf 59930162520101) (lf 59930162520101)) (lf 141304358985967)) (node (node (lf 35736342749209) (lf 9150341751067296202780) (lf 35736342749209) (lf 35736342749209)) (node (lf 745551) (lf 846761396367736840) (lf 745551) (lf 745551)) (lf 9150634525732254580904) (lf 3162383)) (node (node (lf 127555698237606) (lf 9298167911833444024360) (lf 127555698237606) (lf 127555698237606)) (node (lf 1761367) (lf 122055186694156) (lf 1761367) (lf 1761367)) (lf 70926084202605) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 9297996777246626889772) (lf 103915460010125) (lf 103915460010125)) (node (lf 8120967193) (lf 846754799298019342) (lf 8120967193) (lf 8120967193)) (lf 141303419314385)) (node (node (lf 7600842271574514024582) (lf 6420169582758764707864) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639529) (lf 9150548947436481200212) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 990895278289027104) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 16980599019)) (node (node (lf 1946378253) (lf 1035937875659374616) (lf 1946378253) (lf 1946378253)) (node (lf 8523341883) (lf 16577511494) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 140752253354076) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926889590897)) (node (node (lf 55528894308389) (lf 9371909845535072895004) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989263) (lf 344072) (lf 6375989263) (lf 6375989263)) (lf 13429788191944845590572) (lf 3178785))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 9150593961442522431532) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846151899) (lf 129751902421006) (lf 16846151899) (lf 16846151899)) (lf 2023603)) (node (node (lf 10182981046451145162756) (lf 8264852997332330070040) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 138001394393243) (lf 9372081032898448162936) (lf 138001394393243) (lf 138001394393243)) (node (lf 6510321745) (lf 114360215797796) (lf 6510321745) (lf 6510321745)) (lf 114852675792889672658419772)) (node (node (lf 121508719730829) (lf 8855446045267516456984) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750441922748) (lf 15973376110) (lf 140750441922748) (lf 140750441922748)) (node (lf 62129454243941) (lf 9445723872015111913552) (lf 62129454243941) (lf 62129454243941)) (lf 141304224751841)) (node (node (lf 8412526040113757855906) (lf 8265006123018195828766) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1513271053890756686) (lf 1062971565098647560) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1957999) (lf 3375405))) (node (node (node (lf 13355901063) (lf 3473791) (lf 13355901063) (lf 13355901063)) (node (lf 4094074917) (lf 1035937877538422836) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218715) (lf 90170288537626) (lf 139103322218715) (lf 139103322218715)) (lf 16980549861)) (node (node (lf 18143619768329) (lf 6862963498122637312024) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738221977629) (lf 135805524606984) (lf 35738221977629) (lf 35738221977629)) (node (lf 140752589668572) (lf 13959299114) (lf 140752589668572) (lf 140752589668572)) (lf 139104127525053)) (node (node (lf 122606218076303) (lf 7895918118056491204636) (lf 122606218076303) (lf 122606218076303)) (node (lf 118210990497927) (lf 999876089398525960) (lf 118210990497927) (lf 118210990497927)) (lf 136905372803303) (lf 3178761)) (node (node (lf 15503515783) (lf 1026930677478359080) (lf 15503515783) (lf 15503515783)) (node (lf 14430134419) (lf 891789696731185164) (lf 14430134419) (lf 14430134419)) (lf 140203773485231) (lf 3506497))) (node (node (node (lf 1155085) (lf 1008893187278503966) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 9372062987713613070400) (lf 2023609) (lf 2023609)) (node (lf 69825498701855) (lf 891802890870751264) (lf 69825498701855) (lf 69825498701855)) (lf 8121032761)) (node (node (lf 87421711769747) (lf 7084360455804573614104) (lf 87421711769747) (lf 87421711769747)) (node (lf 139101174472861) (lf 12013748250) (lf 139101174472861) (lf 139101174472861)) (node (lf 13134604257418583777316) (lf 120959567364166) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 140203773386943)) (node (node (lf 53328528777241) (lf 8855211860285916020764) (lf 53328528777241) (lf 53328528777241)) (node (lf 876635) (lf 1044919782924828680) (lf 876635) (lf 876635)) (lf 7449976939) (lf 3293455)) (node (node (lf 90068884478223274941366282) (lf 9150611973642008690728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 122609976631495) (lf 140746884644876) (lf 122609976631495) (lf 122609976631495)) (lf 70926084202577) (lf 3260753)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 103365704188044) (lf 9298023798844391161900) (lf 103365704188044) (lf 103365704188044)) (node (lf 1549304248956256280) (lf 1152999578522615822) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 1153054011731804368)) (node (node (lf 13959807116) (lf 900805697581842456) (lf 13959807116) (lf 13959807116)) (node (lf 16711622837) (lf 9298240000213807661152) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 999913472794427424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17114816731)) (node (node (lf 51131384569883) (lf 1144024266716463128) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575599) (lf 14764925020) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777123) (lf 140752387571806) (lf 131407277777123) (lf 131407277777123)) (lf 70926889525313)) (node (node (lf 88255274378863047984037892) (lf 9371954881531346681884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040730831) (lf 13959299080) (lf 16040730831) (lf 16040730831)) (lf 139104127639781) (lf 3326241))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 130853629116558) (lf 9298276000423524368428) (lf 130853629116558) (lf 130853629116558)) (node (lf 9224371956933029675162) (lf 8560136005003482988558) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1859795)) (node (node (lf 10182981059645553180676) (lf 7084306412609045069848) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1126004372998078618) (lf 16576151560) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 129753378816036) (lf 53332555735073) (lf 53332555735073)) (lf 139105067180253)) (node (node (lf 120958896808076) (lf 8486529178191163850776) (lf 120958896808076) (lf 120958896808076)) (node (lf 811075) (lf 1112497972228702268) (lf 811075) (lf 811075)) (node (lf 62129454243881) (lf 8781650099156684619868) (lf 62129454243881) (lf 62129454243881)) (lf 141303419248833)) (node (node (lf 8412526040113757855876) (lf 8412490009113151242280) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027448521) (lf 5682236762817187397644) (lf 14027448521) (lf 14027448521)) (lf 110620845065368920025317422) (lf 3375413))) (node (node (node (lf 9740061028098481635332) (lf 837753098071392280) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 134702859493557) (lf 8265006138411358617658) (lf 134702859493557) (lf 134702859493557)) (node (lf 139103322218709) (lf 103364428267546) (lf 139103322218709) (lf 139103322218709)) (lf 16443547829)) (node (node (lf 2214797321) (lf 7895981166252251250712) (lf 2214797321) (lf 2214797321)) (node (lf 68723570810925) (lf 936847138179645452) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023779) (lf 17180917802) (lf 15504023779) (lf 15504023779)) (lf 9445872513899808129212)) (node (node (lf 855771350710796430) (lf 6641584557038233780252) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035941177416278150) (lf 738668406630367240) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 132506789388489) (lf 3293449)) (node (node (lf 31338833158153) (lf 1135017068535447592) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241820755) (lf 90169349013516) (lf 6241820755) (lf 6241820755)) (lf 9372026984762366017742) (lf 3227975))) (node (node (node (lf 9887652997285959254020) (lf 1116998270033264704) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564839) (lf 1117010368754810966) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 344096) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141303956185273)) (node (node (lf 120407194820755) (lf 8855247886883911794712) (lf 120407194820755) (lf 120407194820755)) (node (lf 139100905906333) (lf 135803645329440) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 130855172161606) (lf 15906676963) (lf 15906676963)) (lf 9408965512754617893054)) (node (node (lf 10625756950164884652056) (lf 8264952078723155656732) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1925339) (lf 108856349032456) (lf 1925339) (lf 1925339)) (lf 15906726115) (lf 3227925)) (node (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 1108007568553951382) (lf 8560280119092047478796) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926084153425) (lf 3227993))))))
set_option maxRecDepth 524288 in
private def p27357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32761e8843e98e310bc322478990961e22629cc71023e04a46294c71993a044c63848079b46201a72cc5730ae2137c2994e57844a06fa72ac7590ecb212c3b241af835e07b2729c04d1ca300d47214e4f80860d2a726c42d08d1392e34f86fc940b1ad42ca4a03940627bc3868a049c9309c411e4e478dea08e42f24e458eca212c3ac8e4381be0182720c4c1089d38fe139823c8f0f1e1c05b88490ef520e61e78644903b20e43124795903a1e524c3c40f130d38f61f1844c9c77037c0334e39829238de2578d609c6b036c01a80b69c67036c0c14e31889a38be70187f2904b209442587f29c5b1d643bec84b0ef938ae1b58e149c530a0419a4e239c46119a713c3eb07d2383a712c7690f3a060a711c3eb1c430fa47084dc38ce2370a70fc0db016d38763a3874105460cd270dc60d0799100624b8671019e10023bfc8410efd38660e4823c9c2f0374033c03500cd0aee12782ba9c2b185c1e64e138f0e21243cb4953855e254a3cfc7cf0f3d384670783849b8319c46e04e0f8b0a160c3224e0d815202d26d6c42d1bf636b424e4e0b8dee1272704c60f1c0f1bcc2f24e058cb2191234dc69b0575371e25780df03051f2e42587ca88a30f8c228476d8f9e1db21b9c37306de371a3cec82d0f39380e42588069c0319c42004dff904a212c6f64dfd885a12726fdc42d0de6133424e4df989920eea6fbc6590db537d6094844e9be70104286834a9be31654412884b0fe6130c1dd480b901620b43fb83ba9bdf00cc03d4ded8fe60eea6f5c6710cda12826f4c6710cda125a3c6c27b0c8214ba364c82d0f191af635e86c90c89379e11d85e89bcb350403d4de3893e20326f0c25304a200ba6a0cd550b29329625b84c5194934e6291836706bd34de35485949a6b1fec40783b306de1132256c4ad1a6a12ac25b8d409a6b12b469b84a51a7112b625684c3097234d2014c029003e02126efc0690072048403c4ddd897e0eea6edc03900fe20a66aa8592893f206441442a5854a039a24dc49f06f6126a6ecc37d06fe12622e3c5cf0b8e0e126ebc0cd07fd1f0e33683290f851bf633686fc9bab0a9c0f742b9849e0ae23b7c76f10921d5a6e9c07b1ba31d94425875900c11fbe3f783789ad70ecc43ec76d0f9e1fea15cc32705711a16335868490ef04b4632487380c61d6e420875a8d1319ac344486790962092430c66b1ad5217642e887d10ee219a42ec87310ba2182439c17b10e50ace12382b29b9f09d4138815e9b9b01c4039809e9b9710ac0a780f09b930a0419c4dc7815203c26e2c0f11ab61d8a6e1c0cf1b830f3c2004bc58fbe21043b9485180e201cc04d47c790a21f1a42ec17310b921de0b7817b10ed2f0603a807300e22f6c5e2814f17812dae08e8b6a9b7f07342984dbd89f219126cdc66b1b3536ee19083389b570cac2f1488180e236aa43fc88110fd36ce32d8268910336cc440488b8652222a6dcc66d0d2a1be26dbc24d05e20a6432d8266911701d412786a1057d22064408727111536d63ea8845908e2112439c17110e509ae126826a9b671c34387887c9b63157c6d7c3c90c4136861278da09b5b1a5436d4dab8b5208926d4c66d06461bea0b2c7c1108505860b0828102c9369e0bf8da58eca368e425879898e731cc5ff8111194d368618e82b89b3f19ac32a829f0d05367626f85308f83213c3e047c38d421bf23aac7550f8609b26cdc64f0d0520d641b88349b331a543224d978cbe09a2069c0d305150996126826484d309341344d959b2a33741088be29b2b080c1028bf29b27084c66942b1862607cc34782470561364665f8bdf1b1f082c65742418d2a1bea11fc23f04fe09026c6c8e9082223724e5c8e1126e16344994781905a1e02371c4330209098e12682628dbf1b8c31486de938b258c4e282cd1395032633880c9079e0ffa6c5c6390a2d362612782b8922319ac6c4490d921e24342c589109acb196437049d384da35943e8433b8cde0744273852e81d318a431d83ec81c703a413a80e2866f0cec138833693a3274c4e7870d13a1362615386530d0d361e5368aa10e4a2a92410ca6f15621c2455947538ea620826c2c2a30d11360e020834a8f7308d413687b9108e1f12447c66b054e1a2243fc88f11121c5443f49318ce2171c1c283d509221a7c1ff82810df91eee337801d0ba60e1434f84870df91bb633283190dda08d442b88370f7507c637984cf0bca0dfc24b41ed83da09cc0f8492d854e1a1a494c92d125224c4202893885530aa434449e59b0627ac4f6840513c9360e6c189e9080e278a6c1c40b08222782496c921125a101c4914921881610444904d8183aa137c2974d7f8ca21a020fbc06f03ed1eb642487ac9afb1da46bdc82d101535e601b81e100c51ece3a987b29aef15f41c247a790321e9a6bac4350c8935ce304857d0b5d1ebe42587ae9ae3022c6abcd570f5d35be21c83849aa700ec6a9807b80d201ea6b6c04d00c535ae3278684811701ac04547db90921f6a6b4c7a110961d626b3c25b0f7f09b43df8d6590a21f0a6b1c52306bd358606c817e9abf013c0454d5d90921dba6adc8490f0d35663c48d5790961dc26aac82910321daa6a9c19f1aa31d9c3d1c8410f45353e27885929a9b0eb404b4d4b83aa14ca557cd4b155e15144fd4d4b8a6e14ec4fe4d49839a14ba6a3c0c907fd) (q (ReplayFast.packedGroup 6 0x3dae7b580b69edf1b9c4564f6d88d611a432c86970c893dae00680608d4302a479543298d420ca437d4f69845e3d9e6b88e849ecb200435b4f638a8e107a7b0c7ff0fc1274e4e983329ebf0f3c1f64f5d81d2161a789c14b09523c4a7adc43d08763d6627f850f0c893d5e02680351c163a8c7214f559c063aba1bccd7b06f13d4e7578f0d0ef2203a1b9c04706e53d4601a80471c861d643ab87891aba0dca7a7c407119d3d360238f149e970744273818c9e9313b46a94f47819e100a7a2cf3d08993d0e32b85169e830e543a74f3f822210ac0a4847f102620543c487df01e200341a84f3d8f0a203a79dc40902fd3ce60ad815d05153cde1eb8e009d5f12a47574f35801a02da797cf2f1b453a2e6d1804d071e0fcc7454f33870a042435182ba9e6310b42334f2f8eb21d946ed4f0180663c046d147c9835a00ba312c7c90c493cb613881629e57052421580f0832306443a64f2982423b247214f2780a2014c1454e0b8722382a792ceed07093c8e214814501e23c86709817e9d3310a40a28e9901e13c7e01381ba9e3b383c7474f1b8bca15442f44f198de6137270fc3e31c3d3c5e6ab808c9e2b052c2578f139e1a1dd60bf879d0ee93c4602c828a9e1b0e5c7864373828a0dcc0444f0f815202da786c14b01113c2e2be8e8f80ea3a3a784c46d02123c1e193869a9e0b07846b64f0381be37ea780c7591dff1d946ef4efd88da13b474b4efb8eb6390a6b1c3a51ac53be62838d829def086c01f80849deb15f47374ef380f23bc63c087689db3195476c483f829e20fa777c7710eca01ea776c5810afe1912775c65f04d53ba61a982290a32178a773c6a908953b961018e849dc70fcc1a84e858af606147424ee198e219142c083849dbf15ec3d54edd8b5e16cc365861e9db718fc1ff4dc58afa0e943028dc49d8f0e5c7634ed9853e1a1276bc5131c9d3b561a98bc51abd3b4e0078d529da310ec3224e559caa01ea767c5ad1d9b1b4463883849d970c9434d4dd1806604b406e8dd100f13b2672a80789d8f053c0444ec58f661e0a761c76500fd3b0636286449d7f1b2c2d64ebd8086144c1a64ebb86521a8437f4dbd8a0a36f275cc4df0a5d24861cc822f12413ade028828a9d6b0f3c1ff4eb38d920de2758c57d0c0a16ba757c42308993a462118e909d5b1db403c4eab88fe3aa640b87e09d4f143c2d9865906993a9632c86dc9d471f6c3ab4ea18b6611941a64e9f8de6125a74ec0a9023603c274dcd5d01113a66364877501113a5e35485969d2b06140fb4e938a460d6a748c4a508993a3e1d48d6e9d1b197428b4e8b8eae1f6c1a84e898fda2022743c785105513f60c484fc9d0b08bc0fb4e8386ee113a740c5030a2a1912328c6510aa6137c28b4e799ab610a473c80f09cff04b403e4e7d84da215273dc3dd089939e600b874e9cef0f8c2294e47815203d2705c51b06a5382641787e29bf7011c0304ddb806601e26e5c3f3108d371629185e29b5b10ac41f4d39808e0222498c3a506b913f627e851f09d52486023808a909f0e9c02a8096909b1a8419482ba90970034044484980aa1fa2423c04f06a121061d48dac8b9f173c49847bb80d2376a2ecc5d90f7520fe01c8dc4907b0e1c1da41f1875207c241dc3ad1c8d20de1d48e08905b0ea4705481f80da372a40ec417124107d603781f483f701bc0fd41fd80de07f20fcc06f03f119e633186788dd7199437546e98cca1ba2077c06d01dd03d603680f481e701b40794353867a0d4a078c06d01e10236035808c84b7091412d408980d602221a8c33d06a101e6034807880fb01a403e407f80d201fa34dc24f0d351fa61d28d388fb30ea46fd47c98fb21f223dec7d90f791f3e42387e884db211c13647cd8f9e1f323dac7cf0f691ea63e787a88f231f3c3c847858f9e1e123bcc7cf0ef11eae42587aa8033212c00c47a190961e8240cc837103d2046427881c9003213c42641c5903207123ffc82d10011d4642087508fdb21043ff47df90821f7a3a7c8490e9d1d36424874c8fd721244084625907e18923f4c83b0c491f9e41e862486f31fb41bc47c58fd60de23d5c7e906f11d3e3f3837884db1f1413641c58f56071200cc74f00311d463a880188e9b1d3400c4e7580ea01cc0b04d5f872601ac6af4dbf8cde36fa6ebc3d71bad090633682409b3b19bc6ce46e380ea1b8a154c66b055135fe3358d7e9b0b19ac6c2492d8cd624b26c0c66f1b01041e03a8106820701d4081410980ea0422085c075021535360398d4c812f01cc04b46f98cda1be215fc24f057d0af612782bc8dff19b437f46fb8cda1bea082c0750209021603880848d0f19ac34346838cd61a0a340c66b0d0102c612980b084cf093413345318cde14c26a5c66f1a9514ce33785328a5b19bc2964d498cde3522297c66f0a5d0636128818c9a8f19c46a343fd8ce20ff21ffc67107fd100e33884028f1b18dc3c64817905a205a6e2c069022e02a46e2807e9ce7010c1f58e718a2a0d32737c3a5070931c62188c70905f20644174e6d89f6142c3224e6b86da0d2a734c0690af2082c6ed4e678dce17020c8c1910169399628d854a9cc300d47304e6381ba1fec03087618f9e1d82730c0dd00c132c6108820b1961397e32b86da9cbb1ad42274e5b81be12ec0c14da3809a390a0dfc1e7051506de0df8021036d) (ReplayFast.packedGroup 6 0x170c41783770b7917062e0808a8f97013c70542e181521df43c487cb016a03bc0b782e0a15f0f8c20c4e2f9c5e113a856ceff077542ae3f687f49d373a6c03050a9808e39423bbc0dd118117063bb882f0b81429e013833b06bd3c1601b8f04a14b0e4484150a389be14b2764cec900bd206e40d8779011142867518064a13f20f477dcefb0fe942760268d6d1d46382a84dc78f0f6607ea84cc2af023e03d284bc0551ac542562278d7d00f9424e28885010c89407680e90188b870e9c3fc87f1105e1fac241847d02820fbc04b8363045214642e15091894e0ee236fc2f50dbd018e0a58062a11f0eb402a852906bd42361c585f1076d211e1c98846a11715f47ff8e4b07094226284821b1d613ba60278d5d0fb63ba40454261837206dc0c482610c893e0e6e5804f1f061f92843c429022a03c272ec1290952108c72e5085904a164a815c365068d211e3ed8d5d009e211c04483ef2055420e0268352a103038c48c507f8b4a13fc2878c7108cd41f636b8138a0f700cc797c1271e5d41e61e79077819e0ffa83ac5090b6941ce2a88d80a0e30d941a4506f889e3ab6756880ea0db1ab448e506b815e0f6a834c65907d9416626280df20b20eea7d5c42d099a3eaa833c127204f409c03e4313862607ea788c0571e213fae0998feaa0cb055c08550638bfe0eea830c0e31039417e020834c8eab012c3aa4a31946e105451847f78fee0eca6b5cd6b00f1417606c905b84ae226282ccfad00cd415e02a83a706b93a4e1d28e92a0ab0d741e083a309b5414e023838d1f9f3f3c0304f1f80363c7a828c3af0145374e0198dd2a09f13141d9504d805a06ea825c4b3076541261c98846a08f0e341d950458da21b1c69450438256083403f504188be40fe32c86d89f2f04dc0424d939c023e5c1ff4cdd8bfa33ca546ce81142f010c1a649d9951a277429e89d880c7011c74d806294270e2425583b29423148c2f1823b00aa0ffc1b14a0b840e2c0c66e4a0996062f9c1048be285930b2450f8a110586285a164c2c914260b3c50542c985920b645044b038416364a063c1e1160503161c080c7018a00ba81ec38d01151b2636487f6a077181c802503989f231c2804c0cd005d32c6294836294ff19bc33685e894f7084c658485399de083465f46b98d1a402435c880110a5244e4898a7b122a102c48d4a7b881e1034541491394f6244c20b8a7ea06f09bc343497989560ee61c483b892ef25fc4c282cf133925d64bb89750b1625e281ac8eb11ce162c4714f7586fe181c2d648458c923dd2419c84510652a362a4853f15192a6e337866d0bbd2a66027804717392a5e0238062952b015c1af4a89870209f4494c05b1bc12076494881d151210342048a9895132a5c2098a9a903b105440e840f15292a1e2aa8d9c93af275c5448a870a8e2a3a544c5450a922a224ebc9db13ba150c4eb5033873e183c1e6503187c640a2817c57707161d3a816c7f31f6112160a083ef090940ae0a08498a05304b480c90279afa1132812c42307121eaa7c0c06f1f01408e0278352a04312dc1d94f51821e3d426a0cd4100fd3a762148e9ca03f0f8c748501d90fa0eda80dc57903f5406601c812d00f1405e026835086e7036408780a9016e1dec6ae8d5b06e540562e6901383aa14ba808c439020d073e0178de1039e0a2a807c6970d320e12806c3190dd1402e00d80270379355601d84f11aa9402634686e8a00f171c37d4a85950a27744ec853913ad2a1680385470a822a12803ca8d0a762a22802c57d0b61400e34a86fca003184c1e64fff885a3ff61d483849cd7010c7354ffb8076084403d4ff9871617d41da4ff79c1617d47fb454d8a9a1d4c3f14ff79f4e20f237fc32d0dfd3fd635484669fe70df46ec8497065a1bea7f8c57d0b593c2678481049fdf10b47d14fed86fe16ba7f5c43308d13fa61bf84689fc33f845cd4db58cf236d41994fe7899a3a7a77fceff0fe53f962628fcf1c853f8e1f78e9e9fc3339c7efcc851fbb3f4c6724fdb8eda34d27ecc0331faf049c03c4fd58eb6368a7e9c0351fa30e1c2628da31f9f3eb41d94fcd886604227e5c75b1cc13f260268e609d3f0ea474f4e9b9d361d5a7e3c11d085211327e2c66b0ad53f0e2838eb086f33a4421183789f83010c286834c9f6f1d947db87f307653efe2c0857f1f7b0fac1f486449f6f01343b187670fb61d6c7db4fbb830a0062731c0351cc53ee606e80b69f6f018420683509f6b1de43fd47a9840a1ea27d9c14501113ec625f83b28f5317ec2bc84f10b263ea43d4882a9f5f17ec01b8f05107a3eb63b087fa9e5300cc7944fab8d96119a735c5131cd53ea60c2819e9f4f1f7c3fa4fa59c5e114a7d1c3ab09313e8643385929f3f00cc6aac5931aaa01ea7cec83d10fa01ea7cdc4290f553bee01a8efa86c3138c26f802f06c20d7c1d18dd69f3313342354f9787460d7a7cac43902cd3e4e2be85e48fdf1de43f74f9186920d741f483fe9f1b07847c64f8f86da360a7c6c03709e23c146b4819e9f1700dc7454f8989da360a189c3130f713b7e1c88ede9f0f10dc21a8f589f0b013c1c980888f8b1f7c3e24f838ef23c327a6c0df1e993e062bc87aa9eff1bcc2ef4f7d874a38420fbc57903ed3dee0848f0702093de600a81f69eef1ab426084529eeb0a3c33c4f73845e357a7b8c2850479))) (q (q (ReplayFast.packedGroup 6 0x132c7264b838dae16ca5b5cb6b170547ae0a58f8482b3056441651e9864617928f3c32702cd47961938104a3c719bc3358570a3c3093412881b49abf05047c246939abe16e434951df9c2a1a142b951dd824201fa7d4c1e11f51476e272838490c32184342865308d9468612691a0a3b31d6c78140ef855e406c00a80ee85c71abc19882e2a3af17f46fc51d5887e0e128bac6af22e9466e8cd882f23a71fe48774db39b660c028e8c6ad22e9473e78883fb06c547362bb85ef0b213a6e0238e9aa39719b42f051c98846112a8e3c24d049e0c028e2c42d108d37963578de4a2eb17bc8ba51c386aa20728e0c66b0cda1d228dfc5770be216528dec5770be2164a8ddced10215372e3b987df1b9546e613980e4a36f134481951b580aa0d72720c6ad1c81199e48c83cb1229199633286670b7946ce219813508d538562688e149e63132c79851b1895e45928d6d1ad08d93cee2028f3aa1fb12a487e5141887245028d7d113235b1b3c26d51ab825a1ab46a051a9831200ba8d3c54713414696219810a9e570444795425d84ba0aaa8cdc38b2335468e1058b96a3430a641454d8f8422363a8cfc0dd023602da8cec5d10bb615aa8cdc5770b7d3e9e7d38db4a3331ad408f844ea32f375c1b15195863e08f2706c11301b2095c70651938aee43728c8c7891e55463e09180b6a31b15dc1c8874ea31717c468e4d37826610cc0428d3708d9462636390ba9fc73f8c80b51878d460af28c2c5f71231460e295836281e7044c15780f29a6f07fc69b51818d9e3e628bfc18504ae066a8bec18909d545ee1f7847e9e8301bc7a0517380da45ca8bcc4b707753e662168f98a2ef024c2f051758aee16522a5c4070a950be617c81baa2e710a48174f7185023dc28b8c6f3099a1d22724c2731c9145be16c8164a2db093412881baa2d70e1c1c48cf8a2d30f748b3c10d089945961f9847ea2c715e41028e94a2c317ec2f88d22a2bf17ec2fe8d24a2bb12cc652515b864a08f28acc15d22af08e4427513d874e44f28aacdd7005d20ae2149154900f060c40384528f9b1f34415419f8eb6067a8aac1150899454e0128133011e1b8a0f2c06d085242e481787f0837f07940df5151a17239e43f8514f826610cc236478781b21a8408780a90f0d11fe0a4842b08fd3ace036842b1d661a828a6c133229710cc08351499eda0e12842c321066921de84283b88f93045c43b41b383661f228a3c24d04a206f28a2c10b04a602bc776514388520474227514182ae353489fc025021544f6337867100aa0d8a64bc12d0256325a655c4a7097a32aa653c12d194d44ee3378362a273049c7575137871617d41d851358722405a7a0c4230af63d02899c04d1c1503ce215814901e544c6126824f061144be129824f02113b4621e8ed0877312cc1dc512d86fe16ca895c7f3212144a633a841e84cb197c13251278ce2033c1455117860603e418550998d9a400a7e2c66f1f89399e17881b68c670e5473343618c660d8274cc1151d313c8e08a8f229e7f0e3c79f4e7980da39e278bc22f1e2d3e0e1c98f8280c70e5c031483f885620fa6aac2111aa93b7e0378ede851f00d488b4165851e0592811c4292131372e1c98dca86e700d41b94a0b8582282a544c27b151107c630781f08d270e4c8114317862e1a4a658c3a519614496020834889fb160c27e4dd78ce2375a891c37d0b6144862bd81faa23f10cc737511d8dae444a6d5cdab0bbd446e2fd83b4a233010404251178496091488ac0d90169420e1c39082a22710cc09a846ca22300343cc910f8efa02da886c4af07e60e3c23f510b87de126243ed0b910fa4322884c4c52165441e82591058d921a823d8c3a307091e8e3d187b088af115c1c251038712129c1d9504b8712412a880c3ef083943fe0238f0ca1fb108c2274e3b9c761d9a70dc39f1c351a8608786a0a1f7086c2d950f9824a43de69a87610f0a3daa87ac0d91e1f043c78747a9806e1ea2879c6530d01067e02f800f033d43c61f484551c2143be1c585f1076943b61b590eb8a1a393a874c4ed068d1ea60f087a8a1cf01346da50e586d640027e5cfcb0ecd438e1b5850706951fde22683891af61fda870cfad1c2d3f6e25b9019025a0f8c7ed489381b2224a40dc14b072e12a4211881a81130e5c04450df879e0ff286ec4231e8143662bb85ed0b253b8e2fd883c8bcf0bac76545e18bce0df42f04165a1b205944224db5871e3b8a2eec5d70bba0e12148c2910a9219243928db4a1b72c0c67750d98c92096a86bc65b04c930166098c17055e301286ac64f0d011bae34686eaa1a70c143d6c325057d07e619285e483eb1eb46ad81f903ea0ddc00a80f49e2f0e6478b8e848b830e642e04d519aa2068a349c6930dd50bbe17782249d8700cc76150d186d2358a867c655219d217673a885ca19f0a7c3434ee987263ba2866c6d70b610d5e06883571b81432e0278bc51c15206e40d847e85e70bcc19b50c9824e01f2863c137216d43160998084a18712dc1db4ef19de202da36ac6d50c8942f6216839d21791d560248754a183015401750bf84ba079c0da50bd8996127285bc03f216d42ee7078ffea17312fc1db50b7842e02126b0c1251ac142d67d683ba853b00dc6d14263853a098a71dc75b1c7542b626290aca167036c0bf50b1831a00ba2e1c0550ff2) (ReplayFast.packedGroup 6 0x3ad284ac12d2129382633a85f9151d0e463e58e090bda146c2bb83910b7d0be617c81b88ba3174493bc32b0df549d63838cd0a4e7190c7005271956a2084937cab524dd49b69388821156a49b2938c70b0e261c1453a526f8e3e2ada55ac7250e1e2ad2936c70b0e0629c255ac71b156949ae381870d14d542ce13e864307fd3e1625790b29e2704947894d59829e3a746ac8f84a3fb406409691fca4d3013487392678fca1d84730510d8baa0754913476d8eda3f5a7d3cfa707653aa66da8ea92219408e8118804a4cb13b482f5263a0be44642d5846c9dcf417c2d683dd1dcd49867ac8d82a4bf138428b47b1887201d43d8525d843a3e5a87bc3e321ed212e3c48d5d1095496e7df8384a4b3006c02c8eb90695495e3298686a4ab055c24e525380e24494713ce271ffd40ee10e86cd207549462679032a49f12ec818524d806601fa925c131216d139e0e884e70a6149260a28f849d0701f43b58769093e35ec74185969d570e5c1f98eab20913d7e3298f5ea2df1c6c8b752478aba35fa922d245248e29a43898aa4a48f1c443948a76a48b1c94391870b14d946e62bf84ea9b870a148dc4d2d99e617fc6964ca7885a3a7c6e187d8891b12346538bdc891b04940908bfe890f123424383849d37010c0dc4e998d9640ea3dac047028a3a640028e9a87af0f5c06680b08113011c04447918ca61a1207ac7910f6a03d2921c055074e0d7a703c3a91c0d49060f08ac4a18301cc128825321811f462be8ffe8eab1d543e8523f84f609bc0f7923d84a2093428981baa4770fb482f52398a0e0d9c1a5405d801e017291bc6cd043d471e58082031615260e02181ba8f9f141c2d643df87be1f3a4bdc24f049a260c4bd4171849e094c081808f1bc105b60988f9482d305b40b88169131105b6485816d11393bee020821b1df544c603880411bc144be0c281a3807a068a884c10f22113e5613c827d049e094c0818f95225d3bee128824d0a2606f2506c257040228326f8c1e11c2d35ae1b3921294bf440c3f98e03024a407a528c0391ad5283e0998a0e931b0e1c0268efb1f61260e4c682cf130529361178b0a943704d45074a1584de09f407342c7858e128c42883af04a2094c05080a3158a0104017804500aa2c4c1c38e6307650b1e57d8851075e09bc128827d049e094c1638b1d097e41440508ac501c2049406c890311460104041802f11c2024447881f31615261610e808485af02a474c42c7875e028c57d84c5058e09e4137813705ae283c5988985085a11ac35486cf06722cec8e385fd03fe2c2c2bc8df0930b2bdc57d810f1309283e219912e930b2c9457d827904fa2bdc0b1814912b10b5e09b86d7043a44c2163cafb098a0b1a166c89901062352163cb0d04f209bc19a83af049e0934166824f049a0b1c52682d705aa261491b8a14858f093416182c7058a283c91b897e859b294452f82cd0596262450d92378106028a8dac083027d408e6ad9022a16301541d38073236a0d7c6eb8527216148d62828ee0a463037c91852338d0e20728aac055074e01cc8aa5231a202019a917c0df245b07840335155a36a429c8aa5151822a4542817c00b002240ba74bc4ed1d2e119a904c129241145d61099174a4570d9c875522989b624da880c5190a8244041b1522789ca14ba912c15106661e543eb4195832e06548de50c3893e1fe48614d7d9afa114a81cc5052071420e19d81b88b73420c2dc83baa4470dec2365221841601ea895d0252255487e2f8909f809a427a90ec157012d486e0268dd381ba374a7d1c43902ae3e8a7face7300860d3427685030b2231c47fa52198d52114a90bce611f5a43ba90ac6cb0b6947ee0a486a1085647ea171c12304ae083c35782e285fb238449982fd033223ea909c507068d36b60a48daca42306148b1901b04520ab489fd13f012d483e10891dd0ece1dfc090803b04ae426c05f801507ba43a43ef44c9899217dc1dd48178fc2205c23e51cd84024732906c43902ae0412902c7571ca1427601b909ca39b0abc77f509d83c242723e2c33d08461f1487350a5806e4812850c6ad23991f3628d85ed03c213c42a6c54d2149166602681e12142382a171c2e30f9a1662905c12f24131ad4229520789c2161a32dc65b04d548166d182111ca9480e7768b82a3bb00e48ee5201825a39fc8fed1fd0ed13b6e19d818d1db60d8a8ffc4e10b0e18a428b51ef81b624d273cce79100926864d0896d032e2602882c63b0db529ee2788a7aa13700f4091909a92f344144bc509b84ae02d277fc185224135462158119055e06142bd82012136391a0d1c2570345205677f904e8fbf04ac12b8d5100fd11fe41291bc81e30fcc0a4847f0856044c40988150f121f7c8f780f0a3fb35ec80f51fb8f12204c2414eb3872a3aca3d2c7810f49435e26d891284cb099486b85b496d71b5c8d94a7b842215dc2f687ba8dab1b3c8d946c38d861b52429ca7b10a52a2e2cf846682232dac093811116e527664ec8a8f151615044ed4b6f8256045c5b751f99f2a0422261c4c3225147de25c9128a3eb1ffc20f484b828a212c84351f385ce042a696cd2d0bee33ca8f8c9bd032e28328f7c00d1b69073e0e781d3051501760cd800d00ba02d28e2c39d0996471207ac0f5002a07ea573cae715d219127dbc3871f6d47b61cb8e9a9c9b)) (q (ReplayFast.packedGroup 6 0x18fc31c843e90af00dc7d447c5871e1f1239ec73d09ad13a60c6863f0c7213a48ea4295852a1c9433c48358a7e27da419c835106627d429c89f89067151c2a08aa88cf320cc33c48358a9214f42a189f28dd30e6c1c243599bae00bc1ac80d10805180e3748603106a215a68fc1971979345e13f827103d134367c38f249a03047c157896099bf3e1c2d08384998715f47fe4c958bca177c0ea853098df045471c4c3b9f0200dc0088fe4975700cc7454b3d815210a401a92a296773f643b3877f0eb6036409083e31ed523ce8659248880f11fc84643c3992a0f0c6868cdf11e634ac5d580a3006a036426284071676345c09290f69677131406c80351676214459e8c3b1a02013493492171a3e34a421683ab0a0e0e147df905e987701041b3929b224a360c69483dd09da30ea203c3c31a1a325466f88f31a562eac05184c501c6036401a88511a4a187c2fa8f570776246449b8d010fe61fd426d84dd074e01543be875b0fda10b49188e611c2e0e144a2800d03c20d549138cc3125e09cc863868919e62524203918e91e723cc8ec8d170786343464a8b3b167a2eac05180d924a6038c26d84c5122923ce64a83c31a1a337c5d580d923b2345c1d685b7010e214407184c51fa634041b380551a4a31bc694862122be0eec49b87f509b61d6c3f684711ffe3984918804b128a17542e988f30dda2532637c8510fa215f468f911f220e31ba8ecc3c31a1a32545d590eb824a4a5a7e7c04d1f9d337e1e180a0987742343f988670efa46f478781ff218a31ba1e1cc950786345c5d5803521d60d941b583c9078e0efc6808d2519be368c9348f5718761d5c68f8d2b108e0dfc77450eb992a0f0c5d58d1719be30ec04d91251b0619741f683d31ad704947c883e306e631bc06c80351e0635ac3ac877d017d3e4601a91d9101135ae7a68d1f087212ec229844d06de3c0c3ab875d1aba1e7469c8e5b02820b6495a810499bf12ec1f180d9006a0494043809917ee40648fe90310ece1da4214877f0f3a35ec70f80bf1cb6358422980a705b20a341879224931f081474243c39756337c4c78d2917ee00e41e18c9510a2026c6b5836506d6340469292691eae347c3e88d2a9ad7325406c8d9120fe3b5c0718d1f19863a2c6809057255635ac69281ed03c2230266fc3c3192a010404c8c3b175600d466f834907ba0dcc637813320fe347c7458d0107364a0c94091e71f21337e02383651ca234043ab9269238a347a4c7c3c3192a2fdc090898f1986010c5d5809b19be32545d580d91b220d2423080e3113d41fe2658ed3873a0f324c7cbab17ee0f0c64a809b131e337e1b28f011a01263e06c8ddf0ed21e740908d91241e128c2658cf302fe347c8528e39028234046378433026a4a1408243c3992a2cec4288b3d0bd60f0c1e483cb131e360c727834717ee330c5d583e907d6048406c80e3113e116c1c285751dda4adc694498f87960f241e185eb16762cf4276898f069244940218bf71756330c06c8cdf1a563b4c83f8d289da715dc95b4cdf8c1a18246928d2903c23ca41088ed2931f2cec4288b3d07d20fac66f8d2b1c1e0e147ff843308b6347c63784af021e263a66fcb3b167a21441f483eb21b634a406d85eb0b6e15dc30c90eb09f639b46618c71201e4adc2358bf7026e020c679826b141a337a95bc0390242084490791dd1a8233cc3dd87670d5213b43bf91b3068e31bc1ee8f0ea56b04c467952b381b63c3a19fc33f030e1d32958c2391a994abe21e843b1cd94ab61e983d102114aae95692ab17554ab679b8dd71756347c1ee8c9509ae1e1c23086e318dd4aae1e783dd0996325468b80df253e360c5fb81271fb21d9c6cac75b0efe3daa419c8330c050a6e126829b0515292e16f82d1149536461d083cc956b03648c74a4f9b2a364216ac2c505b60b545274821a4d6208455a8a72a4f317c4678526da0963ed478650db89fe3b82790c1491e41282e50590daa4d71b94936523f8e1e49aa0b8c07502e146e6021923ea23f01d488f4787806a1e1a655c4bf19553b7e19e8ede8a0314048dc523d808648f279bc0cf24f103360668f3694230e945084191807a0642799c0751e65170e1ca85c285c3048c1704f6b806a3daa130d16d04c13db61bf8f6ca5531a741c252a78ea61d7a813c4bb204d4a9606d841e8b3300dc2cc52a387c638f479e919e9c7b12dc71e52a1821a4a5a94fc65d07d9414e01a84b701ba414a94ec7571cc13b5602786f3075217942ef82290a323b527d3c38f009a12ac7d350af894a42ba790c6a10966043c06c8f20a31b0cf48c65235876e0f74718484b8fe6212c3f844f989f248d294dc041247146e60c4852923714a661e78eec9f9f0e1c7e75297806a12dc06e90f6a52b18fc28b5293843616ba948cdab04754a3e2ef8dab1c954a3602090e29ad307842788037009a037c0328d691f514a2e31f862b07d94a260278dd0a50f0dac70d5267a4ce44ca839c5cd20e53c1e21992851e0e0422942c39b2506009405783ff06b93c1e1cd92831e0e4a128f3c02500aa479a942d28320ae0d7401291e7a3ce1b8a783c4331d6a375c2368f070dc54a0e02b80ad06ba033c37152818866041c084801f004a032c7c8527f86b649f654a8eb4a4f70d941cd838508d611a432c900f07d2191427284e12486360c04d52798916) (ReplayFast.packedGroup 6 0x30aa23fc4ed161e2c3473684371efa334c678820508f311fc877400b973633b423c800b185511e62618ce708f22e6a261c0111b06449432e83dd173605346748099190a30ac261836f07320e4c1cb8cf119ca33ac928874f19e60cdc3408ced098e19d406f841f14c62a0c3fe83cb1c062a3c38f844a89872e6c04c8c2b008e32140088d83224a19740a68ce90b7e33941cd80df0e9e1ed462f87ab0c7e0f3c1ad835d03ae3c4c75c8ceb1e16130c28b47ab829a33a46428b9b013216fc67280df18561d3c3da8c5f073600446c191250cba01c45878b0d0f560fbc40d8ceb0f62130c686925e8f570d6c1ae84df03ae191475c843d0b0a39ba3a7c099185600446c19125251a33bc5cd8c8501be0e6c023865d029a33a407183ed01d23c4c1e786e119d60d6c749855119e20f342678cf30ba31ab42f7894a8b7f02646158c85002244941ee8b9b029a33a406f84bb1f061ed46758c5f073a10e42618cb3006e368c3ab875d108e1ffc267841f01c603a46798ea50cce1c5c48e44c38022360c0a68ce9190a12ec5cd80df013230ac892865d1dae43b46778ced01c60fb448a8667015e133c2fc8d6a80232e6c0a68ce9002230ac02384c319ce0efc1e38365190a339485780df072633ac3da8c5f0872211c90244c3973600446158479829a414c6744011813232146738fdd06ce33b4005c035074e01540a68ce90132339c64280df097e11e47d88fe50fe61fe43fa800b002220bc3ad87ed00ce48c40f08cb3098633c42fa85d106ee108c21485bf19d6317c1148157109d17463d5857b19a5130e642814d19d202646738fb10fe6380c25f807119a6130c73784211f0233bc75e91691ded130e0a68ce91f621fc43f983a700aa15d42c2874f204a17442148ceb07ee317c1b181570baa213a23cc3a700aa0534674809919ce321406f84bf008201c45878b0d06de0e2c1c48cf119d6456423c83bb0fe61fd470187890eb6390c033800d03c232cc261837f0b0a0aec2e883f706c6174c2ea84a1228205048438c5e8ba3053467484bf161e2c3454683dd21f1130e5878b0d0f6239bc62f8435086e045473d8a8c88f317ac2fd85ff19de33cc661857d0de610d421b8f870bbe0d342d685291c0905365cd814d19ca130c9348cea829b337467884c319d605345f380410ba2339c2558b9b1be233bc93c847909da101c0ff90c518be441c6424479808212ac84687f50fda1d6c3f88d83069a0d9c1ee8ced006a03747308e17083e10646fd902f0a8230ac23c85c29be301046738cf1161e2c3494d8ced0bea0eec3fa875b1be20d347df8e171dba07848c84df1a53633b42898df1196533760a68be700e22c3c5868cdd19ca0e9478391251b060fac1f48f7d21b610c422d8e8104424462783c14d17ce337467285d119ce130c675838906ce2e6c6768f07185601546428ff519de446c3f987f110ce1fac66985fb008212ac1c48071161e2c343d48579196639cc7fe8f7d07d234dc7f04ffd961e2c342198c7118be45ec6584ff59a5610cc7f0cf2118bd3c1e2e88d2d810e028266ec34f0ba23f82261c5d11fc210b40a68be70ba2339c0388b0f161a0e8c1c284c3151633bc66e83eb07d23df493c8d2d1b060d9c5cd861b01ba32140718dff898a24da696c14d17ce174467384c319ba0fa42168b0f00e22c341f58f7d19e20e8c1c28a8b19de13846428f6d0c8a1314099869d211a317c24e87fb02821e7c8844cdd961a2c3c216807107460e145458cef0aea449482f8467190a0d9c2708657098a33b428b85fb1bfe3fd2545cfbf1516417a261c14d17ce0e8c038842d070a17446738b0f161a13346798c8501b6130c94d8fbf0fa233b482f8d2d0c3e19d40718d7f1291130e679814d17ce17446738cef19ba130c230912520be0d9c0718ced0c4235fc33a8948898733bc67984a300e22c3c586911903fe3c1c1ee83eb21e233c484687f30fea219c3f691bd09da360c1b384c319d93c1e038905f08da403c72f45d1829a2f9c04c8c2b173632148c78ceb21963d3487f8ce5021a1dc41b28f070f123ff220ec14b1e2a44447c2414d80ee026c8ea8b9b00ee2c3c5868073074232140a68ceb085a132c1c2916519ca0d9493d907f248604e42e284e502ae42f4427869d0ba23854809414d990a2e6c0a68bab19c905368ea836520ae0fbc6428b9b01b204840198ddf1e521d9c3b4800d0eb61dfc3f6879d016a019c07184af1f0a371c333841d029a0a428eac07701453f6e7ed8ce89037011c40d50afa15e0d9467250af81be439c1f987e10ffe42ba786c14b23d93bbe7778f0ca323086c65950498726412476a83ef06fe3a7a8c7cb9b231e4594672518f89962e6c0208851085a2c3c586907124f60f7404c813318560dcc62f5165809a3c045f380991856471490250f7a38a1d5a865d26917353ff63508c5e9f5336ac8014fa58d0235fc32785ac9c4b3f640938e248b8308bc2e041c7838e00ba7b2c69d0df13c9630483cc9b170e2c2fa90b8833b095c0ce4d779d022a343228661037934ae03983ad1aed211625f8fa51f61210e32488451eca210a0d2c03700bd06760d28007033934a665c8d259a2207845d040ef8f121ebc07740f1871e03c2554c22f0721204e257842b02920e3c8b28ea9102600348c849f986d6360a4fbc6291b1527d6271818c93e7)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec13783650d0e0396298847680b7063c320862f04f609bc02d8b2b03d60394598851709e2490412889be81cb063c0728adb238e2c2c0c2826f04f6016c0f58b2b24823d2400589c304f616bc4df857d244e14dc4e040e584de063c13d805b03d62cac92080e515ee0b1c58c8b0b04f609e413e824f01322bec571823b02be05144d989b103e626d2072cac500b62cac9208b0b04de063c13d81eb04fa44640988afb01c22c3406c82011175016e0c780e5058e2c6402d91c7251a2b6a02dc05b15b603941638b19161609ec13c8ac51f862cdc11e847b15c62bec7808b1306d2002c1638b190742122c1e6405b81ca0b1c58c800b04f609e413e8071158a156404c81f704760e7c2be8eb11b8a178c2f2805b150e386c39685d91bc1156607282c716322b14005900503ef2cdc585809915c6291402383991ecd03965cd8b31161608140728adb158a2cc4005863d0c5e09ec137827d00820dac898911906920264022805b021a0f7457d8ae307360f342308b1d1ea62c9426783c30db2039c35680df11d5039659881f706d62b8c5858185040a15642768561163a18bc137864304fa0fb41f18ac501ca037446e45618076002c83f8b25107e1f7c57b8a1b002115661b5818f001618bc13d826f0c860d1c56281e908f615cc1f68b37236e1a120fbcb0b166208140c2803b00f61dac3d981f704521d8c1d0807300de002c320863d06d636442ac8b370b0e0e14210918d1626122e82b884f091642ca2accac515f62cc484b90a51625002e4908b3110462cac00581ff0ab22c04585820b04122b6c008803f12f615848f045598ab224864118b2b0c262e6a411c5351046002c0ff827b04de2c040f781b490470b1c4908823163124860058b0d04022c2a411c26f0ab2185413c800b03fe093c12683390606169429a85590c121e34137827b031e07ac31786150d0627e22accb31001609461028b0a836b09441268043036915361d3805520ae15641b1447b9dca355c490424393a2280c384871b0e422a92005cb9b0486002c2a6847b01322b6a2a6cb370af62c2a23dc47b173617ac562854d0c263e7c598454d958a11ec0058243173617ac13d826f0f1a2cac0f78823160249045038b371626291c2a64a0786ca490a411cb37247a2cc42c9882300861f6c8609133162511ee5cd800b0c5e09ec13784ed08f62cc430986150f1a2cac34181ef13f30f24542447b973611ec30b83c309da17ac562803306d60d1c1ee91ab1bca2c740088a1b15ee037405481171de201fa23dc4ed04f609bc59584f1160207bc5fb42439736002c23d8b3715c6090c5628a4913f22b6c6f787631aba248458549f989da2f9c4fc8a0694932b8c562804700162cdc1218b310aee0e642f58a4501163e843b84a078c8218bc13d827d2262016c28b8c2a8487002c13d827904862e6c317826f0c2618543c68b2b0d0629141e48a06948f2cdc28d8b12948b2cdc5268ae288f709bc13d847b03dd281e5238a071492169c29c8a4492f700fc10b914688f72e6c876827b04de07a2005c00b0c122e6a005cb9b17962f3c3078099079209bc13c83390c5e09ec0f7863d04a209f4127824d04a60f0c57d8c55007e06d4041821708f6002c36d8af702260cc44bd4c558c8218bc28b8d8298570d946c14bcf973609bc13d8bcb03de18242f58b3116562b6c5628def0ed6127c5e78d550b262c042768bf7808645b25f3c03f22d92f3e2bc8b0a979718345cdc2c716312c3e3f4801b06ce3a4c2c2834906960f3c7364aaf8a1e3432556c4911c952aae5d0812d1699264e4c989650a9226424cecc8d133a322a531c59b24bd26b638289ac93cf0c7c19c49679972080c66c44478f92111c5e5810f17b118d65fb86ad17e5112631a83ec888f046c5e3444599b2081465c4443888a1124223844312cd11164f389ef088a25c24d7c7190e0e2902224c44912d126a61c1802e823b31cc08e8bcf024e315208ecc73022a04745ee49a7969a2fc40f08bde933f1c6438389ac933b12a42538c889337266c4cc854712d1265e2558ca48893278c22489ee932b0c840b1495b8e1a26ba4abc99b133a1c0c4cf483580b20e948c14833901e1c5c38189a8903719ac3368740901f269c4d5870b135d1ed609f91a5027111ee8fc810288ef20cc5578aad106a2aaa109c2130d6a3a0a23ac31d0575072e0e58475132a11ec4cf447588ee11d44cb41cb92b2255c239895a838f072c0e347ab806a0f8c8cf476d9ab61e5c7c2474f829612a42118eaa8b7f0dfc2508dd90bae0cac26786fa88ff16141c2441b8eda203a0a6c1251ea50046005801119ce2f9c0a68fda80232e6c0058be7006605346748c851fae049c04d87670ed20e843ad87ed0f3a35ec0088ce506ca415c1f784bb01be396c23f8ced07c644e4229841b19d61c6c67984c3899e38aa23fc067083207841ee8cb3008641c2008cb9b00162f9c019814d19d23cbc642400b9736130c6738fdf0986339c0088d8309da449432e83dd008201c45cd814d19d22c3c586800b247233bc2df8e6d08fe33ac25384230e9e33c41d28f7d1c1e1fa4291869f0bbe3c6c2f59097008a08a48488c2b1f6a40f23a7c407211a07fc3f991191c06459a23fc00b0022360c0a68ce9173644942618ce70b7e37cc6598041247233bc32e807108fd16fe1e7905720a6) (ReplayFast.packedGroup 6 0xd425b8f249e4f2f3c792c0dd1f9d398e82f83dd223216cc0869218907b0134731883c9d9f3eb48814ae38afa0eb40398ae31d9d3a760a081571d3a31426fcc21b1dae3f0c1b6424b837206dc0c486610c8909269348bfc82df0924125874c82d717fc6fc416982d205cc0b7816b114520e632e88389e470d9c921852121610dbe80e836f20513c6e198811313113c46230845f061502fe05f800501713c1e19487d10f85075e11288e083a307440eb802e9de3392c95486fc93b3275c6ce89d89dcb0fcc1c7847c9dbb219c86c4ed587360d941ae925906b53aae746834a8c93323c63a8649190d3aa668c8e7b83c232ea72cc20f002139567c087589c8b344c68885ed1a2938a613a8e289c872cdc09c4e3d85ea0cda583c2c7160d314e6298ce69c4304c44c24e1f85060ce2706c27304fe0cd2702cc63055e335a6fbc27705060cd2103c207002137c68b08d209bcf212c2ef4de58cd619b43a14dd9985e08bc66b4dd184ea0a140f74dc99c02033c24e4ab5806a2ad26d2c37f1fe5355e13e8d5688f73bec23d4a4b85b6292a6aac32f1aa934363898d0c967b046c59e4d9b871e46c2261c39d09850ac616882b09b270e7c79249cd87aa273202cc3a500b136361c98ed480bb000402e4d6b840a48420f2c5f103c9355e13a91ce9aab49ac9384d0d8bd649ba678c1251c3d329e2668ca699db00d488a4ce9806e3832672c37f2289053e0a78c5099bb0f1426e4cd384fe09cc19c4cb386620042341c31f23d118be137862f0d051a4e6ae87db0d2514ce0e68532994b19841354c978eb642a24f6c66f05060a1c3368de6876f12fc1db4415882610544f64c85875601cc23fc43708fd31ce1048cd698bf09d46e44c559ec210625cdc07508663bd2520c62d220928f6214811b1c79208e2be839f104503c625780f0947717fc1e14a339466048c5cd4a39873e28de5808d9d0bbd28d621a90928e23016c638470b946a1c4451c870b146d1c463888723148128d651d8a3d0e1a28d2120c72b1b3609c41204bf993f20d2a5f3c387083242ac1d94bd586ce3a4a519cc97173604bc5ec44179b1a104c20b8a32979f322c25b8c88979704945f64b9b973604840928bf89737325c5ea4b3788720eac92a4b31a5163a32595c54303320592186c30d06652c96216846a963b3c441b14b19a552401a589cf27012d2c361e589129617373c8424b018bbe07542f24afb8a2616ba57bc03b2085212e273802e876f0e3442583b6940715f430285de8c47373c34344f78c22485227ac4f50c4613da414c8291ff527ee50189fa95c740e46954adb8432480a562c431201e11b2553ca9d153e1c6c5334aa59afe43cc1a641178242045c6284a8787d22a16638914894db19c4337835a949b0f7420f4a499eb216b2523c1ed1181291621784311cda0d1c1f5837b06fe31c429084eb004e0d7a521c6e7147f2a94553871b14d928861a68a1f98e2388250ec6cd0c2216d20b3c27504e2059a502c59f0709280e5018a1f0e062872501c70f0e1228fa4fdca4314421c6c52049f99f0e330a4f5c42d099a329c23349e585320a840dd49df8af208142c949dd86ee16424edd00f1bed274613f827103dd2736249907686430c840b349c38afa18247d249c1806e3f424dfc43902091fde25384230fed26d61ee90e89367388c1fb918893630f54248843e92f70e741c2495381d2417a490c1351f9923761fb836290f30e7421a8384907f0d9476b483187d2436a02cc0590a560d7a411c6090bc9200671883b08fbf0eb432547bf8cb21ade1e883ec8cab15e41048a048c97118422d84651c45192601d8e551e0919061f590f08c6f12f4831460186d60d2a2ecd1a90c8917461018c7e8ab3082c63f4245848a0c3c3df85588ac31cac80145598c960b6412d42b981f20ae214fc655053e09a2068c0d12011122e1e78d9288f73bdc2898ebd1f7e119487d43bd87ba499214ac0a91e45094e127825308724192128c0a90f5505f66d2817c83ef011c6e841b588463aa202dcb9b00b62c04876826f04f607bc0da81ff158a010c0fb80731bc201141288adb006601ec7228afa84a302640fbcb0b00b62c04876826f04f607bc0da827904fa093c571809b042e020c5868afb1f2a2bdc0af81450226254a0f5c5f90785016e02d8b9a81cf49ac9388a7880b709440f58b2b158a016c0ff82951626039c85990571d2607dc04d40e7852a2c4c12881eb165609ec0c7826f03d20e6c562800b0c7a18bc137827d079a41fc2678b1d07861a1457d80e70ae615c406f85070a462cc436c85d1166d0a5612883af03d62cac13d818f04de07a4562800b0c5e09e431b827d049a0d3c1de8b25073a0f3425184cf0d0a0ce457d80e71cb2037c2db866711f2246c483864905290ef69348ac484a307ac1b58b2a83d709ec0c7826f03d2016c00586410c5e190c13e8535248207ac28b85ab0b420b1c58c825106ca2a1c1a086871c022c4c4f283bd08f60f0c33a887913f627ac52383f30bbe121c592447b958a09bc13e84cf15f6039c59280df07e62312128c5350c5e190428b8589058e09ec13781e90016093c12681f313b21e342db89c7139a276c4ef89dd0c961a3c16787170c021adc400883083e718bc81b41eb8a6a09ec0c7826f03d2002c31782c7163207ac34389d683d714d400586410c5e)) (q (ReplayFast.packedGroup 6 0xf747878be705660fc431242cd80223964135825702460b32532c4c90ba2487c5c644c98ba213244e08ba889930e1c2e884c507661fd43ad8e5317290cc60f28b4b066213246ba8ba689ef1df467444c9997e0cc6264833109ee35d45d286cb058e0ebc3088ad10f9d13de2e882c7075e2994020925d218a028455784f7176a2eb40788b76955f01c421684cd1f5637941d58de907d22abc7c74a658ba229943658037098a368c745875b0fea0eec2f585b50a0e3462532c071058e0ebc21684cd1f560fac1f480a1075633446f4857f1dc1283665983c286633d24506821d066e17441d784c515b2136c1e18ba500222e8c198850707e6299482f4ad9858e0ebc7fe8ad18b423e3c7e2905e941b2834521c04124b928367a485d1058e0ebc19b8b69098a136c5d48a430a0e143c1b68b99175a09ac5064a43a232010482f8ea108ca3d947df866b15b2290c5684b698ba20b1c1d780e316d202846f2836d177a187c7fa4b69977637945b44f49870e17441d78f4920120db46c18041154a16840718e530eae1f6c80b83ef186a334486b5009843a0cdc01b83af2012136c07184c501be3a2c4858ceb06620f0a804c2c7075e141c82f8fc51ffb33440504fc58a0e16747e24f498ba20ebc0718f4909b63ff41b683871ca61d5c3ed901707de010455289129ffb174401b82c70082141c7ed905f22320fa47508eed1d162ca27a4c2c7075e3d241b6842d00e20ebc30f80411f1e44641a4846508c20fa48918de9155d3fd606d91849e930b1c1d780a11bcb33441d5842d1fe9132665e84c90c221b2c16384f7043a141c82f87cf1f7e37dc6f244f78a0e13da264c4c91719299686f8a6499a301c4667c42d1e91132665e85d1009a3ff466784c924d23342667d269199d3ff603882c7085a3ff4804838507563082804c2c70b3a168482f8fc59f7e09dc14381e91f893ff67fe837d200f01042838ea122313ff62168071070a3fd6283911920be3efc2308de8899339447d684c8853b029467841e5853a07927cfc3770b293d063f987fb1c061df43cf8453017e0b640c14edf802a068a6bac9c10ba107960f28b4b875e34b23f7c4230fde47aa2dcc4bf07c6036c69a8785017d07962e885b9097e0e1c19e898d169635d40f2908d0fe61fc45c68b610f5e0cf45b68b971e823b7c5d1842107563e7a7f9c3ab08723b9e074928b0b0e0e126bac5d1070e2e348168ba91aea2e5a6fac6b51be935d63d78387067a01bc0c282050af2458c80d8f9b204a08a41568b6116da45045d14b4b8ba216e450ec98d174d210e24e9127092d1c6e08683dd1fe51ade1d4900f1ae91a4e3498756853b0a742dc9051075e1c6c1b68d83224a3fd428786b68e3701c42e884bf0afa0e1c3028fb10fe6380c02085071f861f3c773834d043a1aa4210842307ba330c422812919d516e62e88cb913822e8214ec5d1053a16e438d89c116991c6e7e98b4a8af7095c1f1857a8b7317442dc8cbd13822e922dcc5d1070e3ec43fd879f0fea1fb43f9877d097e162417e89c117520104283834d07ba2e5c76f8427024a036c05f8845083e060c12b871b108515ee06d80be85fb17441c38fb10fea1d6c7e48b8c853b2fb41d78d110082141c82f83dd098a15ec10e8985143a04c407184dd19720a741dd85eb174216d406f82fc853b1fcc3fa877d0eb60a745b9803d256515ee2628cb919b234545d080110af6080401b8da30eb21d5c3ad87af0fb61fd42dc8e949feb34ac0504d7587522a6c6ba83849fe71aa44224f9b80da3e6a7f3c11918a13f8e337866b0add3f86807843e9fbf10e48f989be9d0b08047424d4f8bf6353a345c68b05753f760e885309e1304cc0578f089fb70fac285905e9fa30ebc0504ca7994e11a27e7d28b06993ede3f98e03147938be35884bd1c5e411a7dac9f920bd3ea67ac834d1f4f0f743fb4fa59a562b8c21784311f433d647c74f9f82ae35aa32ad0c30ca93e7635282bc8ba317445be4f958f66474a7c3c6111d7d2a1e73983ad00e60d2c1a485030fbe19045434f6790121dfc05f4ae38afa34ac30283ad00e21f4457190390a3e16b475f8fa9140527ae36789ea9ec319bc8e54f53840244ba79cc36d24a53c6678c84a09e5f0db48924f2786461cbc801483d9e722c4a2e8cc870ba2324441e8bd300663c9c7db8ffa9e4f20f45e985d119223c9c6438c751e5e17c42fd85fd1926323c1e1850d142e3e9c6538c8c9e5f00cc2ac8f9c9d3310bc1f4906a907b17446488afd1e4e321c0268387058e3cbc01b8faf191e20f42f885fd19260f0c74c850b09f631c406e8e6124d23f3c3ab8c8d09461f6c7f14f2f8ba232447938c8718ea3cbc2f885fb0bfa324c64783c30a1a3a6682f8ca715b749a46464649885a3f9a2e8cf27190e013456d8f5317a617443248c93213a17dc64783c30a0e3d8427b4649990e3c9c56d85d11ea62f4c0c7804d1ece323c32485ff03fe3a627b3cfc31ec307fc6e945d19ea62f4c01b85d11f393d4e02680711ea6323c782909d0eae324c3ed87d11b6a32327a9c07115fa0b1c1d7850720be3efc9348c8d085a02847a4c3ab07092b6e7938c87058e31d457e8f4917a600cc2898ebd1ce60fa456d8fb7002204ac6ed4f4995fa11ec63a4e999d320f0a797c83d190d0c4e0c282050af20c4c8b14f27990e00d41d78f269e4b) (ReplayFast.packedGroup 6 0x7d6098801083cb3fdc5d440ef903203bc0fa81e5058e0d3c2e881fb180e1ee463685f109f91ee657c803f00e20eb427a8c690bf613f684f8b6c89eb39cc27e850d144107d60fa8035009e0e1c1a78fe50ba10b862c184ea83cb03bc62b81fb00ee0d3c3f381e484ab08040cd41fb81de20646358af908f60d3c2e880ef1696301c57c8c6b03ea0b1c40c8077075e07947ab8fa518d907d65b680ef93823f4c07741c380ee0d3c0f281478bf6427a077c4f5103201dc1a780ef218e079477187f310ce431c30840ef958200444e084f5103203bc1a78b971752082415785f11f2a44840078ff7015616e2077cac11382441c1638819075e0d3c5684007855e08242bc810f0fe61fc43d780ef03ea07ec0a381430386001c3dc825505c12b460388ac91746389c82f850d1e712b0627a8077069e0794557cee30fe627764338611972e2e342bc82051a9d13de21683a91bd2389a27ac4f713ba14d44e083af069e2e9c27a861089ef010440c925d0022270414489dd0a6a0b1c1d7834f1f1e143c1358fd1155e295c0268e511eae1d6427b8cc094af14d41a790a3075e2e345d482570a360db452b4aaf80e20ebc3e88fa515923c8459449dd93820d3c03b82cd007e20641448d210a1a2e9c1a683dd0c2127061a785d08513431c02083af1dee3af4289821b08f611842328ea10cd619b46fb85b50afa1d14144861e931b1fb420f485b8b5e16cc366861e903301dc1a784c90ba21a3c40c85fb108b427c5d048198d1e319403b834f09920b1c2e8868f00e22e846898b211e4218447ab8d0f07ba3ed468a4801825e4a5a3f3c5fb1dc613c43f9886713be316a347c68f1e4a2db23a8c5fb0bea349a35bc077069e132232fc65f20bd1a3e1c38fb720411a2e01e8fba8a3f0464054806d030a0abc3a8878b1c8d147625f85fb077913d61ee8f2e81eb03d43fd44ef8af22e5a23fc5fb1a250d461d482590d6e1b7428f8f7e84b30ea423f40b9886e0e12055c50d01c6431c01f8a1707ba063c2e883af0512028405580b9026610cc86281ff1fa62ea42f8857721de1fcc3fa88670efa1fb42ca86a908d6128c008812309de036c20f916f017d05be1d5921c81733f4c5d485f10aee43bc3f987f510ce1df43f6801102462db45cb80a90412131406d84ef017216548b7841e815733bc5d3868f0266048c6778ba71a4e1a3c219804d070e0cf401a80d91ca2229442d87590eae13d43be87db02de206455a80bf06a20d4c05280ab04b219a428e86e302121f9c0aa868a8d1f31ac308c04d006a03643088e50851339cc863850d007e0b1c1d7847b04360284144827705060a1c86290071bca099c11e816306fa402c04b44ef8ff61e7c2628e3289930b3426484ef20a1159e262841e89df174434784ef070e3ec43fa875b0ace394c5d245678a1a417c1ee818f0acd1c6e92580108d1f17447e98ba089df2d2c1c385d10d1e20042778c4d0afa3bdc2898ebd0e3643ea277c4bf070e42241d987f50eb613ba400c5d10d1e12fc1c38845100226345dc497d81b60f8c7a048018afa34ac10d8ef71d7a2bec210810d07ba17ac4004845897e0e1c844850d20be0f747d887f31c0620ac4c68b792496036c0928f4119dd1a3e1d7868f1bf2350a347d0891a2518467168f0e8b73427c5d243bd8c220ef490444c989923f42277ce5316cd132616684ef20a217442dc84c9031e0f8c2b344c98b721a3c42284c91a4121165d3850d142e0f7477b810d0fee2e8a347c5b9131a17422dccba124d2343a277c2cd20a213bc2e885b90d1e16e45d2468fa2c2427a308c6b513ba37d22dcc18f0a1a285c1ee8fd31742159e262838707661fcc70192090fea1fb409280db1eee16e40b2841e89df0ebc27785671cd62ee22b3c5d109de0ebc06f836d1dae186c6f8908089df174427783870a1a37cc50b8ba707ba0eac16383af04363bdc0868ba1108a1aa487d9075225a1604308856709ba06dc6f48da50cc24a62277cfd30ba113261d78e6a82bf0a24141815f1bd50b360f29050845b184426d41e583ca03b411640f19f0632ea076c0f10ba213bc4e080ed059a13141d78bb506da0fcc89283dd09910b36262838707661fc43f589c1075e3f6c5d183f31b36038c06d8be707ba2db416691af1fd513be55785d08993036c5f340f1875e34b407685d1058e132434780f11a8a3e2c5dc40f1808203b42e882c7075e49742778ac1189230fc1f980f1181e04cc219926307d6437c091825704d625f2560c2c7075e2b547d244ef9f1613bc624468f8ba203b416384c913821a3c5b383ad0d1e3f6c0208071058e0ebc5db8ad7220e2de40998433218a0e141108e0f07d246b47f5468f858e0ebc1f880a0899332f4347926909911a3e66683f1184903b61d780a10d1e174455789c1070e13141d987fb0f3e1fcc3d7833d172e06141028f8122c6406c11482ad22822db40769108955f3f4c5c6468f8d1e174403887d113822e9a532c6f322ee1f62347c0710fa232fa312c57d1d7d13ce2c18f4289df2d0c7d244c997262d7c5608ae287e315f43028ae3075a2a6a116c1e5045a0cc2159c1ff1f2e3962116c5d1099229944e080e301b600f42bb83870be2131484687f9105e19943f987af0efa219c0208ac3174a3f6c16682c11f2e2e5c0ff8eff22c6101c8df868f045a13b427784f320be))) (q (q (ReplayFast.packedGroup 6 0x30bc03983ad0f9e0e14354842108a109260558d03146a0064302857d015609240388b9f1472330c9348d04849318142be80ab16a609245e480a91ab22ff41d487ab1dd21dea124c0ab16a63c2c1244a35815628d461780190c0a15f46958a398a0e417c1e88a38949b02a406e87ab1c5a019a51cc5070f9e41a482f49919b963b1a16bc0391ddd006600c80ab1a05006600c80ab191202ac1c9804f05ae318c785874f1a0925762be8ea70b5e16cc303895c803302ac2c4801920321d9c3ad8fc9173d25be093902687b310fc27483d9005d25b66ce834e912727cc1c24487890e3bc237bc72d20050d3e94885e2803300641a78c368d33293482f434f8dee006444987e7008215f4038839f070a0d3c54484210c122a6c19e8699043a25b46108b610022301c613803d009a147a4b6c071070a25ae21d817120be257e83485ac8d330e7c2be860915361a623f3c21b0fcd224e0558c2e8f7f2a741e38a8e8def00645e1417180ea3d6c1c24019803205c404c8bf28603078465f41718156342207eca0d1911006600c830101320d3c37b8df901fa34ac0f680ab0afa0dc40b887bf20bd0b3e4b6896b0a8625ba0b8c34f11260eb42be8a9b0156339c0208d2b0a1e16ac51b826b109a020c0b88c53059d05c60b88f5a92bb403c36e4893875a15f454d8d2b223216bc09e8f5b04f644c46ce80910bc503f669580ab19ce15f41a7860701fa169c7c740fd80823a9c88c826b066e04f421e80fd0dba0b2237bc21d069e37e40f680ab0dee26441b689bc8def02ac5cf437193222e7a1a9c4e9005e0f6405843018afa006451a86091a56294c1808d73043e2fc430483ad0afa34ac52983010b5a1b4c3668d7305fe224c175834f0dee208c2ef82290a32111c785895d009a00d44d38d6d0eb21d5c3d787db06a60dc41c78be11d2a2f924aecb55024a2d22449c1ed134e25ac4b685430d0225ba37bc6cd075a01cc807857d0c1234ac221889304fe1bdc4af8daa91271b34369857d21322ab443c848701c61a041f6881c88873c2c37e8155256200940814301875a15f43048a9b1a56294c0f68073069e2114180813f14662572180c609069e15f451c869f14a607b452b844702760afc1808d2916aa2f640718892860318241a7857d14721a7c52981ed060216ac223813b14b61bcc21f83d1134e25941e3844294b7392c4fc824d04de296619c830494af3c2c7ad8ab924d22b82180d0050d9a42644fc8f0b049a093c137813b06720c02529c51312e33af43dfc7bf0b59257610f89a712b9257e4f98530859f25c44b082cf12bd28d60558bea94431bcc267849c9323341c0f08cb6903309bc13d81ef23c11ee66958c8514690066055834f13221ee400c8c3703fe15f402d8c2f17862b941cf86090d3335cc0389119070a401451c88450a1e13fc4fc86990c8a426440c4019803202ac51080991a1128865278019809a07fc055833d1442010404c8cb71a0e335c0f080371ada01bc0c282010eb2006467380a91c42318a510c05b00e602ac5f58add1ae627e450ed26917dd1ee605587b893834a2c82f47b98f722d824c8c1ff0156264461787e7186d26460ff899101321f9c5f9499181560d3c5f58df91a11211613f8d9d1b55206621d813c8fcf144c6b947b9973e02645a647518ea23482103c207172d1ade1e185ff1a210b860c482e08d1f01cc02181e4813f34ac04f46258afa181c2ef45b98c0e18922d2c4a72391168e21491988a3b10b492d429b803e413205cc581017106f60de8dd1053513f61ea83fc81570ebc05580a289930f8c952447fa51614b2198cee925390b3612b812b017d070e33083ec81df0eb40398349069603b61f584fb143d02f638f8182815703b405e80ef026610cc03b83af069e01042e880ab0b123bdc931925d06620fac008853501c60db41358f8f0246295c06c889e81570d3c05e85d101de04cc07683af0386431c0088123015614d43a8861b06da2642055c34f0ba203b405e80ab1be216e20e1c0ed00ee0d3c16681c3174e349c84e8cbe83870ebc1a780bd01da01dc16685351f1e13b42e880ef026644640ff81c31dc62ea476e87f281db2d2c05e80ef086603b47858d2b186649a45b040ed817a03bc1d7834f0ba2028407680710082283c1d7834f08fe07961d681e5150d11fe7e98ac8870f04cc2198b6b08d6168c0148f7a83cb13d41b640ed817a03bc2198071075e04cc05083ad070a160c88c834f01da088429a8f8f1d1a079217ec45f0f9d09562668ca683cb3d0c8894147a4d2347205ec6b70a6a07940a380bd075e0d3c7358d1283cb01dc1a784c9028e162423f88450ba1051e0f280bd075e0d3c0a385d11cd628720f2c077069e02f42648ee30fe6380c2e888670a3a1c6c34741478a6a1ada05ec041017a2e8407780bd028e1adc1a785d10a6a34a478280370eb21df43d080d903ca388400882572136336400a825483cb11fc82c4147997202f617e8147058e1adc29a8041169603bc1c383af069e174425f8fb10fe61fd43be87a10eb63c145b08ba71c4200440948257007a13f45d481e50bea146c007800d017a0f7482f84ed2146143c0d1826b14b6296430f85a50e7e297416d8a5289fb2b247858d2b174610ec21e8fa885fb0d3c17e41478d6e051c7d78aae828f1adc1a785d1028e2e320fdc8010021) (ReplayFast.packedGroup 6 0x290c12180a300e215f4062911f0fa2004465d8c57195e31d482586c901e5090e05180c5048601c43e8857d223e2e8c5b6910716f9090e05180c51486028405180711dea15f4062911f227a015416381ed085e10c43e880411eb20d342dc84db0fbe0fac22c90f3066e31c42d68cb10b9e0d3c0f0824307850d3e19b8011078631a468c8c8f09623c6a062c0a3003203141a7821d07c233142538fc31979129e81d8cc9097a2c1410e82c700e215f431b87f31c061e240208e631c4227e42e88c590d42331a1f0c0a3069e40ec10e82c700e23bd41f0852b032d0f8605080c5197a028c1a7903b058e28ec1f084e9171e2dec0928b9107c6129a1f0c0c519720b1c1a784e907c11a6e36985b287c3028c1a7903b018a0f8465e8a3b227a0e9410e857d07761fcc70182c7197631d47908c5702e2398a2f4c6a50575169603880411eb225721f0c4bd097e31f21a9c0a300e20e94303804107c10d3e1a780c51719062e1a9818b03a50d4e0388ef500aa0d4c4bf434f818a07ec65c40c5858e028c03880190afa031410e834f075209641c284350a5616942f48acd1f4117a62d280a3058e031410e834f0a5640ec00c85d119ee33ec51d8ddd0fea1d6c91745a5858e0314274834e8a5715f403883a9070a10d43028a9b132113a6051857d00e20ea41c2843504b208740208ea7014244f47ac923a869f0d3c5d080a3018a0d3c0208e211746440c3f9878909232df4226c6a116d90d3e1a780a3018a00640208e210ba20d4667c910718c10d3e05180c5207601c477a819703da1364256834f0d6e349487083ba80b301540208e2100e2016477a434f8082388481d80711dea065c210821d0afa0f0c6559119021a010475382bd03c218dc3f987f51c061d6c340844d082a48b215ecd19191e441c6344197874a15f43028523251d0316062819700322e720cbc0c5003233dc05182c7092215f403883a9070a10d421082591e160d3c0628019057a181454d8dbd0b5a0d443628011185a065c63042bd814612442be807107520e1421a82591e16031400c801100820b1c0388b171eb225740ff82bd09d112461a780c50032124467b8605014600642be85070f9e417c35483dd19f21694881449199ee33e46168047157233ea1a7c019018a2e740518d2b0afa124429580a31a560d3c7858f9d0032031452d84e999ee335463082af023e13a2295c0a300820d3c1638d2b018a01c400c857d167e2fe4248836c869f031400c8b9d0146031400c834f19ee34ac0088f9d14b615f466a8c61023e0abc24884e983da33ec0f08961010626ea248c60514710d3e00c80c501460eb42be85d1058e2c5c67b801119f205c40948fa720bd065e1e1811f1c5d03160cb8f0b018a00445d08b6d12be2e5a0e9c0711dea0e942be8dc50c0a074a0cbc1970141062e0388ef5087610f41d2857d0c0a148c54d928f1b7a062c2d641f9909a07e415d418b8d8a062c76841978146015406280711dea0e940cb897f03da01041ec86290d3e403c26a8997069e110c6948011066e1a041e18a3f0d6248fc551434f89aa265c2218337069e273c5068b8a888715f4303883b1c39065e051913d00e23bd41d282c70afa10ec26a899706a607b402084eb02e2181c82f895d01c60fb40cb866108861b7469444439336231a1a9c0711dea10ec21e913d074a15f46e286050a4636f411c8fed0b5a280c15d8083088601c477a80830c0e15f42d586c50d3501763d3877f00b90d3e4f789ce818b03140504059874a016449884e901a20d4a0e9c52312fe074c1a740c5814601c477a896b00aa25fc0f6913d074a0b1c2be8041018a45644fc843520be0f841f680e30c0e19843298337055614ac1b18d5709220f5c0e785e88a57456489e83a50a56173441e40c58146010402a896b00e23bd41ec80c512a6169c4c4c13d2231031605180711dea25ac02a804107b20e94807869f0c5225fc2be8b010b5a13a41a98275018a034482b834109aa48ca1ecc3a507b125fe1d2852314060d8c34f89b092d725ac05041978b4e417c25684d307da198404189691332065c4bf496b8146010456c860503da181c2f580711dea10ec21c83a5058e15f489e817109b2417c4ae90f3010612b41dd87f50eb626241f68661139207844b549c980ce266e05989c8931326244cd8c8e95b3028c16384ea92d7344436ec12f002113ae1d2857d153601c44b58ef483170e9429484eb03160d3a34dc3a5153610f436e8ed1107614a4275869b0bc600b4049810293e33b4477a49ef93de1c244f84ad7840637ba56ac57d0c0a2a6c1c2908b207216e2568c3ef08f92b06354909495733b3c6bc4aaf83fe16d252ec0db0831296e65a80110402335252bc2570021294e091801093130cdc506808313110f661ec843f07aa20d251ac9cd06c5129e25384231c6242421f0c57d15360e144fc83e092bf02a451a45a58fe6380c2d243e1886a257c1a643df87c20f7a51ad0231479207e08f881e849310cc6954019849200624c8c2591b7a3ac23d5c26b0cc21b442364249849202ac2be8beb00e23ffc6829269173d1dee10e90cc829f052c0a74451809e2642124c0ab191202ac00c857d10a23ffc6828f8307e612bc6178f3f1a5610cc63140198156340c12480ab00324a245cf401984920064302857d015604b480c87691af6)) (q (ReplayFast.packedGroup 6 0x490c26f8e8c858f44f402a804100e20b1c6c1912520ae490c1b0865d06b2145c19d8a870b7d17de1b38523074a49f45ea45e980820d9c8608d83224a415c27d85cf81d21442274cd050146346c2e78c8d174602ac67c8b2900e20b1c7ed836709d2449407183e901be3df48c589188b9f343c2e78c3320a62e8a2e7c5b3015633e22e1cedf213516fe26a8997150116ce1d3836700aa0d7c290922b008242c228fc039256514663708d651ce1134e28785ac80bb00dc02e4029826610cc01480a10dc6055404a8f328963279c18f8e3e890b3d9437c869f07090dde1d380550dce0e2425887f106ee170c3f582290a32213c242836286ef0e9c02a85f709620e5437387f90fe2170c41787eb0a3218cc1b1837715a1105e0558b9c80bb095c100842b0a3e0abc08c8e470f1e01743c54353882e0d4a073d24501ce134c39387151565134e073924514e61c3453744ad895a134c07345af947617dc69145a58bd2362403a838480571c7c1e140198056006484480a286f70dec947456ba2c21d42264c4bb099101be037868a8ac314d44ec452b885e3c2225ecd7f097903ce33680f28a2319c441c4509938600aa282c88b1e0d14060218d76848b0a3412244f980e61f7a275c37f151513a61b38a4486fb19cc419428386fa16fa11dc287050608ec7b044a7839217821fccceb0fee339a1ecc2a103dd079e13b828703dd070e0e1829a805700ac1b68ed7003106fe3a1862b0d0d062e4d78a2c818b21147788a36813f0ff440e402b803200ac04f805b074a148c50186950c0a15f46d58a9b0a1214040628d570de606fc2b58ed90c9e3c7c46e8644818b18141d2857d0a4636ac5018a9b0a12371428090030dee1584397919d0316079c0df83f91639027e01586050afa006428485ac8057006425384eb043600ac2dc857d17360f64137827b00160b1c56f862f03de16b45a08117013e1174062409f8032086c04f43d98032129c275802b07b239cc00c821b0056140427444eb803200ac2be83d90a020e942d785b30016373476643d985060f62274cc71013d129e00c851100561404253828304f231c427544a780321444015850107b21c4427543d9874a15f4143913d047629fa1a9ca3111c1065e0ab8fde813b2a741ec8a9e805700641a982190a0215f4253809d0b5e16cc00586d30d8213a40cb83f7086a20d473781ef005513a62be8019043216cc36086d30b5e002c28082770c8a10d4275409d894e006427c91b90139065e0cb8644813b13a404e44f980323bec05084e9a27a1ee225ecd9f111e06da183c71d060d129e274801906a608642be84a70b661b0425e84eb8afa39bc6958071013913a600c8353043214042be80751dea065c21d843d23723b44849869a897b10fc1e88ebc894f144c00c44879ba20ffa221d15d13390fc65508a9f0e12299a1f0c05900210d4e00c83e10a22028c77b85011df6028489e835302790f860518071003200fc10d83a512b90f663818aa086a701d44f8434f974a0364647402b803a00ac0dc432d87ae00ba184c89d130e262a183c7230e5229d216acaa705aa2a8c3928a6a85ab1c7c38e871714d10b3e1968ef08593255c4cf895b13550a660aa92b083a728fc91f8aa30e1229a20d0c6712275065e1d2913d13d9062e3a586ef1d8103ce32c8d9881cf49146c38a9d0e1e299a062c2cf018a15248d340c5934a15144d1405980b20b245258a5505962982031d26b01ce2084686871714ed016619782d505910066031801919ea028c038857d074a3bd402c87d1085e03cc3028523140636ac0628ad481e7028c02c80711dea10c42be911f01e6087409b86d71706062c15f818b04e20c746cb830a83170c2418382991b2d03ce05080a30082018c673805906e207b40388ef5085e10c42be911f227a43047ac8f9d0b72417c07e83370fbe0fac13589c480b3028c0388ef5074a15f402c86050a46280c6d580f3043a40ec7588197155a121c282852b086a3a4c1f68a150ac62072079c0a300b201c477a80f312fe01540e940f38c0a0e942be85231b5601c477a84390876062c062c27d04f6284202cc063173e028407980a3018a40ec031837103da01c477a8055226213a402c84d907b20d0407184ad1afe231c20a89e281e7031405180411c4103160318cb701460314079806306e207b40388ef5074a3e740d08259086a15f44f680a3006e018c673805b0b4a07fc1a78a970eb21e8466b803722fd068605180711dea03cc062806306e20f64276803719ce30bc54b87590f121e841a9825703410f664a98c9d20bd0d3e041834e86a700540c28ce118ba207c671434f988630346808c28818b03cc02a80a32262018c1b881ed018a0d4c09e8c53069d03160518041014601540388ef5074a018c1ec84d50d3e403c22180c4869f03f419b896281e703cc0504243808e0e5c54b876f011503ce05180711dea10ec21e843900c60dc40f68055227a44c427592610c0e3374062c0fd066e12b44e7406381e600645ce801901e60314051806300e21f4416383f119f230b4023926d0ba1018e0798019196a03cc00c8b9d003203cc0518071018a1f44121803719f6078467c8c2d00c61742121c0a3018a03cc1638019162e3e92079c0a300e203143e882c70afa0e9477a842f01e618140cb8a9b09f216e2079c0a3018a) (ReplayFast.packedGroup 6 0xadc8ad82eb05ca161c13981be821305542208011025e042445383dd236a417c47384e10b0e403c351890505a2252a0e7c1550082016c71085810022417c09783dd0211055622083af0f1d042669a87610f0a3daa016c441075e110c016856b0c360b1c38084d901c618ca016c3af00b644f41d390510082388400884410886015403984d5025e00b43fb80ff02120c941328155039e46d437c4265a27a0e9c0208e2100aa01cc22085eb012646d41dd87f31c06073c1bf8f5b1cc5073e1c2810b221a465a084cf71074e015489e8073047a09cc0ea81ce81ff038c77b88a312d2037c1a780f783c231d2016c44109aa010471083a700aa01cc427815502a616942ce802d236a03dc07d802f06760d8c1ff83cf20be3af4502872904ca0cd402c402d80e601541d3884f02aa00b408480ff005d1676020859d01ee03ec01783850676166c1b18eb520bd16760208e21010a00b42ce802f01fe0e12405cb3d18d91fde4e88e18839f0d8c6eb81ce8fbf44346c0885a8f730ebc2f585fd03451e5e82990eb18291e3e25f8bce853b055c14e89be8f17202c51e47518fe642e2397c30304e209a22d1c3bd0b463142370c14f0dc1145e35185168df33d6c7f645818a1e1be21fcc285019e0d8c2979227112504261d3913d00e611042d28109070a007c05785811dda3d641a683dd0cc241a44bb83f88b4b0aec35185a4805b00b419d8a351e651ca613a82731db51c8e41285908e13037c2a543e781b2152c1f346f99dda05c2358d0eb0ba10dbe2fd836e8c5f20ac79e8f0e8c430d9c6c184fb224a01c45ea85f704b21442302c1251ece48222d9c3671f11152e7fc8fad24590f9e09280d9097e3fe43f987f50ff61df43ad879f1ed639440338d6103060f9c006804b0092078c1878d6719d9145e3528384896702ac67b44ab8f22244a248c7791abd107e35786b11a2504ae1e78466816b095c09580b48773188400c861e86df0f8c25b836e86c308bc5f1432d86ba429c19643519d2e0d3216fd0a31f9e14b20d1c2df0346342464882c7220e31aa163c1a305be0f0c02d8d0906a232441b08ba7015633f406f84b300e22cd4099843301c6028439183a7070a0b1c82f846d158a138482286cf0a561912163cd09015633f41d3804100e22cd402d8641058e0d9c317852124850b1e64880df1a1202ac67e8d210ad60b1c1dd87f50eb61fb420f806686c3342464883891a262e9c0558cfd01be40843f887f50ff635743ad879f21fe31bc61b8c6b0b6634849168cbf24960044094929686a30b7c0d18d0907122fcc40a8c908347028c020807107860b7c05086050a2e068c02a836101420b7c05186050786145c0d183a700aa1be425580e306a20af42fd83b9058e1fcc3fc87f50f121d4c3ad87ed0922037c0339101128a0d54497841f20be249c276854a883f0f741a0841f0a8e25021a8c0a101460b7c30283c30a2e068c02d80e3074e44f437c84ab071201040388133086643141c281ff0aea0a5c2fd83b910ee1fd427684f10eb61fb482f83dd06a2037c7b1806686a32e3406d90c714a6229a14bc07108660e142ba8041218a07fc09980e307862e941a783b3006a1c8c3f987f51fca219c3be875b0fda003403382971dfa417a14bc03507ba190455a841f0176348c0ca816483470f0c37c84ab01560e240438041173a037c1d987f30fea219c3be87a10f5e1d6c3f680670e1214d41a88e61026610cc862800f001a012402581ff052e0f7482f846d09da14343678cb50346004214bc03501be2c545888ab5083e02ec14b8165032a0c4c66a470986da33ec2fd90808df3010403885d100aa1be41b08c8e8df312ac1c485d116fa0ecc3fa87ed0eb61fcc43383a70bf61be4628842b01c6037443687088df301040388433218a0e140ff80dd1c2e15d469b859307ba3d8a28bc04100e21be402a851706c30d9c6c183610c5d145e64486f9173e145c63186a1021e356c3cb8e388a2f341c6448b9f01be038c39486cf218e444c65b851703da0dc41a084f111911ca602090c502662c6c02d80110246229c2f68d0b0d6e0882391c46b11461b3c52946f98df22e7a302c0a101460b7c391844309aa1ca439785b314be2e8468880df0bf61812397c0ab071233dc2118b9d20421fcc3fd8e030f3e3974637801118c2492c65a8c3b19a91ca626a84430712174464585b30846323c81085fb0fe6221c384472381460b7c6448d03095213546448b9f01be038c09283e3122a1c4645189230682020c4e5470f9c263582384cf8118fd1be69348cf48def2ea44248ba48007284c3f98765172e15e400192208dc32d740a48b5a8dbb09f413d89288d9305248a843218e960c8c3a040cb82660adc8a68fcd060a032c19046b7a23e160c1d2843300e2431c7398f7d143e14aa313c0dd01b62e22224c6270891000e001800922551a6e91a905e85bb0b7416c89808d2b103c53e468b9e8a094231bc62d252918ce06e89368c5f48ac1b390b08c0f1df43ad8f6a8b7f048c82d4533884625ba274c5690a6615ca16fcd051a3613a468c85bf174617ec6468607098a037c1dd87f30fea1df43ad922d1976431c6758ba3191a037c07181231ca224dc453800d0106118c67688e705be252a303c5fb08862e8c64684d501be181607189368b7f34642fd8bef215a323228bcd83224a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc3fa88cd10ce1df43f691ff20be25041ee825b03c2151c2b38c7484b70e2c65e8c8f006a065400280ba835b3344020805500e60d9c6c191252486415c27d83e91e9614441fd802f0d2e1a8c0d680b0822741447e880031a2a02ac67b825b245634442fa81131a263af477b8c8b07ba043426283bb01be1fcc30387f4822734540558cf704b648ac68885f5075e1624877861b0226343c1bb81a2822702ac67b922b1a2243bc3fd879f0fea1fb43ad85f5074e015464584c501be019c880919b0452213c0a0815702fe31940868113216e004212dcd1504b6344465c87091915096e0558cf706ce4a6c6c18d1309da322c2628445080d091e65f8d2101ba152c69342358fd22f541b3801b004619c41a48e270bed085612b81fb8246131406d889911f604cc23180831202235416d82d111ee368447a41f591fe243c161890483c715e443b41cf9f3a461c7374007800e0eea0e0cce91d8a47320dfc26b07d6197a0d9ce87017d06c65478695123106b68928133229a2c947cc8fcd1e6e009482a41ab84ae23520d0d0e702ab0fcc62a409d81be027207fc91f11de16ec48c40c1898a037c2fd809da16a48b2016cfcb005902262369223034231c2042c14f011100b608b8dda800700b40428003082e16dc04e86f7075e00645d385fb096e03043c58b6c8183105c04e8b7d0182049425f8e8f02ae0ebc00c8ba70b6e1bdc42780e30bf617241f180db07763d040fa88a6818303045d183af00322e9c3dc8b6d071213bc07f40c197460ebc00c8ba70f7202742db841716fa0e2437b87511c06219c72e80112496184204ecb61071a0ebc00c8ba700b602ac5ce8621174a17ec88d87f310ce02745b683b716f902761d78019174e17ec5cb86110caa1c6a001c02d010a000c5a683af00322e9c2db80ab173a0dbc37b4003969a0ebc00c8ba71592016c5b0838d01562e741d2800316fa02742f585fd0bf60f0c5d286f30a462c3c2ef409da34621f2001cba717461ee40014085805a02145d4838b013a2db40608ba70be22df47db90b881ff1b245be40c1975202745b680ab173a010491c8ba50bea12dc3c5409d81562e745be84b7013a2e9c2f8908d0fe6380c43383bd0022492c5cb8b8d0c22277c2d98ba4813b02ac5ce84b716fa0104710923900222e94094897d1b1502160168441096e2d345d4838b15562942016c02d0d610016002800d1fc900b63cb802d10920ebc00c815520a2027406e80850282055c0fd81ab035a17ec1dd87f30fea1fec3c4875b0f3e48b406090b7021a05fc74e40c1967a315a042c0dd20a200b404e8c850082055442483af00320e9c89e80730882016c4278801002206ac0d685fb07761fd43ad808500ce085c0ec80c1086a0fdc2ee84a081833a041304085909e08dc02a80e3190a11c40208849074e01cc0f680ff005e02141b185d50b9a176c7478e6f09361eb421a84dd01621c04060892f120a23344a688b90cd2091c18a831703c6077473e41ada1d6323a0d5d0eb19210216427823722b244f403983fb07ee0f5c14584391e3a04c42ee825f010a404459b82e509ba19f415541a98fea1fec3ad879f00ce060c07b411f8e460eea04ec155005a21241d780190b6e0e9c02a80870882135407180dd10ca21a404e8363023e17ac1dc85cd0b9645e438088f1127a1fd418c875b00ce0704376823522561ef434888592019047e1d781a3126e1ee42ff8d20813b00b4424815501c60ebc22084d501ba24548288041003201540398dd706aa00bc49a809d019e0ffc31683cf20be18dc0d481ad0356231c47d911911c2047c15e81630a8209c43438938823f492c07c80110596240a04ec0e3075e110426a815501ba00b4424891506aa24d4039805520a201046eb802f074e213c8ab88b7046e03fc04e82bd023e0b0410b81b111f606cc1a083cf090e06da0d9c18f20be248c0d485150c9a231c2a081e30a7e24e412d89370d021cec3e0870112161f4c18783328363433c0d981a7127224cc2a388c6823f1104008813d025e228a04ed24b013903fe0c689f5138102766eb80110b4a040c0858903236a10ec47083ff058a38a4485402d805a11042f49050805b0ebc016815520a202742b5861b01c6202c06e838b10da0ec43fc87f1105e03fc16081b10aee45cc08f41b199222ccc59783e71a4103fe2208011027a03fa07bc0f7191d042606f8c9081ff03fc1d7861b0ad601040aa808507761fcc3fd8e0310ce1e7c2d18c9118d634846938e5b01be10a42a5838b0d36113c65f81b105b902768288041005a02740aa880b01ba04249508984823f19946288af507ce31a2084c38b00820e9c89e80730882016c008813d025e021466f83b320be1fcc3fa83dd0c0d03fe094811f18a1027622083af08860e9c03984d520a203fc2b5861b03461c04242809d1b0a43541f8409d83461c0426a84ad013a0cdc36f82f7223103fe220802d20a201dc1d784d508860e9c02a8589057a038c40580dd0a9617d489b89370fea187c3ad87ed00ce076407f82c1043a1b34470893b042a1edc3e381090fbe440449a4109874e0154039884f11e20fe40b182b1064e240a07fc441002204f409780fe805b0e9c02a913d00e611041d7802d02ae213c05180410f62038c06e910d06c60fdc0aa81cf0ad6186c49b84dd0912042409880852022) (ReplayFast.packedGroup 6 0xd560018d3a869f000c684433b8006342a19ac0031a050c660018b1a862f000c64f431580063412189c00319450b760018c6285b7000c68342d38006335a168c00319010b2e0018cf4858f000c5c042c58006332a161c003196d0af60018c788563000c58442ab8006311214bc003185d099e1338c8a8517097c5d0426783ea099c5e985b705130e6c0388c2b00823b541b290710cba19c485383e901a20ffc265821920fe166c53184e1001618648638e811eda1bc435d8133217a373c58586870e89099e1328c9b183a2e1c02792691cc243dc6544265990e097c5be42618eae35741b0808a84bf0134933425b80062e7a123c00317d508661d1842d070908566158ed5008241c4104d28b0b9d019633a806483f71b9c1e1406583c213c403292a70a9d07d60018c8883cb04b46454129825215ea0f1c011083e0f0a0d4c433035106b61f1920a835304cc2354195875a055c78c8fa282d70f8c52e414387c6095c06d8604823f32d42788cfa821301cc1d3810922a9046674287a31ea5044e42a86ea8213490c1968d8102dd03d606e88ba815748ac02090c1015503be07483ed0b0e0f441c240c18de6381c2f0837f06aa3a7a05dc33b1a9214bc0dd81b904e6198410c8266815706b40208f22813b1de47d9404b8dc22e145ba814516c9001e5b78119168d001636b80108007001420b800500062e848288fd116fa0104262804b013a016c56486b716da0a245d383ad00e213d45d285fb172e16dc8638011010e2b1c5618006813b001420b800500062e84828804b05122e9c5d485f1218e3f445be804100e20ebc1d3922b03f6186c26280e301b624dc26681a88097001420b8005075e012c5d48019174e3f445be86f70bf613146f6804b000a3f4437b83af175200644ee8ba6809700145c6800317424144020804b174e49740df800500062e848288b7d008249740ca80108097001420b8003000a2e848288041171a0acc5be84c5080e13b42788d8306ce2e92002c3af00b63f4403990510082001405d809d01562c5c0f2809d0ba202ac65a8b17075a01cc1d7805b098a012c67d836d03da0784892864113a9012e2e880df015632d401b83af003233f45888b17162a16dc0438cd5018245ac3dc83b51fca1fcc3fa804b00921ebc3ad831303be019a060c05b008203bc0398e2720be13b42aa855f14ca0f0c2fe91d7104a277a04ec849227a0ebc00c805b013a39cc86386b7018204246488d2118d603d47908d1a81eb44f402a83ad00e6334485d83f701c60d8c32485c5147606a2060c09d218e00441d7805b227a1adc424801902261ee406e82bd01ea047c2bc8209098a0eec3f987f510ce1d6c3f680670182164a08fcc5b12f2336a07acc8d18fe3144509857904120464157842b01e9044e86380111ce6212489e8055075a0ebc00c807300b6334464290bb07ee037407183630c9217141e1915f0db61abc4a5409d909244f41d683af003201cc02d809d021232fc6488d21245a13143ad87f5077605ac2f58a3b03461924266842d1365027642483af0032010489e83ad02261ee404e8f9703fe037408f8143098a0eec3fa875b0fda019c9168ea90182078c657414381c60ebc02d8d19098a0af41c482970e020ee4914411f991e31d43d48c7e813b0ebc00c81130f72027406e80e3037e212402083af003213141dd87f50ff61d6c3cf80671d52088412d9119218a48b40868e3918ad044e42483af003244f41d6807300b610b46688e270b06417c7a18e2308da133407180dd026e0f0c1dc915f12961abc00840bb800612cc00280031fa2414405d88491a2233641d780191a26322c2fd8579031e2c7c26280df07761fcc3fa87fb10ce1df43ad87ed0f3e019c0ee80c1023e164c0ff820922320044086924b030605fc63281430152091467640c189da151c34c40bb875e001400c80031a263f4465c8c8b015633dc42480c11a2100168288fd1000a044a04ec0e301ba004463a81bf04ae23e41b381ed191e078445e4005875e02ac04e90c70512004405d8cff0ba233f41c580051f1e13b423c820919a9001686380110246036401a850d20be413c00283dd221e1fca05dc09d0512431c0208073075e0e9c915861b0ad607ec05d80dd01c607d464841fb8c36068c3808aa5090a136c19b80e681770274144922b0ad60ebc30d90c701ba038c05d81f5192502ee863801121de1fcc3fa88670f5e1d6c05d81f5835213346ff41a9866e283448740bb9cc2003c63f820911ce44848df808305a6229a04ec0ab013a33fc0558cb50ba2010405d8cfd24ba00440df819581c6085205dc57701be00dc1c580ab008217c487780050fe61fd4433877d0eb6019c0ca8ced0176043c1ee8d3718c10276020809d03ea3c8c0f6824724ba00440df80dd01c606a46498215198106a612d80110bea097c63a8cbb03f613140918f21077606a462b8a0d05b204cc36588aa84bf078412b88bc84b7004465e8215191d07d604e8041227a0ebc02d842d19a206b4123925d09d63efc00881bf01ba038c26692630786187c2d783370266461c0fa409d80820e9c03983af0b120274791861b03461c04552848509b6039c62f83371f2e12c417a884f2366265204ec58900b606b42b5825b1926330469184c50139096e1d7805b035a16242b5861b03da334487780dd01c6)) (q (ReplayFast.packedGroup 6 0x1040d983990b6e021c876836b0c0204645c6912509da2e841ee84bb024a04bc0a28b6d026208fc1178b9682270fd433a867708a609b4089428b81b61072132cf83173908665a691fd174506fe1ce8d6e836717dc020808b010e17c40df804f088206cc8718c8f043231d476b836504c9086602090e3191e016c2db80dd042a166464341b3810e17c40df804f0882022c2db8c91043231d48768c8f080e0992097c0111cb21ad409782570366165a10cc1bf008e0fe463f41bf81160a2c10c928d010e0acc76b8ef70a263af410d81bf06ca0efc1e483c7021a0f742da8fed0d520f842528d1087c33d3406f83990976168c2298141100a20243ed87ed07c2442c20c42b380b6022c1458219251a17c42db82b3083e344465c909d042a33da20fd28d03da016c06f85b70976038c10a859d0bfa107c2a7c1e104c3231c1e388c084330a2c04585f104c200c401b90e317be2fc476b8be306ca08645f44261873217c402382611e050a2e04585f70a9e021c87681bf0b6e16fc203828a8b7f021c87681bf01be16dc25d80e3080e16742df85ed04be33f22dfccfb006a16fa2a7c5f7011617c415980df0b6e016c2fd85f50976038c10a859d0bfa17b42a7841e8bfb32f467d80370b7d17d602385f48bf7011c2fa804106d60d24300865d09f6037c07180710b6e12ec48a83c101dd17de043809a8567021c22082b28beb344c65c83f919b1022e043808a8be3021c225c07701350f862db83e10895175607185d181b61672224c36b0c020d2427d850b08920fb41e991ba8b9f3b4437445cd86ca0e6c536834706963efc22a801d0dd1170649c83cb129108261b2907104120d2a25fc53509da420c25f45bf8d26368a2ddc3ef02d516ce25d85af9f2206b2135ceeb04d6198482f45a38eea34e22cec59112320f1c49b45918bd60f24333457b913e0f1c45144bf89da12fc86781b68ae30cf403587ee828b04540a28e79105515ae7cd87711f65101e876840707c1066609285770bde1ab47bb880d1012127c3bf91d10b22066405f45679d5a3a422afc3e304a23cf42294541825e15022a7d09d19f9152e30b83c28a8f283c35b4519808614622a0c0351f7105ae25d816a87f70d941fd437b86fe0dea286c7e7003113d615b862489df0adc7c944eb9046006226dcd73003113666c98018898b182400c44bf89da11da25bc075022e2f04038810f179a01cc0a58bbe89670fac50f424ba2da092a256c043150d070e1e981c2894b336410c8cf6851734441458cf6890f403c36c4479a1e635fc50b4407a1da101a1fcc39907f1118e5488883201e1b64820850b068d112e68c87cb19f111162bb82110bde20a2221c42904a23cf42254155a1ce0f8c06e84a502a90b36647820d98ea427464340b5841a2bdc3b587670f4e1dfc16689b50169105e2f786e707650dce7e58af6816b3b7c01d80b4856f0e7c00c42b3809e026c08c809c82cf03441ff411980820284946836b01c604648628221019619c43378277050e19ac0f48b0d0ae1032e0998a0f06d644941f480410c0213ec7ed8e6d0d860adc0d4914b0996059c13480ca8357048c7a6411981c60dac89283dd00821804276928d1fb6046420b80111f2e07fc1cc81ab16da316c0238f688357051478b8373172d04661ee8041058209ac11084170356046462d41ab83560dcc5d341ab856606aa21ac25b1ea20b72215c0db0b7d027604e81bf186a16dc0df8297051230b47ab8b60837f16dc0df80a105122e9454c8cfb1f06111473041bf8b6e028414490c7002216dc071842b02663bdc11f81bf01be3d5c66a8123045f08bc44b442b886a3d5c215443596da23cc5ce41bf973a2e9c5548b96813b027461a85b701420a246108b61185a037c2cc409d8b6e110c050828908c6107c020925d002210d45ce80df01c602740df81330b7d110e2db80a10512110c231ccbd089f2e9467d80df006e3e2c6fd8445a1ee3462221c41f03da038c21a8b9d19fa037c0f085ed119a0f244604435a13a08645cb409d953202745ce842b9ea2318204ec399213a1f2c5b6809d0fc9107e65a825f171903c60788cb4882f315c7a88b8c8357036c0d5440780863b541b2907107ee4a7c72743fb87360d7c93f801b20e10fe61178d71131d0fc63b08f6a87cf131c89443e187360d9472780431daa41c428183cf07fe0ef6142852f15290eee031805919e50ede26886d4876b0dac90943b390d612144a64065806e01921d8d1c50eae3c0a1d2c4cb16490da664b877284cf17cc73242198f962f147b9404f9916099c5e9804f182a07d41b4839b1c2a3be410c8b7d0786324464680470dce17bc2bb85c118fd08661b48d8309f644941f48fdb21da0e6c5368e1500e2132c83f8219001639b4542900f0d4604dc0418337037e0f82027cbd3009e30645ae83a503ea0dac1d843a5a4d2306a027c1f5009e0e921d8c0e3075d013e1ce84cb009d0ebe83f800b073a3854038842d070a132c6f491251b060fa49238e6d12261a746e080cf21790e966438adb16f9013e2168c87009e211c3ab8e6116f90e8e9238912871b0e8c5a6408b84b6011c1cc8e610eae35741c6808a874728745f44003800638121b8c00306e103f600180fc871b000c6ec438b800631ca1c4c0030c050dde001867886df000c6734367800632821b0c00315fd) (ReplayFast.packedGroup 6 0xe7c0388385098a10c404f85ad028a0d94838845509b10e8e88c80e30afa00641cf8071070a13141c983a9074616ac82f43a3803201048388985251a0e7c262857d0b5a143c1d1868704e625b21d4c3d105110e8e020912520e20f1c3a5881d1c52100a1c9c0190b721b2c26891b7068211ba1c8c57d00320e7c0388385098a1174041900481ab05a444880d512a90e1e7f0838485fb00641cf84c50afa0ed417e90e485cb28dc4229002813f00641cf857d070a115c172842f08b2027a172c019073e13142be838508ae0dec22c91c309b105160a28a3685b30934127826f04f2296216bc871096e21d20a2c6fd06f609fc6ce40a1807a17dc0208e21028a022c05080db17520b9400880351e060b2625d83e3024a1d643ae8e030efa1e7422980bf05b2396a050c03d0bee0104710814500ea022c043843302663bdc3d580e301b602841c3803505ae0b221c3cbaf08562e52172c08b1a290b5e0df84cb070d0b260458f0d1a39051603a803d010e15f400c84c5073e2a6c1c2843b086605140208289069a41c436e8580851341a426983ec811b0e5c2628d5d0fd6023424182290dca13ba0a2c289097600f42be801900ea0e7c1c28421098a2a6c785814500b605c426d85ad03fe2b045f74289807a15f400c8075073e0e1421984c515363c2c02d817109b607fc5d08bed1a1e011c16b417b824e08ca077d28b01dd035606a817b02e909962e286e884ab0cdc58587d8847745c43638622846b0b9423a4221885a09520bac8b7136e05d44ac414b808201c41cf842d099637a4071814a83d70f4c1e892ad23ca3cca0d5c0410b3a227c041839082bf44941e38922829703c40978e2724a6388c82f836b0cae01c47ff858304b2132c2168399108206ac36d412f80161b741b2907e81e301c41cf8433141e0e1407885831fd612cc338866b0476244c307860d1b5d032e265842d080242f201ec12f0bee00f40458ba916720cec428805b006a3d4463681330196347426581bf1c9a0fa47b684e118560ec467f40cb81162ea47a88c6d006a037c0238b390676021c78a8e8b024633fc00882892456032a01ec12f0bee021c01e814b01c6016c11a80a106d60eba0a5c087025e17dc01e88511ffe160c12c83a9085a016c0a5815f086a12cc265905f1e620e6472f8657108206ae3078b0b1b9e1a1c8b8414b9ffe160c12c83a9085a0e4c71380a1099637a201ec5f71a5a04bc04380db01c600f40b0885100b6021c078814b17463d44633414b895e052c45b40f1873e0f1c1e582c9224900f606d85f71a5a0e7c097808701e2431c01e860d0476032a078c13310a2016c0089119044239cc0788ac903562ca2078c433070a160c259852b1c1d00f609990c7223207ac0ff80f1007a113c1328ba31a3633e46b48cda84cb3c341324399826e431c7a1846c8727417c0998feb229e13347a190b71cbd0da6278820510ad0a5655284c70cea24e20f5ca1b073e01d421983850b060d9453684b3222641c41a386c3008618da0f1c673099104be0978ba103c6343c1b490fe83c704bc5d080df0be22fb40208335011634541cf8d1300b6038c7a8803518ca10e40f18d1121521d5c0f5884719ee30ac1b282091da640cc1d141eb8946133c0f5859c83c7214419a825901be016c1b586210986386c8928cf70786410425183dd1b4624742ce875d0e2e47d2097c12f1a5905366f18f76825f17dc0978ba701be022c69384bb10a2038c09283e3052a05146358d1b037e09640a68d2121521d743ce87ff1ac205ac8fb814107de0f0c14181f0829b01041b584c30c02142c36c891d113e04c40f140658bf20192097c08b01c6036c1cc812f028a3472097c12f029909868078518829b053425d8295028a319c5d1924b0b5e00420a6c4bb03da101c54c83e3029a2e8c7548260825f0e7c020885100b643b41b586210c02142c8928a9909da0fb41ee83d1070a15d4097814519f104be19e83930ae215ac65d8c67024a04bc098889e8733036c071885101160e645d48f51024a0f8c63681bf0b660044098823111410e661fc839901b6038c25d84190c1e4944267812507c61c4220cc4bb078611e43568419083b17e433a85c0883312ec5d280df1ea204941f1880718d2492c506439987f2101c0f680e309760e645ce8cfb196a037c2a74399873a0e641e1860f07eb1bcc26783f4880f01046158b3120e10e6607183bf09762e9406f83990b390fe61ce836b0c1a130c70d83c30d5a0e6423143bf87c6049406d83be87eb3634824837f0fca124424e43e19562223424343bfa3ee3a247bb439987c6049406d84bb0d5a3ddc40388090e4a26321c8ced30692236c820858f12390b2611d86408567022c6368f5117510a2e05e8596847f007c22442339b4e01f2118d28b1eb906ce2fc82da8117022c0d98b7c845f11040938bca82330f2c164411392460f2c493408b8116044c2fb804121c606cc043822f0bee01048718118828b0f8c09280db1e26000414541198976110407185f7008206cc2db808700b62e940a280db173a0b7c28d8917078e24d2089c08b00b617dc0d983990b6e021c5d380e315862b1c2bb8119174a17b40a28b9d0f96146c1c887dd0fc61f8411882331c0620bc3ff822f0e9e16f40b584c9097604941f18112845f02745d041458512085208cc0db0aee))) (q (q (ReplayFast.packedGroup 6 0xb162528eaf08a109ae12d80e305820b0c091826b20b90ac612d82b1160e3bb43c38cd10589106e20d9138829b05348e843b983da0dc41dc88cc8b67197441845af80e6333a2d1c4a90d420524387403d807a30122c7c03d15cd160601e8af08af300f45754151807a05422b8c03d186d15ae01e8c308abf00f45b0454f807a2b922a4c03d1811150601e8c068a5700f46054523807a303a286c03d186913be01e8ae889c700f461044d5807a2d8a269c03d16b912de01e8c1e894b00f460a4491807a2f0a241c03d188d11d601e8c38855700f4155446f807a30f2236c03d182d118e01e8c2688bb00f46094453807a3102228c03d1865113e01e8c1a889300f46254443807a30b221ac03d183110a601e8c4e883f00f46084419807a308a207c03d1849101e01e8aec880300f457743fb807a2bca01fc03d007d0fe689180591bee3b821fac5f9069d0fce1d58073085a0e147f784a1099a175c13086fa852f00f414b43b18eda1a821d7c3e30c5d0e8e3738395096a47ea1cbc54909910dee01e8019007d034654a83bd01a248ac7a5436387e6205c6da43318c2e19fc2b9429d853a0e12107c5ef05c50676107819c855f0274027429d9b4a098424b42658c7610dc1308dc9092d098621b92a8848718fc2c38878842f01d42e742058c36068a0d6c5ed1749061601e8c4c807f00fc14b414385820abc04f889a82530f8c06d8039097618ba01fc33500e600fc09481f509760f8c09280db0146061416e813101c6050c45141858c5e00d412d414391423fcc26a412983ea04941f184bb007e096c05180411c420b74214868a81770dc40f688c6807f00fc1a7836f03ea12ec0d688090efe0f8c06d81430586201419d85770d6a01cc12d80e30886150416e80170026437418a83ab087209841c28231125500fe0fa80db040a091c1b7825b006a0b4c01f82cb0592368a01fc25b01b60c6402a83a7025200fc10d82c90bd2144c75e8953251602ec70b836303b20f3c125412984b600d41618257025208040c287830f4e066c2f48370840b01dc09f81f5007212ec6ef91fd20621d9c18a84290efe0a7416e41f78efa1ebc7bc80b683d7003c43941b3821e05244484159887205620d5c57d153605c20b3c1b30345053e35684c11d0502f60908579041639a42cb871d0179051e0918fe6825b051c67f411b9a7e49a4698408b8d5a022a079c6d708b23af410f40c580320e7c262857d0a0e0312078c019073e13142be85df1b56426204fd1871f3a0e12046c01f04120332045c12d07c635f473f40878a460fea042d0f31afe40aa035c3590b0612ca023c223029500f601e808b192600f4696806b008e17dc9468c8e808f01ac0468d2d02ce011c262857d073e021401e808701e235e404f875681e30214696806b011a00f40b3850d010e011c262857d073e0cc463b408d811a059c023806b0afa34b41cf84c5066102360468167010a00f464c81f717ad023601e8167008e021408d8d790eb206ac0fb803d010a34b40358167023607840238d790eb206ac3be8757006e016c078839f098a0d941e684a30afa2a6c1fd852917b6108c0468243029e2f041148171070a13ac81585ad07a203ca0d5c76517b22b5c641411b807a34b403583651dae059c0428bd103ee31ea043c57d073e01c41c28041098a0ea4838406b807a324401e8d2d010e17dc08d8b7d008202146438c8b00e201ac63f8c8f0af20dac30087c50a163234261825901c603741e186d920d9046e01e8c9102ce00f40438c87023631fc63a8185040a3e3208dc03d010a021c0b38d2d0bee322c643853500e20e7c0358c7f0af21f14646811b08f20f0c25c86750d5a17e40d58261156206be1e48a92835742dc925810d0abe314208dc60f0235059e01e8b7c82370e7c1fa40879a5a17dc042808718560d94892865d080e0fb43218620810f34b4043803d21da323a043cd2d010a14d42fb84071a5a17dc0428087001630ac1b291250cba0104038839f07da08241e8826506b5021e696839f06ca0f3425185f71856449432e8535010a00f407483ed010e059c9288d7f023607fc88c810d01c62df464880dd0355059e69683650bee0e7c8928085185619741f683cf06ba01140b3411b879e038c29a814b010606bc10b81eb1326046c6284167810e038c01e8b7d192231fc64680dd1cc20e5c21188631ca9052e51188db081e28aa078cf0b04a23142076c0dd1715027e7748c86810f021401e8c8a810b00f40458c930bee01c404287d1007a021c0a581f4810b17dc043809f007a021c07680e31a5a17dc0788c8d008e39843b7808481db17dc04380ed013f0e4404f40ed8bee0104038803d02ce34b41cf836b0c022af455f80ed2249059e2fb803d010e34b455e8abf170a038c0788c5102ce11445bf4167873e01040388365185641c48db8d7f07d212cc320891309c6059a1acc07508660e12159ca2d143200ac51440a1898a15f426d82ff0b5900f6050803d05650b961e3889e807b028401e80870afa0064262839f0bee01c41c28041251a051404f8391027a0ea410e903b20be41c41729004828b01042be8019073e01c41c284c5153610b41d4905f20e22a244fc409f8082038c00c928d0a1a15f41cf8071070a13141d1837b0a123d2c1ac809f0752135c40e409f80324a3428480410afa) (ReplayFast.packedGroup 6 0x3cc2d6400182062df40148001168e2d545a88b57022a204a000c0730742040c69584fd03e627cc2be84c5192a1a7c64e8001098a136c80280c50e5a1cac830400183fe040c0888d2b13e610841d084c50afa2df40fd81f3192a1b940b08001001a01fc3b18d5b0fd63cac5b884af1dc907ce1da80e91939058664a86e503e605845d8881316e5058625490c90ec61da43f5879d02c22dc40a48f3b090107ee695842116fa493c5d941039a5610842be84c507422df401482490206006c022805500a6024487184eb0bc61b946ce84db069a07fc1ee820103e62ecc25d81fa83e714cc0f98bb084032d445ab81f3895e0582081c4c5074201cc08181ab0a26141c101827b03e642cc56981ed20ae1582081c249098a15f46958201098a15f42d684db053200a400f8043043e136c05082eb2132040c04984ea840713140d583451bc108061d4834c83f7419c5d941f9972e080c5c641c18132096a0a3c1350b4905161d0843902ae2882084c37f1929041e38086ad0bf219d434083e081fb3dd4695409f89220d9482b809f00860254059c4ad0411027e4d38a46812b0d9402a80430212393a02ec295078501665e98247169a16241db83c301ba038c263804b044643b423c841d17e1012e123849111c2132c1e583c7071a239c02a85ef0bf22fd46b18bf080530514160803d00e2012c00c803f00ba002c02c8133005210cc0fc85a90b4e498c0d98cd1035208b47c740598096006401f8059063211ea02cc1450096006401f805907d60fa41ee803d012a0b74158809f067502560258019007e016402e800b007a05141b382bd05a20d846288fbf1aa2334418b405d809600640fa833b007a012c00c803f00ba016404a821b028a0fac1f483dd05ba0ac404fc25b03820b4a04ac04b003200fc02e805907d60fa404a8465028a0b0403885b50b6213fc2898eeb230e016c1fc40598096006401f803d00820514160807120be0d2475e84ff0a1e141c775836d074e44f4860809f18e20e1450285a100b20cdc7148e0d232a3eac4ca884e812b012c00c803f008200f488c809520be0d2427f850f0a0e16ac1b680552182022204acef7009605141608ca501c6025416382bd01ba095c0a38898812b012c0a28ef704d5017601e804b003200fc0a282c100e204cc0148433141e038c93181b30166141c0fc805d070a16b46688f871bae025435f845f1c7a36e407e8107057609c443080e70612048c18941f98096006401f81330866498c77b8a0f028a3efc135836083670e9c89e925a8167012c00c803f02663bdc1b881ed028a0b0421987ab01c60db40594199991e346468881b519f505b66498c8f041a2df20b0c38f06c5051601e8041002208747cb809906f504f61958ef0820b07d412d80f1862a3a2c16540b392ca230405989c681a31eb415f8327012d020650089fd0e0627fa02ec385012a0412025c099007b07ec15b80710afa0e1401e843b06b21314144804103f60adc038857d070a00f421d843d098a2a6c04080d120be41c436e8f58807b00f40a281fa807b03c401e805d027a3bdc77584e302c20044091825712a2038c82e804a827b00f402e816101e207ec262857d09b64a4c0cc80e309c610ac26a854919d603640d9405d81e207ec1c8813c807b03c40fd82b700e215f41c284c500ba136c94981991f3a00f202ec0f103f60adc038857d070a13140b6839108623bdc77581f9007b134c628846d089e107c22e803d00ba095c43d416d83f60adc038857d070a13140b6900f0d4a401410d820082db03c40fd82b70afa13140b69005043607e4100c0f101c6134c628846d089e107c22e803d01ba217c02e416d81e216ac4c440f1840207ec262821d200a1b4c26d82b700e215f41c28a9b1d1e05b476884df01e108060fd814503f6131410e90050d8215f43bd82b700e20e1464e81fb043a136c81d808101a201c40209071018907ee0408474833313142be821d0436196c77585ac81a3006415540b980e201cc2484081852e157c04084e301a2143441f825f088502062af805b052e16dc03884a501020664221839b251a01041b291251b063b5492e8e2109fe14442b585410172168c2284199852e0664946850c833342742af408188c6004410084a5031e02042af8a5701b203440f6850d03c226e413188ba81a34a3414b4081852e4a342a7805b0abe066404082970b6e01c4286909d08860e6c6158ed506ca41c427f8cdf01a23ad20ccc21b09c5027614b81fb009e11042db855f00b6066428687cd013906662af84a501b2013c09281fb06d644941ee81990786130c22882c5100a2024009877f1c6907ee252804f088216dc02d855f09c643b42868f57013b0854221404f80ee013c2b5809d21da138c03b81fb0a6a013c04e856a83f701dc02782af0ad6157c02d854f00820dac3008fdb01be449427d80e307ba0fa432281fb0bd617bc83f83c308a2134435d8787035215020fdcfdb00b6153c020860109f631c41b5912507d213b42db82e3026e1b0c23583a507960f04268845103f60eca171c18f14ae004465282e30a9623fa157c491055e120a1e2c4bb0ba106be0d78487110a0f1444445dfa01e41022e7c659090d17061e483cb15050ff61fe84030c5a09d434345bf898a3fc22ded0f321aa3cc200bc0e311b5004e00b80132325)) (q (ReplayFast.packedGroup 6 0x9642658491007a37a40209287025e388c92984b31c9a417c7f581370cae095472f8841079208ea060c21100663fec6a981eb0ecd02f625d83ae815f24fc29e8942813b193c343408b806601f68998ea31b45013e027857080d300cc7eb87690f3a1d9c3ad876b0f4e049c108807d001e017c0ef83330faa1f4c13684bb02fe030c03486ab084e41ba034c0691fae1d8c19f81270422022c1ef9066811708440348375084a1d340c3819310221acc741400f801e022c0ef828d0335022e3aa833280fb0a4c06b89d28073026c23a809d007a15c2000c55f00022e8403e8ba3019603949004009a22604d43618e99015e3d1c37140018072096c06580e50742002403e800117462e9c5cb83c316fa04848ee80db0ed61d8c3b4849f0f66356c3ce86a116da10cc7c280bd028213b46b58a17171900e6065803901ca096c5be812100fe1d8c6ad80e309a201f400081c11746113425780db076e075a039c0c12055002604583dd00fa00045d18ba7175215dc1ca80731742070455581c1169a01a403e8ba306f200242b3407396fa096c2af80730742022c5d481c1169a01f45d180db0242038c07584d108c212147b783c281d7038c0e08b4d0242036c03e8ba3095e00045d3808b175215dc451886908ca3acc5b691b301ca075a045c3dd00fa032c5be825b073e157c0398ba31592016c25780eb0c9619040718121011503ae5be80e501d5042613b828703d2478a075c07d174614cc5d040e5972e00041058ba6819707045a6407d838201f45a640c19b02281a045c0db114501f60c191a304b6022c1b5807c811701f412d84c300fa2df412d808b0c1a17ac0c183c3175215dc0608ba1024e1ab40a68d4107ba00c41a440c180fa060c12d80c11ff643b45c640c196fa096c26581830aee1dac3b3849f0efe16548ba86a900223cc48d983dd0a3e2db2045c25b073a0f34251907f07862e84045818280fb060c5be825b00fa049c864876b0ed2127c6bd80c1099e2e941e186ad0bf23e7c72040c1818201f42af8b7d04b636442f584bb01c903065be807d21921da46bd879d0ece1fb425d855f035a060c12d83c906ca03045d280cb078617e407540e596fa175412d40cb83c62df2060cb7d024e096c1ce86f3028a2db48a186a90e8e1d0419782a303021a1c0a0862b0212127203ecba10382026c0d6825b09960e7403e81f906ca0f3203ec1ad04b616bc2c18073018216f421684cb073a000403e800b0b8e06fc24b80cb03f6370409580e3025101f60d6825b0b5e160c03980c10b7a10b42658183073a07041e680e300fa11a41a084f704de09ec56981ef01c901f62d7857500e610b4265839d021a01f43b5849f03fa3fbc6fe82070bba3532103c01b06ae0d420fec07309960e742168de9011e055c09c81290686378427c412989963cc417f83528183096c26581c10c1e46dc3ec809b012603040948220835b060c5d481ad0aee157c5d28b7d04b600e40908a7b23ba036c3dd8b8d0ec61d9c27680950fb61dfc50b8b9d07ba3cd470541f9879201cc847924320ae40542e2884f092625ea0dfc27505020a1458c8842830700045d340eb8cea03aa094c14513d604e208ac517057d03ae2e087be807701d40df400780e60e841c240018abe01cc12d83a100b62b240008007037e055c01d8ba10a3a42f47d58f310a0a1b44672403b84b60004003855f00e606fc2bf8f0b17522df425d803b078e0dac1b28ba50a5a2e74071851b23dd00ee0e08b4d04b6157c5be81270002001c03981bf0aea3c2c5d48157087211c45cb8ac3158e3b5c0fc8b8d1cfe00ec3b587670ed21ecc3bf879d01d6036c1f184bb19e202fc0bf8183014a0054053828d061e042c0a882ad0f2607f4115826c800f2db40008007174207045a6812916f9001e2af807304b60e8402d8ac9038216bc265851d1fd241f4798400196fa07045a68ba300022db408b80c8800304545d0855f04b600045d48007173a2df41d0805b159207045a683590afe3efc88e8ebd076a081c10f8ba50a5a038c28d80db11c907060e0855e840701cc0df910d02dd08060f08cb483e31bcc307883703e217841c18583019a3f720fdc42d073a37a472683cf1ed904ae520812a83e70f3c03980cd1b8209f402885d8837b06f40dc41b3863a0b9c2d240ed81be03b20b8c5310bc1058e1c28879086e39b20b0c3a100e60dfc14182610941040e07e923709b503260a483b0800f00041d0807316fa00a402a8365140e20fc89e905702c2022400586150206173481583eb07d23efc0d980c907fe0d6421889cd08b6116413a8c5f012e09a406a90d3000e2dbc5a741038b36040a044c36520ae44f441f8a0700aa0e840398d9109a242cc24285cd0a1e13fc2838d8102063ae46bf85b3077a213c2cf85a104e609fc044816322260ce46cb82b9077505865d0811580520862088d02b079e0ffc94583bc820744f427f85071b020ef4297878d109e09fc0b8816280030e840398029098a15f46958a9b0206000402a836521a220fc82b84d903da0f54079843f070e18a480281ff16fa0ffc13a8687088e04ec4c98b59176a36b45bb40f386ca415c1ea83a100e610c422b90b31491000608183a1098a15f454d8d2b16fa0004218842f018a3afc1c98f59021a2aec5658813159d0316695857d098a01cc01480c509b6) (ReplayFast.packedGroup 6 0x10e408582e905da038c003805f078e0f2449185b50461017e02f8015004a01c41a583471b82006c7b8816e8137026c64580db01aa000401980790ece0f8c06e8d9481b7000404d8c8b01361f2462880331de6094204dc0770136036c09d8001024e12ec06f80e30af5036e04d80011fb21d9c3f680250b7601c202fc02500be036c00a843904a6055c11f810a81b700540ab924300be213c293915a81ab0054012807104a6043406d409b802a035400080df00ee038c012807101ca04fc07585eb0136364426784890786247c3898705120e0bdc48e409b802a17ac012843902ae0f1c1b2836b019a3914085819705da0ba404d85b50a26259a075c851002a00940388157075616742518b3704c203ac1e48365117203340b98197121d03ae459891902e6241c39a8da881cb0054012807104a6036e046920c81ab1f2403b813b01b6038c44f800106ca3c0467b4071802a10e4003815707563e8c2508161099e0ca489f405f802a0154101924280a722d44918173121101465058a0917e50096428801500d60514012805300a2055c21c83ab000e0584066810b241a035407181b300e2177459b85c9078e017a06ac0df0001032e47388af11d62364476831b0d1a1c7c1c44075949e010c72785110691017e483891900562472029c851002a10e40299243078e177459b4053802a0154868820280a3214400a8025047201ac785843902ae0eac00385dd02c22cdc066920d0216169409882e9017e0f1c071800101ba236a012c01502ae0eac04b8025241a01ac04c8075027e00541d5914102ae025c012920d036604340358099008a009c00d80750002051478584391bd6094c15a82e905da038c589805100a6293c05f90bf097a09740ec80d501be00d4065805e81ab00040198ec900c303740004053802a01ac0ab83ab1f460f2c1e39141012e009490681b3028a0aca028c01502ae094c1d584391bd6450415a8b1300d6025c012920d05da0ba400385830366026402980270036213c0a28f0b00a22cdc1e383cb0bc214c485f8a4f05650146428801502ae0eac04b8051109e38043168dc108724504012920d05d201ac0868099008a01d40a28f0b0912171c6c8836b00021a0403080bf1e523944065c7591c06030e5f683c30c6a130473b40bf992215645e9409b91c222bc0b988d880eb214400a843904a6055c1d584cb217a3ffc7d1882d0bba160c8a0814703f501ae4288015075610e40ab8deb04a601d4035809b0146029e020914f229a179c862409b802a055c1d580a322a6025a03ac0150872055c1d581950146010403a8849019a483408581310b4a2134140823902b2370426e91250c16013a03ac015014610e40ca8157075601d404b884f00a20db46e0912480eb3c2c051807503fe4464098836f07160d3a03ac1f5002a2144114843907560e142ba8001032a0fbc06d833505a604941f1803502d607dc3fe407185da3b2a030c0e306a5013e2f08555069900f6428863b048500e604c8bd28047026400a401d81aa05a40ba817702f222c200ac01d0ad6129400080151676124200ac023007a00540308185006a036402780bd0a4601d401c829704b212ec1f180e3024a01c40af84cf21e6410421486ad1296253c392880680c300f400a80d9006a008c01c8f0b017a148a00ac0d900c2008c238829701c60f1400a87810efa1d743fe839700cd005625d80d9024a0f8c6ca879b1ac2396c1878035051e09446788f6b017e005400680a70ebe1d74164828d02a21ffc3c9879509921f5c33182910a7a0c340e2826c80e30a5c011839d0e220f32030c0d9024a0f8c1f387fd10061df41f8404f809e0a5c01c860f096e00042f580e301ba12e42ce404f852e00e430783c3098a15c401e83bf0a1900f614b8039250e008c01c809b00e20a5c12c803d01c60004267804f20820dac2528297099e03641e1906d0ae1013e00080e30136129425183e301b2057c14b4023803a15ac01c829700460d94228800102aa110a011c45123fa12448928001004611448fe8491003a360c32e83ed079e0f8c000803501ba0a5c1cf844306ba011403084a50eb204947aa402382aa114200ec0c3009e008c00e829706d64a1c17e90ed010e032c1a39125000213ec248805b01ca114c224844f214a103a072c00101ba4494248926909de10d420c8121016a032423780090a55032e14b839f07d20fac22a83850b0a160c2c780cb0af2101c322401d852e013c011928706d6030c00e8e7501d60d22011c00100460392016c04d00590396061845124d2110a05cc4f308ad015e1f4863700860d22011c023007a026a011c057004602e202bc057052e0d947278503008641c4061804f236e02141cf8a6d0966002c1fd85810802285485985f90361008e14b8057008641c41f483651c9e140c061804f236e02141cf8a6d00460d741af90b31a8e3ad428880cf01ca03ae23082d681cb01d41f4804f052e46dc1cf80c3079a172c07284650d862204505811710dd03961c18381052e0e7c23586a70366217443f84b680af0a5c1b280c3009e0e7c02b91250135015e02b835f01ae14a400e8eaa80af006c02b834b1d6a3a34294835a81af29b41ae835f216614a4259404f852e11d4220844b009d032e9348000809f124401e804e8187112c01c842d052e0e7405c83850b06)))) (q (q (q (ReplayFast.packedGroup 6 0x54023802720660d940119287219e007407e86c50e5624b427a80d509ce260a00ec139008e009c8198365250e0ff4867860f0046000407180dd00c6193c395892d010a088c50b864f125a0274395873907fa433c1a1822505fe1b3c17581bb07da139c95680eb0262047400e81cb195102160db8a4f11c222ec46f88ed08e63aa2031c001008e4a1c011802701ba433c3078085122202840db80628143214400a8027008e183c943808524ae0a8c3a386ef04de194c488903306860004011836501ba038c09c90cf0cd60e840ff822303760a6c78f91a909ce12cc32280eb07a217740898097009a05040cc40858002011c9438023004e0374867860f142e088c031c1ed01c6293c0c288d51176347c471402790a200540118047250e04e42db80010742009c8798085055211e44478d850d121a0486a850901ba0d1c13982710c560f2477885310bc203ac52782230126032a013c0630142009c1e140a1802a21441d0900f008e04e402a83652056035c26c903e804f005409580630046011c94381390742009c1e480a0804f214400a900f01ce19b416787c3027a3bc404b827904e2274400d8027069a04fc0dd81b905f608940628ea4827f005400d834d027e088c695857d018a0ea209fc8510cb2136c4ed84870c9636ca095c0630046011c9438139066e317c178817705ea3c9c669810301420f241ec870b036e293a081c01506ca40ac75a905680c7005402381390786018c1b292432056415c6c885cb1d6a317c0b5406390a200541e185bf0046011c9438139074202841e4812b00c6334c1ec81031de204fc52782230e1504fe4288cd302060ce41378c5f2342010c50b89e5036e062427382f3096611dc246815082070c7c191814d0d0503e600089a71d5203dc5d58cfa81a707341ec40a1808e04e41a390df01c6244a023c0150132011a043c1ed00023aa469480dd01d6055467d40478206011c2308182808f005407181030272135c09f813b0c1e028407c836b21da18040438109068e088c00f801b21be0a6402385730ada0cc439e867b0e6e0a7c29283ed222e190c0694047a1be135c071815f149e011a07cc0f902e207b20a3c0dd028e348207cc103027e04ec050813909ae183c07185b70002052c39e90cf0e6e1cc40ba80f905d206dc527818501ba032a0c2ca4f01c600040309035060222ea0bac13f0e7a433c26b87370606088c0b8c3c71c9d052e07181030272135c307813f0142060c38085b70002052c1e3834a8297010c1a18223149e275c65e80dd117623a447188e703be0612081c183020615f40ba84d10c1e04e40b8836b21da021c1118a4f029615cc4b9873d053e1cdc1858a328297437c0a5815f82be0a9c39884a703d1052e2be8a4f0446038c0a5417182ea040c2be860f02720f1c0b841858c8e0dda0b8c4d11c9e088c52781ed12e628cc24689d70e7a0a7c39b830a820700541ee817509a2183c3808139000e0f441e38e4f01c60a2483483ed0cc2194c0818627030a07b44eb8cbd091a05c460189a1016a22644548b2b11490616081862701c6393c30785690ae6088c527852503d20a841858a331129040e727860f020615a42b98223149e14940f482a1061628cc4ba410381c600040f689d7091a061206ac103002902be0578945129214e44a040af81aa02ba0c2c0dd114a229c2c588aa82eb0f2c0ba8183878e0d1a0bac851002a0e840ba86310c7a18e425980e882eb0054428818302720e8426b83eb02ea0dac87681090c8209bc13d81e923bd05d6428818521e6018c320824d049e09bc13c83391de209ec0f78bf702e9018e13b81e71c3e018a0c2c8510bbd060e00a8d2b0afa11541d4418186d6360c01541398272132c046417984de07bc8b640638cde19b423b8063168905d68208223060a0eea09cd28702ea285c82f80e3005621440128e4d1e621f4409c86cf21aa0bfc527835282eb214400a817506ca0e841a1808d09ee10b413e92731bc2023c24c40cd802a21441d0860f0de607c40488093093a126c1bf80cd1bcd05de26d84c50afa0bd42d64175802a21446c183471b22002c27b802a82e7345c70c4171995a350c60185331a8905ae0e9816b0e321c343938a7882d705ac38a8721156d05ae53a870714ed05a60c58a2482cb289c8f88a2f145a288c512847324e9040642885170202476c32241619ee23ad20afc1cd0ab637520acc01510a20e84265842d053905461be880f135a26920a6c58302e1051e0a68165028d05364a188e90b1a25220a3c8d511fa163447f414583c213c467487a5033904c613a8f2c825f1a3c00a412b85aa0c1c09587210e3229ba095c30714e21c9c55841178066106a085c015075a1bbc2c285e481d7042c07588cb0a8a24fa089cbfb1a664804697410b928a233429d894081d714dc29f88c881cb2f645ed815517ad036e428837f09c2042c28b858681ab14dc2a189468137144c28381ec811b005404c802a80bf10144624053919e1044463402b80020374029802b0276111c04d80e305ca228c25d8bd280a7026c5f6402b813600ac0118bec80570004011809b17a6037c25d83e310a20054129802500e202349068023027e055c21c810b05ce0bb41d5851701c6001c02f84e10a2224ac48480530226133c015405f802a094c0128071011a4834011813f02ae) (ReplayFast.packedGroup 6 0x11c471921b023d018600a8851004200ac26583a1085a37a42d7800b0132007400083651daa490c8158095069641fc1e7878d221a139491383eb1f7e07b40188645109e3db41398a4f0c32088c80786f10282043492b8745065e26f44d380f701ba05f403f402b802a002c00e802b1daa40ac08190791ee2213a015c0150042038c0058099003a00041c6802b19f2321c01580df095e33ec09681210b3a16446ca85ed0be61d9c67e83c3249a1b2c557402ba4d23234096808b1a31008600a8099005602141c6802102420792010c015000200cc04c802b0042018425784bb1a1d008600a800100660264015808501c6002c00e80210086393c16f83c7010e037c49a859d126614dc033408780660182010c015000200cc04c802b010a00840304085802a002c00e83a106ca044476a4021802a000406f800b03da026401580e30b2200841e3859d1266231c2a280f8804300540058099003a0d1c23f800101be07b401580e3010e2302005c015013200741d0836b0c020d1c00d809d012e002c2618e2b1c2a185c83c84a32516415c274867b0e6e005433980e90dfe41e482b81410041018664585671919008607183dd000200842da81ff00c203740728def131a1d9a030c00101be01840bd838c80c303fc08d400b90a200541b590ed0c02006c1d0809d012e038c00f83470132007400584850142018483c808508be244a042c851002a0dac1a3860100360e8404e809700160264876801f003a1214050806107d60fa405f80e30002031404280af149e184c2da4085849e021205fc287017d031600a836b068e02841f583e921da02641d08223043e400430987cf08c2042416c8eec810b214400a83a10a2e034408083270b4a02141e591b2815f02bc19b8dbb124204c2057c9fb015d0186428866b1db21e4415382a304ea09bc13881311d6a0d647df8a4f044601844908fcd13b611840b2406181c61694788806111b223b447087150785028600a83a1003a002c1b5834709ae4004050801510a20dac00584d707420d1c800801d0c02006c04e809701c6026406580c5027603ec77340cb802a135c22381531d6a244a062c851002a0e841b583470016135c80080c51b22007424280e300020464076889e8017005404c800b0055031642885ce80170054300801b0742027404b815b01c60dac1a390ed013200740008159099641fc2d784951b82122c800800b0a42155c0fd8a4f044611940b480af81da236a04ec01510a20dac00e83a10126027470a80af217a098493b40af802a21441d0836b013a38541a380af018a032c1e5845523b60212065c015015e038c1b5834721be0e8404e8e15003a392425540c5802a0e841b5809d1c2a0d1c00e8d4b010a002c30983cb018a09cc0e487910add031600a885107420dac04e8e15068e0fac1f480930c02007c8768099003a02fc3228a850a2e403c3da822309621cbc11e40bf84ee07a47f140af803a3dc4081409d802a0dac1a390ed003a4a2c0c0809d0796135c0578d4b03aa415c0818f5f04ea07a42b940af8ada15a40e4867f03d1027600a818106d60d1c876801d074240046c8809d0143194c010409d802a4a2c0b0854d1a9605cc2b740858ada15a4153879080cf019c83d81171a65019e0428d0e80bf33ec00084cb1a322eac0b6404786023482013c027118d00be209840d13c1009e02f88c280432144077401d808e04e4000802720660d9400e802f0042019c07180dd00a6230a033c00121be038c028c0dd118a233c20588c6804300544288021005e0074023802720660d943078023250e04e400083a103da37440f382a50086285c1ee805105c2018c25980dd00ce02bc3ac80d7091a3b0a031c27b02f1014600a860f1b7e034c2c1874b000e11649454021802a018c00e8047004e40cc1b2860f00464a1c1d081ff004207b44e881e700860144160809d09ce07340de409d90a207b40218819142e374415281e713a2000404e81bd0392071c08585e307a6160c280409d831e1c040d380dd015e051a010c0630046293c0239287004e183c00e903306ca008c031809d09ce11dc010834d07ba04e40508000805f018c00e8047004e40cc1b2860f00464a1c09c800103b200bc04e802109ce0d3423b83dd01f2028606580d7006633ec05f8e8b20f634f204ec1ff1d36293a017c1d9003a011c013903306ca183c01192870272000404e804d005e032c10080f8805f01340898851009a01140ec84770402139c0218a17038600ba04ec01503b2018c00e8047004e40cc1b2860f00464a1c09c8001074202744d38043142e2fdc1ee80cb0386028406a881b0642031406bcbff17ba30045fd84bb01be068206ac851201e146417a8e668143214400a81d9134e2fdc50b874b23821d24807851901421bd483483d101c60e1412e85d3162611dc0a08bff17ba30040da8bfa819700544288bf7142e0074013860f008e0e8473983e901961d2c8e084591c21032e0218063004e008c06586cf1b6e395a065c851002a285c1f48bf70086018c00e80270c1e008c02383a110361d0425986ef0312092c17781ba818b11dc27389e510a200540e88eb71095028642881d90bb617742eb847701f2285c5fb851922fa0f4435e409d9ba60002042ce8b1a5d018e013802301aa0054013860f0afa34ac2dc8970803b)) (q (ReplayFast.packedGroup 6 0x40198cf080e3002c0008e3b00e100860078021012901c66ef800a806f003c002806706ca01ec030807320e6443403e807101661362009c0370f32004c3cd40b990a202e2060c851059d02fe4288516816b214408a401583f20052044c089002902ce07980148163214409e407380e60052003c007002902be2d78014812b025400a40ab90a216ca052c85104c902861f98014813b21440a1409b82de005204cc0ab0029025e42881ce81272144196409190a2389a047c8510965022e2568014810f321400a408590a2281203fc85113f101f6695801480f7490c00a407190a21f42034d0570029019e89e801480c7454c00a4061909e005202cc8511ef9015604b801480a7024400a405190a20e12025c239002900e611b80148063055c00a402f82ba0052016c093002900ae1d58014804f0e9c00a401f8742005200dc0550029004e3d0819e801f005401180050a0e142c27d90ed06d6002c00083a100b6007c1e18e150c2e38ac26181090946009c06e800f17da32e4687802b04220484064884920ae08cc6328dd70282036c10b400f802a038c00080dd021208bc01880331fae38943b4879d02fe0504187800f005e0f741a4801b012e00b442880331fae1da46bd87670efe1d8c11780dd00b6141c29a90fd0d56004c0968223149e2254473813b07124abc2ee88ec801f005471280331fae1da43ce817f061e05046bd87630fd60cbc27682130786016c28584fb1092490c82b855307de375c007842321fa052435487430dca3aec23e91bb072a31b2007c0331fae1d9c3ad876b0f4e32ec5918b270422003c03481db034900c600a822f000200d45f7901f071a201440488490efe2fd4009c01319e100be08b802da0f633e2015cbed1972429467b4027802a007c1e184c307420dac70a8023000a141c5f98d1323fa346a00fc01500460014283836b00160004013801f00562fcc6898d2700663f5c84b87671faa33f2015c01f004e1c04011800521da002c276802b250e135c00f808c805733045fa8d150422049c0a7401f802a009c01190ed06d6002c00080050056007c83f85510c1a490c6608bf5214a33fa00fc01510a2009c015805b0046001428584fb21da002c00084ed0742007c6608bf5167234741088ffb18e212d409080d90ed61da41c2849f0f3a15d41458592803f0054428802700560dac380805b00460014283850b09f643b400084ed0742183494390970212128c06e80e318e212cc1c283490aea383c1118a4f003e00c4025807b07b61dac201849f04ea0a0462f85970d0a3bc435489fa8057005401180050a0e0dac005800117e6349c306909720fe33f45d58d1a804f005442887010046001428390ed06d6002c00084ed074216dc013802b005a2fcc65f812101b202d4008802f0072121468d86e7074631ac09a80e3115900e6428801506d6001428390ed197e008c5f9800b0002036405a8011074213ec285805b166a31c401c8384805b00bc005800509da008c876802d17be141c013802b041e00442db870100a22fbc1d18059178d014642880150742001427d850b00b6008c56e8c71070a0dac01cd07f09960564071855d0aa207ec0df812924863702017c005004643b42838a4e805b17bc2bb800509da43b40058ddf0ed6127c6c7859280572fb468984451971009e2db80050016000427684c1004e00cc7eb876b093e42841f18851002a00142838b35001600040198fd70ed235ec3b3877f024e016c1d081171f8e346c635816302ae38d405280da804f1c0401180050a0e13b45f990a1104e35ec01180050a0e11040058bcb0185002e00a8001001600e2010c015008644f41b29057218202ca005c00509da009c010800b192200bc00a8c93191e025412f8c8680170014289809b01ee002c1b280e30eed008600a802715fa016c00283a1004232446958513098a13fc28781ab18e203dc6288a4d1915008600a802715fa016c00284ed00563234016802f095a0082017cc7501ee0302016c36524d2321a015c025005a0d94015402d802a00940138c8f000a49446bf83c31c1207e4015c02d190d009e00a800506d643b42838c75192208440138c93212e486c6434027802a00142838c9121da31d47fd876b093e08441b584ed074215dc2c985ef0786130c70a8c8d004347f4645401d8cea099a005c2cd1925001600a800b01320074071802107ba285c1a3902b03da0f1c002802b00a20ff4013802f081227a2028c015011a3cc472685bd04821b3c721402b882a014a002c02107ba0d34018902b142e002c00e800101ee001410081e100fa3302002c015000200841ee8a17001603dc04c89a7205633ec65e80f907c6013469290a506e63cc40028d2080430054071800b01320004010802b099601840288a17068e07b41e4806301ba269c07b8923124a249c2638545078633ec65e8fab214a011a031c0dd1185014600a8061004200ac26583a1085a37a4071800b01320074000806700c607b4038827d04de49cc92b805080e3214428e8a4f044603d2031c01510a20fac1f484cb074209942168de900160074021806303e63ef40388fef011e056c05891a880cf005442883eb07d209942168de90b5e038c00081d901ba019c0218bf7049607cc28e8fbd044a36940c482f92301019e4288001134e016c28e8a4f0446) (ReplayFast.packedGroup 5 0x18746aa890c800b17ac0b383550bd60fd40d14001804600240008007071900060008009000e004c5f4800f17e200345fa91330fc61d4c56e805b00160014276801f01be00742cc83c317be133c289801080270234002800d0052001c00f84cb015e0294903400d8046001402d800915ba01fc0078bf1000e002c00080df00260d1400680150996038c02e4015800a0024005800101be2fcc0078bf1000e2fa402683c300ca2f7c28a84c70cea35fc00f8bed020e18d40d740138016000400480df000a003c5f89251078635fc33a80e31235001e02d8009001e0014033836500462fc4010800700fe00549288d7f17e638241e1400786ca01a400380cf1d6a001402d836500d201ec26f8021000e005c0a0800b0012008c5f7803317da12a4007800109da41c40218bdf134e27dc06c8d6100ea004a00bc9cd00f9001e1b2806900f60184007910d000e0f546a3806700b6008c0048017001500ce010800f001200141b2802317e201ec26f806700b6007c04791b701160f0c0f689a70066018401b907301622fcc3288f430bf20202019c00506ca00848db800f00d2007c01680cf018213ac02b83fe804300141b2807b001e002c26f852f1b860024011806700b6005e00080df013d0046052803d1d01003626780cc8013002c0008f010002002c00b8b3b0022008406c812100e2016c0ee80050a26140c28a818f006613b400f8cf719fa2c5458b8f2918e201e4006804900a21dac3b187670ed215d424f8d5b0efe36543ce8ced07ba00ec67c86a11b8e38dc630824500122c0c2cb403b803e01442ba800b01c6005c0088043001e132c798805d06a21b3c581401780160484000803300f20044010800f0016000401987670eb6368c67d4011801e001400f805b0022005c5968047015600ea023c03b001e005c59680050022143c27f805b003e31c4028808500fa119c2cd8f310112017a00bc01100e2000402d8005003e0784063803b0156005a01dc00100e2003c0058b3b1a51005e005800101b2001428784ff00b6007c63880e3010a01f42338cc1094613442ce85f30785004600780710002016c0058077000a27dc6ef87631ab600440f080d91e0208041b2807b00d2137c2888f4300763cc475486a118ae444c4298227002d00ee007801100e2000469491fd011a39ea008c00b0002003c0388ddf0ece1dfc3b587a70ec600cc002801f008e00441ee8e8d21ea13846348359007634a408b8ea8808f003c005800106ca3c0467d4011801e01c4000800509da002c65e80d9008e08442e180111ab63ca4780800d19f601ec26f8f4300e6349479891131d521a8463440738016))) (q (q (ReplayFast.packedGroup 4 0x364003831500520d3c013809901c6002419d8319218e0dbc0918547012e0b4c16e8003013900262db82050c361c0420b40078002096c06c80af085a001c16e810f00120cec0058029069e003482f84e1001e0b2c04c80e305b6186c1cc85ed06de229c041838b11cd003e005800d224a417c00080090676001c16e80a9021e01b412d80d9006a0cf40268f571ca20b6c3ac87571f8215942b1877d0fb60b0c07180b703223d3c89a400d8002096c06c800705ba00d41ee8f0f0f021d743c187a701c60b4c0058029069e0104004833b021e00ac6d182cb0036026416d861b012617b41b48e170682229c4a082c303b2020c25f400b8002028a004c0010146002c0048001000e0b74087825b01b2038c02d80010632024482f9253008202bc015802f016a0b4c00c834f0b060b742168003013a11a41b784cd091e0e646d8804e8007020c09b836f0716000c46b400b80120004169805b0632001c16e80a90056096c03080550596011419e8e510eb201bc09782c28013016c00083190122021c0578583000e00e4025802d01420f5c051804100a626a40c6812f07ee2a32003c025006202bc015800104b603640518029008204cc031914d218a0d3c4df809b017e08d48ad80ad014e0c942f3858704e602847cc81a909c203843c884890786) (ReplayFast.packedGroup 2 0xd3c00183dd07d60fa43c380e305ba10cc082802701320164004833a8007000c000800704b600d40784003a0be0004014834f000e0c54220825b01b2009c04c800505b6038c25780090676000c161837103da0ee405d88c3119a1c0439f873301720f9445f88d3229e234418882dd028a1ae2001c00104b6)) (q (ReplayFast.packedGroup 1 0x7d4000825b006a03640018335024a00141f180bd05ba01ac18a901f1b2a2022002c001007e000e00080a30002001c18a825b01b200d418c805b0052) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27357 : (runProg 6 (evenMask 217) (s27357,get4 s27357 0) p27357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h68 h72 h74 h80 h85 h88 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s27357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1100,Z5414,Z1100,Z1100⟩,⟨(R Z2220 u108 108),Z7027,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z2883 u24 24)⟩,⟨⟨(R u72 Z285 72),Z4550,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1388 91),(R Z5770 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2405,(R (R Z7415 u80 80) u85 85),Z2405,Z2405⟩,(R Z3099 u108 108)⟩,⟨⟨Z660,Z4989,Z660,Z660⟩,⟨Z1547,(R (R Z6354 u24 24) u88 88),Z1547,Z1547⟩,⟨Z2574,(R (R Z7659 u24 24) u88 88),Z2574,Z2574⟩,Z3264⟩,⟨⟨(R Z801 u8 8),Z5123,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u101 Z1902 101),(R (R Z6785 u68 68) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u101 Z2734 101),Z3417⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3799,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5463,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2276,(R (R Z7083 u24 24) u88 88),Z2276,Z2276⟩,(R Z2911 u88 88)⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z4912,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨(R u91 Z1425 91),Z5849,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,(R Z7466 u80 80),Z2434,Z2434⟩,(R u121 Z3144 121)⟩,⟨⟨(R u10 Z682 10),Z5021,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1585 91),(R (R Z6472 u24 24) u88 88),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2623,(R (R Z7682 u24 24) u88 88),Z2623,Z2623⟩,Z3280⟩,⟨⟨Z907,Z5179,Z907,Z907⟩,⟨(R u101 Z1988 101),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2786,Z3489⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3854,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5507,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2329,Z7140,Z2329,Z2329⟩,(R u121 Z2943 121)⟩,⟨⟨Z512,(R Z4942 u36 36),Z512,Z512⟩,⟨Z1500,(R Z5976 u68 68),Z1500,Z1500⟩,⟨Z2451,(R (R Z7510 u24 24) u88 88),Z2451,Z2451⟩,Z3193⟩,⟨⟨Z724,Z5043,Z724,Z724⟩,⟨(R u98 Z1752 98),Z6614,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2656,Z7836,Z2656,Z2656⟩,Z3311⟩,⟨⟨(R u27 Z941 27),Z5322,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u72 Z2046 72),(R Z6886 u80 80),(R u72 Z2046 72),(R u72 Z2046 72)⟩,Z2830,Z3564⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4078,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1351,Z5661,Z1351,Z1351⟩,⟨Z2368,(R (R Z7334 u24 24) u88 88),Z2368,Z2368⟩,(R u121 Z2982 121)⟩,⟨⟨(R (R (R Z612 u68 68) u74 74) u80 80),Z4959,(R (R (R Z612 u68 68) u74 74) u80 80),(R (R (R Z612 u68 68) u74 74) u80 80)⟩,⟨Z1521,Z6082,Z1521,Z1521⟩,⟨(R u121 Z2519 121),(R Z7606 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3209⟩,⟨⟨(R Z772 u80 80),Z5076,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1815 u97 97),(R (R (R Z6736 u24 24) u68 68) u88 88),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2686,Z3359⟩,⟨⟨Z1005,Z5382,Z1005,Z1005⟩,⟨(R u44 Z2129 44),Z6954,(R u44 Z2129 44),(R u44 Z2129 44)⟩,Z2854,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3745,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1104,Z5431,Z1104,Z1104⟩,⟨(R u44 Z2227 44),Z7057,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z2888⟩,⟨⟨(R Z322 u8 8),Z4662,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1392 91),(R Z5776 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2414,(R (R (R Z7426 u24 24) u80 80) u88 88),Z2414,Z2414⟩,(R Z3103 u108 108)⟩,⟨⟨Z669,Z5003,Z669,Z669⟩,⟨Z1551,Z6372,Z1551,Z1551⟩,⟨Z2580,(R (R Z7664 u24 24) u88 88),Z2580,Z2580⟩,Z3268⟩,⟨⟨(R u65 Z866 65),Z5141,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1960 37),(R (R Z6790 u68 68) u80 80),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2753,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3816,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1148,(R Z5469 u36 36),Z1148,Z1148⟩,⟨(R u37 Z2285 37),(R Z7099 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4918,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1430 91),Z5853,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,(R Z7479 u80 80),Z2439,Z2439⟩,Z3158⟩,⟨⟨Z687,Z5026,Z687,Z687⟩,⟨(R u91 Z1592 91),(R (R Z6476 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R (R Z7686 u24 24) u88 88),Z2632,Z2632⟩,Z3284⟩,⟨⟨Z913,Z5189,Z913,Z913⟩,⟨(R u101 Z1998 101),(R (R (R Z6827 u24 24) u68 68) u88 88),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2794,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3866,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5548 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2348,Z7163,Z2348,Z2348⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z548 91),Z4946,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1504,(R (R (R Z5984 u24 24) u68 68) u88 88),Z1504,Z1504⟩,⟨Z2455,Z7538,Z2455,Z2455⟩,Z3197⟩,⟨⟨Z728,Z5051,Z728,Z728⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R Z6716 u68 68) u80 80),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z2665,Z3315⟩,⟨⟨(R u91 Z967 91),Z5345,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u72 Z2056 72),Z6924,(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2836,Z3596⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4095,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1357 u74 74),Z5735,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2377 u102 102),(R (R Z7339 u24 24) u88 88),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),Z4963,(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z617 u68 68) u74 74) u80 80) u108 108)⟩,⟨Z1534,Z6136,Z1534,Z1534⟩,⟨(R u121 Z2532 121),(R (R Z7637 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3233⟩,⟨⟨Z778,Z5081,Z778,Z778⟩,⟨Z1850,(R Z6746 u68 68),Z1850,Z1850⟩,Z2694,Z3376⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5390,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u98 Z2148 98),(R (R Z6973 u24 24) u88 88),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2858,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u44 Z2235 44),(R Z7068 u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2896⟩,⟨⟨(R u72 Z332 72),Z4904,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1399 27),(R Z5784 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2420,(R (R (R Z7431 u24 24) u80 80) u88 88),Z2420,Z2420⟩,(R u57 Z3116 57)⟩,⟨⟨Z673,Z5010,Z673,Z673⟩,⟨(R u27 Z1560 27),(R (R Z6457 u24 24) u88 88),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R (R Z7674 u24 24) u88 88),Z2585,Z2585⟩,Z3272⟩,⟨⟨Z885,(R Z5153 u36 36),Z885,Z885⟩,⟨(R u37 Z1970 37),(R Z6801 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2774 u38 38),Z3449⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,⟨Z1167,Z5474,Z1167,Z1167⟩,⟨(R u101 Z2310 101),(R (R Z7112 u24 24) u88 88),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z455 u74 74),Z4926,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1469,Z5869,Z1469,Z1469⟩,⟨Z2443,(R Z7490 u85 85),Z2443,Z2443⟩,Z3174⟩,⟨⟨Z705,Z5033,Z705,Z705⟩,⟨Z1622,(R (R Z6482 u24 24) u88 88),Z1622,Z1622⟩,⟨Z2644,Z7785,Z2644,Z2644⟩,Z3296⟩,⟨⟨Z927,Z5193,Z927,Z927⟩,⟨(R (R Z2032 u36 36) u38 38),(R Z6850 u68 68),(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R Z2803 u102 102),Z3521⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5601,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2354 u38 38),(R (R (R Z7295 u24 24) u80 80) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u91 Z558 91),Z4950,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1509,(R Z6012 u68 68),Z1509,Z1509⟩,⟨Z2475,Z7560,Z2475,Z2475⟩,Z3201⟩,⟨⟨Z750,Z5060,Z750,Z750⟩,⟨(R Z1787 u36 36),(R Z6722 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2674,Z3321⟩,⟨⟨(R u91 Z977 91),Z5370,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u121 Z2096 121),(R Z6932 u80 80),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2841,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4150 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1379 91),Z5748,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,Z7371,Z2382,Z2382⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z640,Z4972,Z640,Z640⟩,⟨Z1539,Z6158,Z1539,Z1539⟩,⟨Z2554,(R (R Z7641 u24 24) u88 88),Z2554,Z2554⟩,Z3240⟩,⟨⟨Z784,Z5086,Z784,Z784⟩,⟨(R u37 Z1880 37),(R Z6770 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2698,Z3384⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z5402,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u44 Z2172 44),(R (R Z6978 u24 24) u88 88),(R u44 Z2172 44),(R u44 Z2172 44)⟩,Z2862,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1139,(R Z5454 u36 36),Z1139,Z1139⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z7073 u80 80),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R Z2907 u88 88)⟩,⟨⟨(R u72 Z383 72),Z4908,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1421 91),Z5799,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R Z7455 u80 80),Z2430,Z2430⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z677 10),(R Z5017 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1571 27),(R (R Z6462 u24 24) u88 88),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2594,(R (R Z7678 u24 24) u88 88),Z2594,Z2594⟩,Z3276⟩,⟨⟨Z901,Z5172,Z901,Z901⟩,⟨(R u37 Z1974 37),(R (R Z6814 u68 68) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2779 u38 38),Z3470⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3835,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1194,Z5493,Z1194,Z1194⟩,⟨(R u101 Z2317 101),(R (R Z7116 u24 24) u88 88),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z482 10),Z4933,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1494 u85 85),(R Z5954 u68 68),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u44 Z2447 44),(R (R Z7506 u24 24) u88 88),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3181⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z5039,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6488 u24 24) u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2649,Z7811,Z2649,Z2649⟩,Z3303⟩,⟨⟨Z932,Z5314,Z932,Z932⟩,⟨(R (R Z2036 u8 8) u36 36),(R Z6878 u68 68),(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,Z2813,Z3539⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u10 Z1326 10),Z5633,(R u10 Z1326 10),(R u10 Z1326 10)⟩,⟨Z2361,Z7311,Z2361,Z2361⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z576 10),Z4955,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1513,(R Z6028 u68 68),Z1513,Z1513⟩,⟨(R Z2485 u80 80),(R (R (R Z7572 u24 24) u85 85) u88 88),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3205⟩,⟨⟨Z766,Z5066,Z766,Z766⟩,⟨Z1811,(R Z6727 u68 68),Z1811,Z1811⟩,Z2679,Z3352⟩,⟨⟨Z989,(R Z5377 u36 36),Z989,Z989⟩,⟨(R u121 Z2109 121),(R Z6940 u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2849,Z3620⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4302,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z5752,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2394,(R Z7403 u80 80),Z2394,Z2394⟩,Z3074⟩,⟨⟨Z647,(R Z4981 u36 36),Z647,Z647⟩,⟨Z1543,(R (R Z6248 u24 24) u88 88),Z1543,Z1543⟩,⟨Z2568,(R (R Z7655 u24 24) u88 88),Z2568,Z2568⟩,Z3258⟩,⟨⟨Z793,Z5100,Z793,Z793⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6776 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u37 Z2710 37),Z3390⟩,⟨⟨Z1066,Z5408,Z1066,Z1066⟩,⟨Z2211,Z6986,Z2211,Z2211⟩,Z2870,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1101,Z5415,Z1101,Z1101⟩,⟨(R Z2221 u108 108),Z7031,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R Z2884 u24 24)⟩,⟨⟨(R u72 Z287 72),(R Z4574 u36 36),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1389 91),(R Z5771 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,(R (R Z7417 u80 80) u85 85),Z2406,Z2406⟩,Z3100⟩,⟨⟨Z665,Z4995,Z665,Z665⟩,⟨Z1548,(R (R Z6356 u24 24) u88 88),Z1548,Z1548⟩,⟨(R u98 Z2577 98),(R (R Z7661 u24 24) u88 88),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3265⟩,⟨⟨(R Z803 u8 8),Z5127,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u101 Z1903 101),(R (R Z6787 u68 68) u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u101 Z2738 101),Z3418⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3810,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5465 u36 36),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),Z7086,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),Z4914,(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88)⟩,⟨(R u91 Z1427 91),Z5850,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,(R Z7467 u80 80),Z2435,Z2435⟩,(R u121 Z3149 121)⟩,⟨⟨(R u10 Z683 10),Z5022,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1586 91),(R (R Z6473 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2626,(R (R Z7683 u24 24) u88 88),Z2626,Z2626⟩,Z3281⟩,⟨⟨Z908,Z5180,Z908,Z908⟩,⟨(R u101 Z1995 101),(R (R (R Z6824 u24 24) u68 68) u88 88),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2788,Z3491⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3859,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1199 u88 88),Z5508,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2341,Z7146,Z2341,Z2341⟩,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z524 27),Z4943,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1501,(R (R (R Z5981 u24 24) u68 68) u88 88),Z1501,Z1501⟩,⟨(R u44 Z2452 44),(R (R Z7511 u24 24) u88 88),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3194⟩,⟨⟨Z725,Z5044,Z725,Z725⟩,⟨(R u98 Z1753 98),Z6676,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2658,Z7837,Z2658,Z2658⟩,Z3312⟩,⟨⟨(R u27 Z947 27),Z5323,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u72 Z2047 72),(R (R Z6889 u24 24) u88 88),(R u72 Z2047 72),(R u72 Z2047 72)⟩,Z2831,Z3572⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4083 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1354 u74 74),(R Z5714 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2371,(R (R Z7335 u24 24) u88 88),Z2371,Z2371⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),Z4960,(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108),(R (R (R (R Z613 u68 68) u74 74) u80 80) u108 108)⟩,⟨Z1526,(R (R Z6122 u24 24) u88 88),Z1526,Z1526⟩,⟨(R u121 Z2523 121),(R Z7607 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3210⟩,⟨⟨(R Z773 u80 80),Z5077,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1817 u97 97),(R Z6737 u68 68),(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2687,Z3372⟩,⟨⟨Z1009,Z5383,Z1009,Z1009⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R (R Z6959 u24 24) u85 85) u88 88),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,Z2855,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3746,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1105,Z5432,Z1105,Z1105⟩,⟨(R u44 Z2229 44),Z7059,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z2890⟩,⟨⟨(R Z323 u8 8),Z4670,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1393 91),(R Z5779 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2415,(R (R (R Z7428 u24 24) u80 80) u88 88),Z2415,Z2415⟩,Z3105⟩,⟨⟨Z670,Z5005,Z670,Z670⟩,⟨Z1552,(R (R (R Z6402 u24 24) u85 85) u88 88),Z1552,Z1552⟩,⟨(R u98 Z2581 98),(R (R Z7665 u24 24) u88 88),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3269⟩,⟨⟨(R u65 Z872 65),Z5145,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 Z1961 37),(R (R Z6792 u68 68) u80 80),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2764,Z3445⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3817,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1161,(R Z5470 u36 36),Z1161,Z1161⟩,⟨(R u37 Z2291 37),(R (R Z7107 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4919,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1446,Z5854,Z1446,Z1446⟩,⟨(R u44 Z2440 44),(R Z7482 u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3166⟩,⟨⟨(R u10 Z688 10),Z5027,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1597 91),(R (R Z6478 u24 24) u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2639,(R (R Z7687 u24 24) u88 88),Z2639,Z2639⟩,Z3291⟩,⟨⟨Z916,Z5190,Z916,Z916⟩,⟨(R u101 Z1999 101),(R (R (R Z6828 u24 24) u68 68) u88 88),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2797,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5587,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2350 u38 38),Z7164,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z550 91),Z4947,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1505,(R Z5994 u68 68),Z1505,Z1505⟩,⟨Z2463,Z7541,Z2463,Z2463⟩,Z3198⟩,⟨⟨Z733,Z5052,Z733,Z733⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6717 u68 68),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R Z2668 u36 36),Z3316⟩,⟨⟨(R u91 Z970 91),Z5352,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u72 Z2057 72),Z6926,(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2837,Z3599⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4106,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1358 u74 74),Z5736,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2379 u102 102),(R (R Z7340 u24 24) u88 88),(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨Z1535,Z6150,Z1535,Z1535⟩,⟨(R Z2537 u97 97),(R (R Z7638 u24 24) u88 88),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3234⟩,⟨⟨Z780,Z5082,Z780,Z780⟩,⟨(R u98 Z1856 98),(R (R Z6764 u68 68) u80 80),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2695,Z3378⟩,⟨⟨(R Z1037 u88 88),Z5394,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z2160 98),(R (R Z6974 u24 24) u88 88),(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z2859,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3752,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1115,Z5443,Z1115,Z1115⟩,⟨(R u44 Z2236 44),(R (R Z7069 u80 80) u85 85),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z2897⟩,⟨⟨(R u72 Z334 72),Z4905,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1400 27),(R Z5786 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2421,(R (R (R Z7432 u24 24) u80 80) u88 88),Z2421,Z2421⟩,(R u57 Z3118 57)⟩,⟨⟨Z674,(R Z5013 u36 36),Z674,Z674⟩,⟨(R u27 Z1564 27),(R (R Z6458 u24 24) u88 88),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2586 98),(R (R Z7675 u24 24) u88 88),(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3273⟩,⟨⟨Z887,(R Z5154 u36 36),Z887,Z887⟩,⟨(R u37 Z1971 37),(R Z6803 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2776 u38 38),Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,Z5478,Z1168,Z1168⟩,⟨(R u101 Z2311 101),(R (R Z7113 u24 24) u88 88),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u10 Z471 10),(R Z4927 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1470,Z5870,Z1470,Z1470⟩,⟨Z2444,(R (R Z7501 u24 24) u88 88),Z2444,Z2444⟩,Z3175⟩,⟨⟨Z706,Z5036,Z706,Z706⟩,⟨(R Z1628 u24 24),(R (R Z6483 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2646,Z7787,Z2646,Z2646⟩,Z3298⟩,⟨⟨Z929,Z5194,Z929,Z929⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6869 u68 68),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R Z2804 u102 102),Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5603,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2355 u38 38),(R Z7299 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z2975 121)⟩,⟨⟨Z560,Z4951,Z560,Z560⟩,⟨Z1510,(R Z6014 u68 68),Z1510,Z1510⟩,⟨(R Z2482 u108 108),(R (R (R Z7567 u24 24) u85 85) u88 88),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3202⟩,⟨⟨Z761,Z5061,Z761,Z761⟩,⟨(R Z1788 u36 36),(R Z6723 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2675,Z3326⟩,⟨⟨(R u91 Z979 91),Z5372,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u121 Z2100 121),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2843,Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4210,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1380 91),Z5749,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2388,Z7384,Z2388,Z2388⟩,Z3052⟩,⟨⟨Z642,Z4975,Z642,Z642⟩,⟨Z1540,Z6166,Z1540,Z1540⟩,⟨Z2559,(R (R Z7642 u24 24) u88 88),Z2559,Z2559⟩,Z3245⟩,⟨⟨Z787,(R Z5092 u36 36),Z787,Z787⟩,⟨(R u37 Z1881 37),(R Z6773 u68 68),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2699,Z3385⟩,⟨⟨Z1044,Z5403,Z1044,Z1044⟩,⟨(R u44 Z2175 44),(R (R Z6979 u24 24) u88 88),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z2864,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5457,Z1140,Z1140⟩,⟨(R u44 Z2246 44),(R Z7077 u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R Z2908 u88 88)⟩,⟨⟨(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),Z4909,(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z400 u68 68) 72) u80 80) u88 88)⟩,⟨(R u91 Z1422 91),Z5820,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,(R Z7457 u80 80),Z2431,Z2431⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 Z678 10),(R Z5018 u36 36),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1572 27),(R (R Z6464 u24 24) u88 88),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2600,(R (R Z7679 u24 24) u88 88),Z2600,Z2600⟩,Z3277⟩,⟨⟨Z904,Z5175,Z904,Z904⟩,⟨(R u101 Z1985 101),(R (R (R Z6818 u24 24) u68 68) u88 88),(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2780,Z3471⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5503,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),(R (R Z7117 u24 24) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z483 10),Z4937,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1495 u85 85),(R Z5966 u68 68),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u44 Z2448 44),(R (R Z7507 u24 24) u88 88),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3187⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5040,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6490 u24 24) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2651,Z7812,Z2651,Z2651⟩,Z3308⟩,⟨⟨Z933,Z5315,Z933,Z933⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R Z6879 u68 68),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,Z2815,Z3540⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4049,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1329,Z5643,Z1329,Z1329⟩,⟨Z2362,(R (R (R Z7320 u24 24) u85 85) u88 88),Z2362,Z2362⟩,(R u121 Z2979 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4956 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1515,(R (R Z6054 u24 24) u88 88),Z1515,Z1515⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7573 u24 24) u85 85) u88 88),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3206⟩,⟨⟨Z768,Z5072,Z768,Z768⟩,⟨(R Z1812 u97 97),(R Z6732 u68 68),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2682,Z3353⟩,⟨⟨Z992,(R Z5378 u36 36),Z992,Z992⟩,⟨(R Z2112 u97 97),(R Z6941 u80 80),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2850,Z3642⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4423,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5761 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z7405 u80 80),Z2401,Z2401⟩,Z3089⟩,⟨⟨Z648,Z4984,Z648,Z648⟩,⟨Z1544,(R (R (R Z6302 u24 24) u80 80) u88 88),Z1544,Z1544⟩,⟨(R u98 Z2570 98),(R (R Z7656 u24 24) u88 88),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3259⟩,⟨⟨Z796,Z5116,Z796,Z796⟩,⟨(R u101 Z1895 101),(R (R Z6779 u68 68) u80 80),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u37 Z2716 37),Z3412⟩,⟨⟨Z1067,Z5409,Z1067,Z1067⟩,⟨Z2214,Z7005,Z2214,Z2214⟩,Z2871,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1102,Z5417,Z1102,Z1102⟩,⟨(R u44 Z2224 44),(R Z7053 u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z2886⟩,⟨⟨(R Z298 u102 102),(R Z4578 u36 36),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u91 Z1390 91),(R Z5774 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R (R (R Z7423 u24 24) u80 80) u88 88),Z2407,Z2407⟩,(R Z3101 u108 108)⟩,⟨⟨Z666,Z4998,Z666,Z666⟩,⟨Z1549,Z6368,Z1549,Z1549⟩,⟨Z2578,(R (R Z7662 u24 24) u88 88),Z2578,Z2578⟩,Z3266⟩,⟨⟨(R u1 Z836 1),Z5131,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R Z6788 u68 68) u80 80),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R u101 Z2740 101),Z3420⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5466 u36 36),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u37 Z2281 37),Z7090,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z406,Z4915,Z406,Z406⟩,⟨(R u91 Z1428 91),Z5851,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2436 44),(R Z7474 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u10 Z684 10),Z5023,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1590 91),(R (R Z6474 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2627,(R (R Z7684 u24 24) u88 88),Z2627,Z2627⟩,Z3282⟩,⟨⟨Z909,Z5187,Z909,Z909⟩,⟨(R u101 Z1996 101),(R (R (R Z6825 u24 24) u68 68) u88 88),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2790,Z3493⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5545 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2342,Z7150,Z2342,Z2342⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z541 91),Z4944,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1502,(R (R (R Z5982 u24 24) u68 68) u88 88),Z1502,Z1502⟩,⟨(R u44 Z2453 44),Z7533,(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3195⟩,⟨⟨Z726,Z5047,Z726,Z726⟩,⟨(R u98 Z1754 98),Z6700,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2660,Z7843,Z2660,Z2660⟩,Z3313⟩,⟨⟨Z959,Z5341,Z959,Z959⟩,⟨Z2054,(R Z6917 u80 80),Z2054,Z2054⟩,Z2833,Z3575⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4093,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1355,Z5725,Z1355,Z1355⟩,⟨Z2374,(R (R Z7337 u24 24) u88 88),Z2374,Z2374⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4961,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1528,(R (R Z6124 u24 24) u88 88),Z1528,Z1528⟩,⟨(R u121 Z2525 121),(R (R Z7634 u24 24) u88 88),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3211⟩,⟨⟨(R Z774 u80 80),(R Z5078 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u98 Z1845 98),(R Z6743 u68 68),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2689,Z3373⟩,⟨⟨Z1019,Z5387,Z1019,Z1019⟩,⟨(R u44 (R u10 Z2133 10) 44),(R Z6966 u85 85),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,Z2856,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3747,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1112,(R Z5433 u36 36),Z1112,Z1112⟩,⟨(R u44 Z2230 44),Z7060,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z2891⟩,⟨⟨(R Z324 u8 8),Z4710,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1395 27),(R Z5780 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2416,(R (R (R Z7429 u24 24) u80 80) u88 88),Z2416,Z2416⟩,(R u57 Z3106 57)⟩,⟨⟨Z671,Z5006,Z671,Z671⟩,⟨(R u27 Z1558 27),(R (R Z6450 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2583 98),(R (R Z7666 u24 24) u88 88),(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3270⟩,⟨⟨(R Z878 u85 85),Z5146,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1962 37),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2766,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,(R Z5471 u36 36),Z1163,Z1163⟩,⟨(R u101 Z2304 101),(R (R Z7109 u24 24) u88 88),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z443 65),Z4920,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1447,Z5857,Z1447,Z1447⟩,⟨(R u44 Z2441 44),(R Z7483 u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3172⟩,⟨⟨(R u10 Z689 10),Z5029,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1598 91),(R (R Z6480 u24 24) u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2641,Z7728,Z2641,Z2641⟩,Z3293⟩,⟨⟨Z918,Z5191,Z918,Z918⟩,⟨(R u101 Z2000 101),(R Z6835 u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R Z2800 u102 102),Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5591,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),Z7167,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u91 Z554 91),Z4948,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1506,(R Z5996 u68 68),Z1506,Z1506⟩,⟨Z2464,Z7558,Z2464,Z2464⟩,Z3199⟩,⟨⟨Z734,Z5053,Z734,Z734⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R (R Z6719 u24 24) u68 68) u88 88),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R Z2670 u36 36),Z3317⟩,⟨⟨(R u91 Z971 91),(R Z5353 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z2058 u102 102),Z6927,(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z2839,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4107,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1377 27),Z5737,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2380 u102 102),(R (R Z7341 u24 24) u88 88),(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z634,Z4965,Z634,Z634⟩,⟨Z1536,Z6152,Z1536,Z1536⟩,⟨Z2541,(R (R Z7639 u24 24) u88 88),Z2541,Z2541⟩,Z3236⟩,⟨⟨Z781,Z5084,Z781,Z781⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z6767 u24 24) u68 68) u88 88),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,Z2696,Z3380⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5400,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6976 u24 24) u88 88),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,Z2860,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1121 u24 24),Z5447,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u44 Z2239 44),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z2899⟩,⟨⟨(R u72 Z335 72),Z4906,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1401 27),Z5789,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R (R Z7433 u24 24) u80 80) u88 88),Z2427,Z2427⟩,(R u121 Z3132 121)⟩,⟨⟨Z675,(R Z5014 u36 36),Z675,Z675⟩,⟨(R u27 Z1565 27),(R (R Z6459 u24 24) u88 88),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2587 98),(R (R Z7676 u24 24) u88 88),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3274⟩,⟨⟨Z894,Z5165,Z894,Z894⟩,⟨(R u37 Z1972 37),(R Z6804 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2777 u38 38),Z3465⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3829,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1173 u24 24),Z5490,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u101 Z2313 101),(R (R Z7114 u24 24) u88 88),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u10 Z480 10),Z4928,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1476,Z5871,Z1476,Z1476⟩,⟨Z2445,(R (R Z7503 u24 24) u88 88),Z2445,Z2445⟩,Z3178⟩,⟨⟨Z707,Z5037,Z707,Z707⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6484 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2647,Z7803,Z2647,Z2647⟩,Z3299⟩,⟨⟨Z930,Z5196,Z930,Z930⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),(R Z6874 u68 68),(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R Z2805 u102 102),Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u10 Z1319 10),Z5606,(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨Z2356,(R Z7303 u80 80),Z2356,Z2356⟩,(R u121 Z2976 121)⟩,⟨⟨Z565,Z4953,Z565,Z565⟩,⟨Z1511,(R Z6016 u68 68),Z1511,Z1511⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7569 u24 24) u85 85) u88 88),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3203⟩,⟨⟨Z764,Z5062,Z764,Z764⟩,⟨Z1799,(R Z6725 u68 68),Z1799,Z1799⟩,Z2676,Z3341⟩,⟨⟨(R u91 Z980 91),(R Z5375 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u121 Z2102 121),(R Z6935 u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2845,Z3616⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4214 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),Z5750,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2389,(R (R (R Z7399 u24 24) u80 80) u88 88),Z2389,Z2389⟩,(R u44 Z3069 44)⟩,⟨⟨Z643,Z4979,Z643,Z643⟩,⟨Z1541,(R (R Z6245 u24 24) u88 88),Z1541,Z1541⟩,⟨(R Z2564 u34 34),(R (R Z7652 u24 24) u88 88),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3246⟩,⟨⟨Z789,Z5096,Z789,Z789⟩,⟨(R u37 Z1882 37),(R Z6774 u68 68),(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2700,Z3386⟩,⟨⟨Z1063,Z5404,Z1063,Z1063⟩,⟨(R u44 Z2179 44),(R (R Z6980 u24 24) u88 88),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z2865,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z5461,Z1141,Z1141⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z7078 u80 80),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R Z2909 u88 88)⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u88 88),Z4910,(R (R u72 (R Z402 u68 68) 72) u88 88),(R (R u72 (R Z402 u68 68) 72) u88 88)⟩,⟨(R u91 Z1423 91),Z5847,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,(R Z7462 u80 80),Z2432,Z2432⟩,(R u121 Z3142 121)⟩,⟨⟨Z680,(R Z5019 u36 36),Z680,Z680⟩,⟨(R u91 Z1580 91),(R (R Z6470 u24 24) u88 88),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2606,(R (R Z7680 u24 24) u88 88),Z2606,Z2606⟩,Z3278⟩,⟨⟨Z905,Z5176,Z905,Z905⟩,⟨(R u101 Z1986 101),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2783,Z3472⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3839,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5505,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),Z7119,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z484 10),Z4939,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R Z1498 u85 85),(R (R Z5970 u68 68) u80 80),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,(R (R Z7508 u24 24) u88 88),Z2449,Z2449⟩,Z3188⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5041,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6492 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2652,Z7833,Z2652,Z2652⟩,Z3309⟩,⟨⟨Z934,(R Z5317 u36 36),Z934,Z934⟩,⟨Z2042,(R Z6880 u68 68),Z2042,Z2042⟩,Z2827,Z3543⟩⟩,⟨⟨⟨Z149,Z4054,Z149,Z149⟩,⟨Z1344,Z5645,Z1344,Z1344⟩,⟨Z2365,(R Z7324 u85 85),Z2365,Z2365⟩,(R u121 Z2980 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4957,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1516,(R (R Z6056 u24 24) u88 88),Z1516,Z1516⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R (R Z7575 u24 24) u85 85) u88 88),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3207⟩,⟨⟨Z770,Z5073,Z770,Z770⟩,⟨(R Z1813 u97 97),(R (R Z6733 u68 68) u80 80),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2684,Z3355⟩,⟨⟨Z999,(R Z5379 u36 36),Z999,Z999⟩,⟨Z2117,(R Z6942 u80 80),Z2117,Z2117⟩,Z2852,Z3644⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4526,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5764 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,(R Z7410 u80 80),Z2403,Z2403⟩,Z3091⟩,⟨⟨Z654,Z4985,Z654,Z654⟩,⟨Z1545,(R (R (R Z6304 u24 24) u80 80) u88 88),Z1545,Z1545⟩,⟨Z2571,(R (R Z7657 u24 24) u88 88),Z2571,Z2571⟩,Z3260⟩,⟨⟨(R Z798 u8 8),Z5119,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u101 Z1896 101),(R (R (R (R Z6781 u24 24) u68 68) u80 80) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u101 Z2729 101),Z3413⟩,⟨⟨Z1068,Z5412,Z1068,Z1068⟩,⟨(R Z2217 u108 108),Z7011,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z2873,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1103,(R Z5421 u36 36),Z1103,Z1103⟩,⟨(R u44 Z2226 44),(R (R Z7056 u24 24) u88 88),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z2887⟩,⟨⟨Z300,Z4659,Z300,Z300⟩,⟨(R u91 Z1391 91),(R Z5775 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2411,(R (R (R Z7425 u24 24) u80 80) u88 88),Z2411,Z2411⟩,(R Z3102 u108 108)⟩,⟨⟨Z668,(R Z5002 u36 36),Z668,Z668⟩,⟨Z1550,Z6370,Z1550,Z1550⟩,⟨(R u98 Z2579 98),(R (R Z7663 u24 24) u88 88),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3267⟩,⟨⟨(R u1 Z840 1),Z5140,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u37 Z1959 37),(R (R Z6789 u68 68) u80 80),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2748 u85 85),Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3814,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1147 u88 88),(R Z5467 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u37 Z2284 37),(R (R (R Z7095 u24 24) u85 85) u88 88),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4917,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1429 91),Z5852,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R Z7475 u80 80),Z2437,Z2437⟩,Z3155⟩,⟨⟨Z686,Z5025,Z686,Z686⟩,⟨(R u91 Z1591 91),(R (R Z6475 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R (R Z7685 u24 24) u88 88),Z2630,Z2630⟩,Z3283⟩,⟨⟨Z911,Z5188,Z911,Z911⟩,⟨(R u101 Z1997 101),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2792,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5546 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z7159,Z2345,Z2345⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z546 91),Z4945,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1503,(R (R (R Z5983 u24 24) u68 68) u88 88),Z1503,Z1503⟩,⟨(R u44 Z2454 44),Z7534,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3196⟩,⟨⟨Z727,Z5048,Z727,Z727⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6715 u68 68),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,Z2662,Z3314⟩,⟨⟨(R u91 Z964 91),(R Z5342 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u72 Z2055 72),(R (R Z6920 u24 24) u88 88),(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2834,Z3589⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4094,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1356 u74 74),Z5734,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2376 u102 102),(R (R Z7338 u24 24) u88 88),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4962,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1529,Z6134,Z1529,Z1529⟩,⟨(R u121 Z2529 121),(R (R Z7635 u24 24) u88 88),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3219⟩,⟨⟨(R Z775 u80 80),Z5079,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u98 Z1847 98),(R Z6745 u68 68),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2692,Z3375⟩,⟨⟨Z1030,Z5388,Z1030,Z1030⟩,⟨(R u10 Z2136 10),(R (R Z6971 u24 24) u88 88),(R u10 Z2136 10),(R u10 Z2136 10)⟩,Z2857,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1113,Z5436,Z1113,Z1113⟩,⟨(R u44 Z2233 44),Z7064,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z2893⟩,⟨⟨(R u72 Z331 72),Z4726,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1398 27),(R Z5783 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R (R (R Z7430 u24 24) u80 80) u88 88),Z2418,Z2418⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z672 10),Z5008,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1559 27),(R (R Z6452 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),(R (R Z7673 u24 24) u88 88),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3271⟩,⟨⟨Z883,(R Z5150 u36 36),Z883,Z883⟩,⟨(R u37 Z1969 37),(R Z6800 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2768,Z3447⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3824,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1164,(R Z5472 u36 36),Z1164,Z1164⟩,⟨(R u101 Z2307 101),(R (R Z7110 u24 24) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z450 65),Z4922,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1455,Z5863,Z1455,Z1455⟩,⟨(R u44 Z2442 44),(R (R (R Z7489 u24 24) u85 85) u88 88),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3173⟩,⟨⟨(R u10 Z690 10),Z5032,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1606,(R (R Z6481 u24 24) u88 88),Z1606,Z1606⟩,⟨Z2642,Z7783,Z2642,Z2642⟩,Z3294⟩,⟨⟨Z922,Z5192,Z922,Z922⟩,⟨Z2011,(R Z6837 u68 68),Z2011,Z2011⟩,(R Z2802 u102 102),Z3519⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5596,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),Z7169,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u91 Z557 91),Z4949,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1507,(R Z6010 u68 68),Z1507,Z1507⟩,⟨Z2469,Z7559,Z2469,Z2469⟩,Z3200⟩,⟨⟨Z739,Z5054,Z739,Z739⟩,⟨Z1765,(R Z6720 u68 68),Z1765,Z1765⟩,(R Z2673 u36 36),Z3319⟩,⟨⟨(R u91 Z973 91),Z5366,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u121 Z2093 121),Z6928,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2840,Z3613⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4130,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u91 Z1378 91),Z5747,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2381 u102 102),(R (R Z7342 u24 24) u88 88),(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z639,(R Z4969 u36 36),Z639,Z639⟩,⟨Z1537,Z6154,Z1537,Z1537⟩,⟨Z2548,(R (R Z7640 u24 24) u88 88),Z2548,Z2548⟩,Z3239⟩,⟨⟨Z783,Z5085,Z783,Z783⟩,⟨(R u37 Z1879 37),(R Z6768 u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2697,Z3382⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z5401,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2170,(R (R Z6977 u24 24) u88 88),Z2170,Z2170⟩,Z2861,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1138,Z5452,Z1138,Z1138⟩,⟨(R u44 Z2242 44),(R Z7071 u80 80),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z2902⟩,⟨⟨Z352,Z4907,Z352,Z352⟩,⟨(R u27 Z1403 27),Z5793,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,(R Z7438 u80 80),Z2429,Z2429⟩,(R u121 Z3136 121)⟩,⟨⟨(R u10 Z676 10),(R Z5016 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1566 27),(R (R Z6460 u24 24) u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2589,(R (R Z7677 u24 24) u88 88),Z2589,Z2589⟩,Z3275⟩,⟨⟨Z898,Z5171,Z898,Z898⟩,⟨(R u37 Z1973 37),(R (R (R (R Z6806 u24 24) u68 68) u85 85) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2778 u38 38),Z3469⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1193,Z5491,Z1193,Z1193⟩,⟨(R u101 Z2316 101),(R (R Z7115 u24 24) u88 88),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 Z481 10),Z4930,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1483,Z5872,Z1483,Z1483⟩,⟨(R u44 Z2446 44),(R (R Z7504 u24 24) u88 88),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3180⟩,⟨⟨Z717,Z5038,Z717,Z717⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6486 u24 24) u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2648,Z7807,Z2648,Z2648⟩,Z3302⟩,⟨⟨Z931,Z5261,Z931,Z931⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6875 u68 68),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2806,Z3527⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3884,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u10 Z1324 10),(R Z5612 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2358,(R (R Z7308 u24 24) u88 88),Z2358,Z2358⟩,(R u121 Z2977 121)⟩,⟨⟨Z570,Z4954,Z570,Z570⟩,⟨Z1512,(R Z6020 u68 68),Z1512,Z1512⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7570 u24 24) u85 85) u88 88),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3204⟩,⟨⟨Z765,Z5065,Z765,Z765⟩,⟨Z1800,(R Z6726 u68 68),Z1800,Z1800⟩,Z2678,Z3351⟩,⟨⟨(R u91 Z982 91),(R Z5376 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u121 Z2106 121),(R Z6937 u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2847,Z3618⟩⟩,⟨⟨⟨Z247,Z4226,Z247,Z247⟩,⟨(R u91 Z1382 91),Z5751,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2392,(R Z7402 u80 80),Z2392,Z2392⟩,(R u44 Z3072 44)⟩,⟨⟨Z645,Z4980,Z645,Z645⟩,⟨Z1542,(R (R Z6246 u24 24) u88 88),Z1542,Z1542⟩,⟨(R Z2567 u34 34),(R (R Z7654 u24 24) u88 88),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3257⟩,⟨⟨Z790,Z5098,Z790,Z790⟩,⟨(R u37 Z1885 37),(R Z6775 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u37 Z2703 37),Z3388⟩,⟨⟨Z1065,Z5405,Z1065,Z1065⟩,⟨Z2207,(R (R Z6981 u24 24) u88 88),Z2207,Z2207⟩,Z2867,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5462,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7081 u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R Z2910 u88 88)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z4911 u36 36),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u91 Z1424 91),Z5848,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,(R Z7463 u80 80),Z2433,Z2433⟩,(R u121 Z3143 121)⟩,⟨⟨Z681,(R Z5020 u36 36),Z681,Z681⟩,⟨(R u91 Z1584 91),(R (R Z6471 u24 24) u88 88),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2621,(R (R Z7681 u24 24) u88 88),Z2621,Z2621⟩,Z3279⟩,⟨⟨Z906,Z5177,Z906,Z906⟩,⟨(R u101 Z1987 101),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2784,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5506,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2325,Z7124,Z2325,Z2325⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z485 10),Z4941,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1499 u85 85),(R (R Z5972 u68 68) u80 80),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2450,(R (R Z7509 u24 24) u88 88),Z2450,Z2450⟩,Z3192⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5042,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6500,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2654,Z7835,Z2654,Z2654⟩,Z3310⟩,⟨⟨Z935,Z5321,Z935,Z935⟩,⟨(R u72 Z2044 72),Z6885,(R u72 Z2044 72),(R u72 Z2044 72)⟩,Z2829,Z3563⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4075,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1346,Z5656,Z1346,Z1346⟩,⟨Z2367,(R (R Z7332 u24 24) u88 88),Z2367,Z2367⟩,(R u121 Z2981 121)⟩,⟨⟨(R u44 Z583 44),Z4958,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1518,Z6070,Z1518,Z1518⟩,⟨(R u121 Z2516 121),(R (R (R Z7577 u24 24) u85 85) u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3208⟩,⟨⟨(R Z771 u80 80),Z5075,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1814 u97 97),(R Z6734 u68 68),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2685,Z3357⟩,⟨⟨Z1003,(R Z5380 u36 36),Z1003,Z1003⟩,⟨(R u44 Z2118 44),(R (R Z6947 u24 24) u88 88),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2853,Z3645⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4542,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1387 91),(R Z5765 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,(R (R (R (R Z7411 u24 24) u80 80) u85 85) u88 88),Z2404,Z2404⟩,Z3096⟩,⟨⟨Z657,Z4987,Z657,Z657⟩,⟨Z1546,(R Z6320 u80 80),Z1546,Z1546⟩,⟨(R u98 Z2573 98),(R (R Z7658 u24 24) u88 88),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3263⟩,⟨⟨(R Z799 u8 8),Z5120,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u101 Z1901 101),(R (R Z6784 u68 68) u80 80),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u101 Z2732 101),Z3415⟩,⟨⟨Z1095,Z5413,Z1095,Z1095⟩,⟨(R Z2219 u108 108),Z7023,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z2876,Z3727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27357 ok27357)
