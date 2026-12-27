import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s13492 : Store4 := (node (node (node (node (node (lf 57349) (lf 103916265447589) (lf 70926889492573) (lf 12013240400)) (node (lf 9961593105864873598986) (lf 96718788228420168508112928) (lf 3326257) (lf 792721498568917004)) (node (lf 103914654638235) (lf 12839492374438441811996) (lf 1080987063388209163) (lf 7248510990)) (node (lf 3288670217) (lf 13503521123394619293742) (lf 806241099449761800) (lf 96764271755312))) (node (node (lf 872488965) (lf 4362543157) (lf 70927023808625) (lf 74774038544392)) (node (lf 10182981059645553180676) (lf 126457260597382) (lf 3195211) (lf 96763197653004)) (node (lf 122608365609119) (lf 6510338081) (lf 136352864796792) (lf 108861986570266)) (node (lf 11678351522) (lf 70926084186161) (lf 16577511436) (lf 122052099670096))) (node (node (lf 11208302727) (lf 12819341499) (lf 3178765) (lf 8191147077034557440008)) (node (lf 88520954929289) (lf 184725470322766) (lf 3293533) (lf 140746078945292)) (node (lf 7084274890716363292816) (lf 140752589668512) (lf 1080973873006903336) (lf 1153009474127659040)) (node (lf 12684992677) (lf 2056371) (lf 7986610190) (lf 12684992677))) (node (node (lf 110512261177481) (lf 9298023808194401697964) (lf 3293461) (lf 103358119657484)) (node (lf 51129505521691) (lf 1108003719927611542) (lf 3424627) (lf 108863462703118)) (node (lf 95119098552453) (lf 6913040425) (lf 1117018065336205412) (lf 90166128148516)) (node (lf 97318390276241) (lf 974951) (lf 98417297424420) (lf 97318390276241)))) (node (node (node (lf 155655) (lf 93696104730989123072213014) (lf 68726792364093) (lf 12013371484)) (node (lf 11812470929) (lf 106115557105825) (lf 3408183) (lf 87967104499724)) (node (lf 18144022454287) (lf 140202833862871) (lf 109961364504600) (lf 6936696432321592819738)) (node (lf 97318121824393) (lf 8657969261) (lf 135798813491208) (lf 108864268369980))) (node (node (lf 2483134469) (lf 12953526453) (lf 70926889590897) (lf 999873890375286792)) (node (lf 10268893319) (lf 745551) (lf 3211601) (lf 108864268107788)) (node (lf 10625756950164884652056) (lf 6510321745) (lf 1144046256412147824) (lf 84669643751450)) (node (lf 1417261) (lf 70926083956785) (lf 16576544780) (lf 1153043558988234832))) (node (node (lf 1122313) (lf 138001394393243) (lf 3293453) (lf 8191201120230085984264)) (node (lf 101165808427144) (lf 102157552558725185994768402) (lf 3514795) (lf 140746079174668)) (node (lf 11208532131) (lf 1876069) (lf 1080973873275338796) (lf 999887085454999584)) (node (lf 3154436111) (lf 9224480056518695862450) (lf 846775146571595802) (lf 3154436111))) (node (node (lf 7379454317793297612932) (lf 8523358271) (lf 3277083) (lf 122052099031052)) (node (lf 51129237069837) (lf 6376104027) (lf 3187075) (lf 103359462211598)) (node (lf 8412526037914533249156) (lf 8121098281) (lf 9150666047623862812768) (lf 90167201988644)) (node (lf 8855301943827497320616) (lf 2023639) (lf 96765009854512) (lf 8855301943827497320616)))) (node (node (node (lf 1106053) (lf 1515671) (lf 2089087) (lf 693629111150673928)) (node (lf 221203) (lf 141300197630113) (lf 3522875) (lf 846766893925957644)) (node (lf 34636696870927) (lf 139652943757470) (lf 1080947483117223960) (lf 720660610022637594)) (node (lf 101716705222793) (lf 925745) (lf 7986069516) (lf 103361341423676))) (node (node (lf 1351813) (lf 16711622825) (lf 141304224686305) (lf 693629115579973640)) (node (lf 14429642887) (lf 6376005711) (lf 3342673) (lf 13288210444)) (node (lf 88521223381137) (lf 53332555735073) (lf 1026930676673052700) (lf 792721500716531744)) (node (lf 59927477755949) (lf 111830139851395718072385586) (lf 98417028366350) (lf 140746079174748))) (node (node (lf 1188972292462395396) (lf 35738222026805) (lf 3244303) (lf 74774039101448)) (node (lf 837756402579759250) (lf 1744981) (lf 3195245) (lf 792721498568917006)) (node (lf 1351717) (lf 64328745918501) (lf 9150666030031676768320) (lf 792723700545093668)) (node (lf 104465417232550) (lf 16712114405) (lf 98416626335770) (lf 104465417232550))) (node (node (lf 122891) (lf 17114325179) (lf 3211553) (lf 738675003700232204)) (node (lf 6241394717) (lf 6376087579) (lf 3441023) (lf 13288308750)) (node (lf 15503532199) (lf 13429788193594314408036) (lf 9372081028500401651824) (lf 108863462965296)) (node (lf 483379) (lf 136905708437688) (lf 103366106153020) (lf 483379)))) (node (node (node (lf 1335431) (lf 1564839) (lf 2105473) (lf 846751500762972168)) (node (lf 10182836931263069306884) (lf 125358554284164) (lf 3506497) (lf 999889283538255884)) (node (lf 86441664369572064459407374) (lf 70925010329693) (lf 1080962876280012852) (lf 792718202181648410)) (node (lf 828759099802173576) (lf 8657969261) (lf 98417296834572) (lf 13288308816))) (node (node (lf 2617319431) (lf 11584834534455804051482) (lf 3178761) (lf 738665111853760520)) (node (lf 270361) (lf 6375989263) (lf 3178845) (lf 140750776958988)) (node (lf 123708011454621) (lf 70925010214945) (lf 9298167905236374257692) (lf 108862389321760)) (node (lf 59926403915789) (lf 2007251) (lf 13289021454) (lf 59926403915789))) (node (node (lf 92919001325703) (lf 95509714816837451367415836) (lf 3178773) (lf 84664140283916)) (node (lf 102265185853586) (lf 1761367) (lf 3211631) (lf 90165322481678)) (node (lf 88255274378863047984037892) (lf 1892455) (lf 9372062987713613070400) (lf 108862657658916)) (node (lf 11216124826914795126824) (lf 16980549845) (lf 806241101328810020) (lf 11216124826914795126824))) (node (node (lf 1206988891270258698) (lf 35738221944865) (lf 3309861) (lf 84667764260876)) (node (lf 4093878285) (lf 12839492374438441861204) (lf 123154966773827) (lf 122052099571726)) (node (lf 8486285992611741450374) (lf 13429788193594314358828) (lf 98415417606152) (lf 96763197915184)) (node (lf 1466515) (lf 8523833435) (lf 13289021520) (lf 1466515))))) (node (node (node (node (lf 155653) (lf 134702859460773) (lf 70926889492541) (lf 7248412723)) (node (lf 97317584773257) (lf 106115691421873) (lf 3375413) (lf 846764694902669324)) (node (lf 10738704538) (lf 1826911) (lf 1080987063388209219) (lf 122053039210510)) (node (lf 3825541129) (lf 13503584177088205799470) (lf 74772159815688) (lf 1153018270220779568))) (node (node (lf 73733) (lf 3825639465) (lf 70927023808577) (lf 1152996279987568648)) (node (lf 2080563219) (lf 1035945575462789254) (lf 3260747) (lf 999895880608120844)) (node (lf 1318945) (lf 70925010329681) (lf 1080987065535823968) (lf 108861986668570)) (node (lf 12483674284) (lf 62129722499121) (lf 5369126924) (lf 7248511056))) (node (node (lf 13355786375) (lf 105016045559963) (lf 3195149) (lf 792708308456046600)) (node (lf 101715631349897) (lf 1513271053890756686) (lf 3342685) (lf 122052099670028)) (node (lf 8265006124671624773784) (lf 17181712544) (lf 1117002670025932840) (lf 999887084515459104)) (node (lf 103915728511141) (lf 1859795) (lf 16576544782) (lf 103915728511141))) (node (node (lf 6198790635083801870468) (lf 9298023808194401632412) (lf 3326229) (lf 13287669772)) (node (lf 1946378253) (lf 1108007568553853078) (lf 3539315) (lf 96762392346638)) (node (lf 6641602578041397330052) (lf 8121098341) (lf 1117024662405972080) (lf 999889283538616356)) (node (lf 132503030833321) (lf 2040055) (lf 108863665078320) (lf 132503030833321)))) (node (node (node (lf 286727) (lf 1515699) (lf 140754468946164) (lf 122057804054622)) (node (lf 96767761850504) (lf 141300197728433) (lf 3424567) (lf 87968178241548)) (node (lf 34636831121423) (lf 139653010940118) (lf 954846693550620696) (lf 891800697484607514)) (node (lf 101716705222821) (lf 7584194641) (lf 98415418376200) (lf 999907981544636476))) (node (node (lf 303109) (lf 12416622745) (lf 70926889590849) (lf 5903651732698609958920)) (node (lf 14429659287) (lf 876623) (lf 3244369) (lf 103359462211596)) (node (lf 10625756967207516209176) (lf 8657838173) (lf 954873082366558232) (lf 84669643849754)) (node (lf 26941055082509) (lf 2097393) (lf 12013240332) (lf 140746079174736))) (node (node (lf 22541666164743) (lf 12819325083) (lf 3326221) (lf 108860778610696)) (node (lf 1269787) (lf 14430150867) (lf 3211625) (lf 720660604922314766)) (node (lf 1351843) (lf 59930162520101) (lf 9150666019036560490540) (lf 9445732852826087604256)) (node (lf 4228243471) (lf 8389566565) (lf 108863664898074) (lf 4228243471))) (node (node (lf 7379454317793767399558) (lf 4228341791) (lf 3440927) (lf 7247872012)) (node (lf 51131384569883) (lf 6241869907) (lf 3219847) (lf 103360267517966)) (node (lf 8412526040113556504708) (lf 1621357445350457384) (lf 9298240000213807661152) (lf 999889284478255140)) (node (lf 8855234388183685070992) (lf 1056889) (lf 98418102599728) (lf 8855234388183685070992)))) (node (node (node (lf 1204357) (lf 1564851) (lf 115457138711704186634616894) (lf 720650709317550088)) (node (lf 10403111059) (lf 680003) (lf 3309885) (lf 108862657298444)) (node (lf 52228882915343) (lf 1843297) (lf 1080956279210246184) (lf 891802896507895834)) (node (lf 6789194545579406164104) (lf 8657969233) (lf 16576004108) (lf 1153024867290447932))) (node (node (lf 1105927) (lf 16711622809) (lf 9482770506746634698944) (lf 6493974564656153624584)) (node (lf 1253401) (lf 663631) (lf 3162451) (lf 13288308748)) (node (lf 123705863938201) (lf 70925010313249) (lf 1080973872201596956) (lf 846764696245076000)) (node (lf 59926672416781) (lf 2023669) (lf 98417296834574) (lf 59926672416781))) (node (node (lf 9740061028098481635332) (lf 68723570860085) (lf 3260687) (lf 999873890375925768)) (node (lf 86871888846994) (lf 761941) (lf 3309933) (lf 87966299193358)) (node (lf 55528894308389) (lf 15369789605) (lf 9298239982621621616704) (lf 8191147092427720228900)) (node (lf 1450033) (lf 16712114389) (lf 806234503990509600) (lf 1450033))) (node (node (lf 221195) (lf 12819226783) (lf 3277089) (lf 792718200033984524)) (node (lf 33537319477261) (lf 68725718605909) (lf 3506559) (lf 122059079008270)) (node (lf 15503515811) (lf 13429734148749317144620) (lf 9372081032898448162936) (lf 108863463063600)) (node (lf 1482931) (lf 140754200477880) (lf 103362079621180) (lf 1482931)))) (node (node (node (lf 1335443) (lf 1564823) (lf 70927023841401) (lf 74772159496200)) (node (lf 10182981046451145162756) (lf 127008023044231) (lf 3522881) (lf 846773490995822604)) (node (lf 88521357615255) (lf 53332690051105) (lf 1080966174814896186) (lf 792718202986954778)) (node (lf 828759099802157192) (lf 7584194641) (lf 98418102239244) (lf 13288439888))) (node (node (lf 1543626759) (lf 11585104751533025091634) (lf 3211529) (lf 8191093033839028895752)) (node (lf 204809) (lf 647183) (lf 3195229) (lf 6174670860)) (node (lf 106113677861009) (lf 141302345490593) (lf 9150666010240467468316) (lf 87967104892960)) (node (lf 59927477723149) (lf 2007219) (lf 16577511438) (lf 59927477723149))) (node (node (lf 110510650499205) (lf 95509714830349899516968988) (lf 3195157) (lf 87963077820428)) (node (lf 1286173) (lf 122609976631495) (lf 3285391) (lf 90166127788046)) (node (lf 95119098552483) (lf 843875) (lf 9372081002112122585152) (lf 108862657757220)) (node (lf 11216124835161333678124) (lf 16443547829) (lf 108863664980004) (lf 11216124835161333678124))) (node (node (lf 9887652997285959254020) (lf 70922862567473) (lf 3178801) (lf 84668569567244)) (node (lf 6241361933) (lf 12839366271999406669852) (lf 131951059927107) (lf 7248412686)) (node (lf 1384489) (lf 7584178223) (lf 806229004821676040) (lf 999895880608383024)) (node (lf 1482805) (lf 17114816699) (lf 16577511504) (lf 1482805))))) (node (node (node (node (lf 548869) (lf 1098981675520925874) (lf 70926889361469) (lf 12013371472)) (node (lf 10738606216) (lf 106115691323553) (lf 3424565) (lf 108862388830220)) (node (lf 12617777309) (lf 69825364451359) (lf 702645114417414168) (lf 6051252716781923729434)) (node (lf 97318121824421) (lf 1974385) (lf 98415418146824) (lf 999895881548021808))) (node (node (lf 2483101701) (lf 3825639449) (lf 70927023743041) (lf 74772159512584)) (node (lf 10268893331) (lf 126458200121478) (lf 3342667) (lf 96764271394828)) (node (lf 53330676293663) (lf 53332689952801) (lf 1117024658647875696) (lf 108861986799642)) (node (lf 12483657890) (lf 8657969233) (lf 12013142028) (lf 140746079043664))) (node (node (lf 13355901063) (lf 12685107355) (lf 3244301) (lf 846751502105542664)) (node (lf 87971199107208) (lf 1513271053890756686) (lf 3162463) (lf 7248510988)) (node (lf 8265006124671624773776) (lf 15504023779) (lf 8855464068462118993960) (lf 87968178733088)) (node (lf 1433647) (lf 1859763) (lf 12013371406) (lf 1433647))) (node (node (lf 7379382255801213173892) (lf 4362592315) (lf 3162395) (lf 5368823820)) (node (lf 4093878299) (lf 6510272537) (lf 3252619) (lf 96763197653006)) (node (lf 8412526040113757855906) (lf 7584129065) (lf 1135039060915486832) (lf 90167201890340)) (node (lf 132503030833297) (lf 2089207) (lf 96762392371248) (lf 132503030833297)))) (node (node (node (lf 548871) (lf 1564857) (lf 140754468946108) (lf 140749501890668)) (node (lf 1204243) (lf 141300197728417) (lf 3359035) (lf 1153009474127265804)) (node (lf 52229017165839) (lf 123160269340830) (lf 1008889889079164952) (lf 720660608143589402)) (node (lf 97318121808009) (lf 7584194609) (lf 3422666764) (lf 103360267681852))) (node (node (lf 11074084997) (lf 16711622837) (lf 70926889525313) (lf 6493947543058389352456)) (node (lf 14429642899) (lf 876635) (lf 3260753) (lf 103360267517964)) (node (lf 88521357598865) (lf 6510321697) (lf 900812294920142876) (lf 738678305187987488)) (node (lf 59926672416805) (lf 1974448) (lf 12013371404) (lf 122053039210588))) (node (node (lf 9740061028098481635332) (lf 16845856923) (lf 3162383) (lf 74772965359624)) (node (lf 85232590831888008332066826) (lf 14295916691) (lf 3228009) (lf 84667764260878)) (node (lf 15235063971) (lf 7852630117) (lf 9298239971626505338924) (lf 891809494248849444)) (node (lf 11879702695) (lf 8389566517) (lf 98416626204698) (lf 11879702695))) (node (node (lf 7379454317793767399556) (lf 8523341871) (lf 3490079) (lf 140746078404620)) (node (lf 2214830093) (lf 8255152219) (lf 3416479) (lf 999902477677985806)) (node (lf 8412526040113757855876) (lf 1621361844068057128) (lf 9298276037806919712880) (lf 846773492338098224)) (node (lf 8855301943827363070096) (lf 140754200477940) (lf 98418102730800) (lf 8855301943827363070096)))) (node (node (node (lf 1335429) (lf 1466535) (lf 141304358756543) (lf 738665108095467528)) (node (lf 14161240211) (lf 811075) (lf 3350935) (lf 90165322481676)) (node (lf 86441664369572614550798358) (lf 6510338141) (lf 1080958478233501740) (lf 738675007458410522)) (node (lf 828759099802173604) (lf 8657969201) (lf 98416625664012) (lf 103361341521980))) (node (node (lf 1006706695) (lf 9150449853405299277976) (lf 9482761497348356702400) (lf 720650712538939400)) (node (lf 204823) (lf 5436465167) (lf 3277139) (lf 122059079008268)) (node (lf 106113677893777) (lf 8657838161) (lf 8855392004271011168284) (lf 846764698124124192)) (node (lf 33538124849165) (lf 2056437) (lf 98418102239246) (lf 33538124849165))) (node (node (lf 1188972293469052932) (lf 68723839311925) (lf 3293455) (lf 74774039199752)) (node (lf 102265185861787) (lf 7852499029) (lf 3342701) (lf 87967104499726)) (node (lf 55528894341157) (lf 16443547813) (lf 9372026958916594040896) (lf 891816091318714404)) (node (lf 35737416622125) (lf 16712114357) (lf 806241101060374560) (lf 35737416622125))) (node (node (lf 1206980094170578948) (lf 17114325167) (lf 3326241) (lf 846761396367736844)) (node (lf 51129505521677) (lf 68725718605853) (lf 3539327) (lf 13288439822)) (node (lf 15503581351) (lf 13429788193594314407980) (lf 74770213339144) (lf 999907980739330096)) (node (lf 1532083) (lf 8523849851) (lf 135802303152188) (lf 1532083)))) (node (node (node (lf 89070240841860) (lf 1368215) (lf 70927023841393) (lf 74772964802568)) (node (lf 10182981059645553180690) (lf 126458200129735) (lf 3547567) (lf 108863462703116)) (node (lf 105014166282395) (lf 6510338129) (lf 1080969473349779520) (lf 846761397710192666)) (node (lf 12550774947) (lf 7584194609) (lf 13287972876) (lf 13288439900))) (node (node (lf 2617368583) (lf 94905178124558541550665754) (lf 3227913) (lf 792708306576998408)) (node (lf 466969) (lf 1513271053890756686) (lf 3244381) (lf 122052099571724)) (node (lf 123705863905425) (lf 17181712606) (lf 9298239962830412316700) (lf 999887084515360800)) (node (lf 11879686309) (lf 2056419) (lf 5369126926) (lf 11879686309))) (node (node (lf 92919001325701) (lf 103916399665309) (lf 3227925) (lf 90162369511436)) (node (lf 2214830107) (lf 122609976533143) (lf 3309935) (lf 999889283538255886)) (node (lf 125905692565667) (lf 127008828350631) (lf 1080987069293920352) (lf 999907979934023716)) (node (lf 11216124835161333661736) (lf 16443416757) (lf 98417297195044) (lf 11216124835161333661736))) (node (node (lf 9961593097067773902854) (lf 96718788228421268288241712) (lf 3211569) (lf 84669643309068)) (node (lf 6241624093) (lf 12839492374438441861148) (lf 864785690951942188) (lf 140746078945294)) (node (lf 3288670245) (lf 8523702319) (lf 806232303356608520) (lf 96764271657008)) (node (lf 4094074917) (lf 2072701) (lf 16577511516) (lf 4094074917))))) (node (node (node (node (lf 90119) (lf 516153) (lf 68727329366109) (lf 7986839632)) (node (lf 11812348040) (lf 106115557171361) (lf 3359031) (lf 87966299193356)) (node (lf 1302559) (lf 105785658228184424664121374) (lf 837753103238774808) (lf 6493974574551758274586)) (node (lf 92919941079177) (lf 925805) (lf 74774777298952) (lf 108864268271676))) (node (node (lf 106501) (lf 4362543145) (lf 70927023611969) (lf 74772964818952)) (node (lf 10671562903) (lf 13490512009) (lf 3178833) (lf 1153018270220419084)) (node (lf 53330676293661) (lf 70925010329633) (lf 1135039057157390448) (lf 84668570009626)) (node (lf 12483674274) (lf 7583965233) (lf 7986610188) (lf 122053039210576))) (node (node (lf 13356032135) (lf 16845873339) (lf 3260685) (lf 846751502910849032)) (node (lf 101165808427158) (lf 184725470445649) (lf 3318163) (lf 122053039210508)) (node (lf 8265006124671624741008) (lf 15504007331) (lf 9150666016837537234984) (lf 1153009474127757344)) (node (lf 3288719375) (lf 1728691) (lf 806234503587856410) (lf 3288719375))) (node (node (lf 7379454313395251101828) (lf 4362592287) (lf 3195163) (lf 6174130188)) (node (lf 6241361947) (lf 1549291054145634328) (lf 3449251) (lf 999895880608120846)) (node (lf 8412490009117514285188) (lf 8120999977) (lf 8855446078252865290324) (lf 999889283538714660)) (node (lf 7084346957107568115856) (lf 2023655) (lf 98418102501424) (lf 7084346957107568115856)))) (node (node (node (lf 548883) (lf 1515687) (lf 140754468896956) (lf 74767730311176)) (node (lf 188435) (lf 106115288670369) (lf 3391803) (lf 792723697592205324)) (node (lf 17044242358287) (lf 139653010940062) (lf 1026904287588679704) (lf 720660608948895770)) (node (lf 101716168319113) (lf 925777) (lf 12012601356) (lf 999902477678149692))) (node (node (lf 1122437) (lf 12416524441) (lf 70926621089857) (lf 693629114774667272)) (node (lf 10671546503) (lf 12175328519692063621130) (lf 3293521) (lf 103361341259788)) (node (lf 123705863954585) (lf 70925010313297) (lf 7822203199355556839452) (lf 738678305993293856)) (node (lf 33538393350157) (lf 17181843632) (lf 98416625664014) (lf 1153043558988234844))) (node (node (lf 1188963496369373188) (lf 1548349) (lf 3211535) (lf 999873890375827464)) (node (lf 85232590957988797898440714) (lf 14430134419) (lf 3178861) (lf 84668569567246)) (node (lf 1368227) (lf 7315693605) (lf 1080973873409556526) (lf 792723699739787300)) (node (lf 12819243183) (lf 16980582645) (lf 135800021549082) (lf 12819243183))) (node (node (lf 106507) (lf 8523341855) (lf 3178785) (lf 720660604922314764)) (node (lf 4093911069) (lf 6241869851) (lf 3383707) (lf 13288210446)) (node (lf 6912548903) (lf 893035) (lf 9372063014101892137072) (lf 846773493143404592)) (node (lf 434227) (lf 1153058410315284664) (lf 103359462211635) (lf 434227)))) (node (node (node (lf 1204359) (lf 1466519) (lf 1153061709118619838) (lf 792708304429219848)) (node (lf 945853788618670227) (lf 15369674953) (lf 3375425) (lf 90166127788044)) (node (lf 86441664369572614550765582) (lf 53332690051153) (lf 1080959577745129518) (lf 8191093043734633545754)) (node (lf 792726454291169416) (lf 7583965233) (lf 98417028366348) (lf 999902478617788476))) (node (node (lf 1543577607) (lf 1531963) (lf 3547567) (lf 738665111048454152)) (node (lf 2214797321) (lf 778319) (lf 3227993) (lf 13288439820)) (node (lf 123705863938193) (lf 6510223393) (lf 8855446047466539712540) (lf 108862389223456)) (node (lf 59927477723173) (lf 2007267) (lf 103366105989134) (lf 59927477723173))) (node (node (lf 110510650499207) (lf 68723839311901) (lf 3326223) (lf 999873891315466248)) (node (lf 102265051635858) (lf 16376307922) (lf 3162479) (lf 792723697592205326)) (node (lf 88253503491431971867082756) (lf 134155788370084) (lf 9298276011418640646208) (lf 846766895268331556)) (node (lf 35737416605737) (lf 16980549861) (lf 98417028988960) (lf 35737416605737))) (node (node (lf 1206988890263601156) (lf 1581121) (lf 3195173) (lf 108861986127884)) (node (lf 51131384602653) (lf 68725987057749) (lf 94567664214060) (lf 6174670862)) (node (lf 15503515783) (lf 13429788191944845590572) (lf 98415417589768) (lf 108863463194672)) (node (lf 1466531) (lf 8389615675) (lf 103366106382396) (lf 1466531)))) (node (node (node (lf 1089541) (lf 9076653869361316282518) (lf 70927023841345) (lf 999873890375270408)) (node (lf 10182981059645553131524) (lf 117661167575174) (lf 3162443) (lf 96762392346636)) (node (lf 122606352326811) (lf 8657838175) (lf 123158725263456) (lf 846761398515499034)) (node (lf 102266259734690) (lf 70926084186193) (lf 13289021452) (lf 122059079123038))) (node (node (lf 10134560903) (lf 11585104751532957909018) (lf 3326217) (lf 792708307382304776)) (node (lf 2214797321) (lf 184724396580942) (lf 3277149) (lf 7248412684)) (node (lf 123708011454609) (lf 15101313184) (lf 1026930677478359080) (lf 87968178634784)) (node (lf 12685025453) (lf 2056403) (lf 12013142030) (lf 12685025453))) (node (node (lf 110511187435657) (lf 7084401006900703232156) (lf 3277077) (lf 96760244584460)) (node (lf 18143888236557) (lf 1108007568553951382) (lf 3391859) (lf 846773490995822606)) (node (lf 99517413531813) (lf 135255434215590) (lf 1080989268317175908) (lf 108862657888292)) (node (lf 132503030849705) (lf 1040503) (lf 135800692539428) (lf 132503030849705))) (node (node (lf 9961593105863866925062) (lf 96718788228421268288176160) (lf 3309873) (lf 738678302235164684)) (node (lf 51131384569869) (lf 12839492372788973043740) (lf 963886874261880899) (lf 122052099670030)) (node (lf 2751766537) (lf 13503584177088205996110) (lf 806234502379896840) (lf 1153018270220681264)) (node (lf 93091568025198314593337380) (lf 68727732019293) (lf 13289021548) (lf 93091568025198314593337380))))))
set_option maxRecDepth 524288 in
private def p13492 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc02111c2ef02f3024406740a38f22036c0998137014620f403c815383721d5c016818d00c6010c3c340a381b60c4c3c8836f0f1a112422384d3097e028c1ba84010f260cec09cc78f05d22062051c13702661e440dc87570f0e04e4021802d014504e60d48445087a11043dc813702721914010803500fe07140f3817b00a101ae3c6879100d614e41b7844908821114269843d02a60dd42008793052205140a18083016613aa0a9c1b90eae052c0d487d30c8a00d43dc807f038a117a035c79101b601ac14740a3831a018a035c0db0f0e1e441b7878d00de17c42fa84490882111426984dd087a1174035837306ea0f2c20087930522028c0418043028e02cc06080c3004e0b4c04d800f09160ba43c7830f082210541c1837f0312087c0e28359029e05e2051c7b90c8a1f5c010803500fe07240e580db0f1a17bc2f982d301760284026809b02a6088c0f780a3090501ae222843d0f220a14035453990621fdc3228083028a0a443c9840d01f610041958538906306a40dc875702961f4c07d883c8fa7020c016818d028a20c40b3428f907a01e4142c0830be217d40d481b90eae00b40c6814b02c6059c1ed87d3028e018c142828e907b19143fec02100e909ce05380c304e61fbe0e6821e8faf19143eac03500f9152e0d987f689db06cc270406b804e191401a806a89d7191401084e9806a013a273c03500fd13961f5854a89c72094270c02700ed136e03b800100fd135e22087b908921374037836f038e064403f8081060a003424544cd801201f20c8c36f038e0e0a0c4c1890322087a263c3870f2113160e380808947010c3f7449d80e61312209c06f0fad0bc60d987fc847f01cc17841f183e208fa11cc1f1047107fe1ef8412819f01cc06740cd80e60332040c071010107be0f781fe80fb01c403e416184ca058203ac06f00e901e6037807880f701bc03d4491893a124224ac4e709450826273820888c712542314457892a115a24fc4eb093d11de2758476891f13b42474493898e124a164c4db059112de27284cc896b139425b44a189d21282245c4e9091512ce27484d68763138c1d844a389c20ec2164c4b50591128625982c8855f128c157449f89420aba245c49f055d082624582088913122410443e3859e1f52119c3e304651f261f187c8882f0f9420b43f187c60fc21f6c3e307d9025e0fc809684a30f9c128435f87ce0d7a055c3e901550b7e1f482de85c70fa4171419d8036067406b483b810620e6021802d031a20de1538066906b06f422f42058be206a40a5816702c60f6c1024833837a059a418c16307b608a2410c0770887110c2758820905f0fac29247ef805a1fba26ec4c709b90a3e147882d807e010410f482b86de0e0a26fc02300d510fe24a843e8897112c24a84b1058101b622184eb087601ae05d804e802301ac008806c82db102417e416584120ec426f8488802b05b400a816488cf13ac233482983020152413c43b104b13ac22148238046207a3e1c40906e90776010818100ee1f0c0ee48218876013a170c3e905c1207e05f804e903b052c0d2481b81f203f435d4481892a1202264c0b3013511b6264846c90330b4c17d4817817e015240ac2fb102712ec25444d189a213ac254445b89d6116a408c44708e604aa407c0b901351176272845c901b0604405c0bb00ab008c02a4475892a11d2404c2b305761bba403c14b033d20160a5816290071254225447389b611ca25dc4eb0975200619b82c68fff03dc17e47fd80421fd23fdc335058d1fe6225849509620b1a3fbc02100ed1fd615587e48fe70fa41f283108fe30fa41f2830a8fdf052c00e47ed80420142262c0df0fb20244262446989b611a23f5c02f00d11fa602182a705411f1e0be87c68fcf07040a581668fcb1f7403b47e38386079a3f0c409037603fc1ba87b500f11f7e0fc81f700391f763da83748d870ca4361447f898e11fa154c4b109860afc15482fa863f0c7c3ee831d06521eba3eec31f0f4a0c543d4431f863e0cd419587a08fb705c415047d980de009c0768074845f019c032822f018d1f5e013807b0f6a0dca269c4c709a51f5605682de8fa707cc11582048fa3013c226c44d09d210e2252c4a5055d1f3e2258495096110f6272843c87e70f8c1f944ef89d6134211ec1f104790bc617881130199131606684650881126e26284e9094d12162738484891b13bc246447181fa19ea114c1f30452081221bc0e70cdd0fbe094844309d611c21eac437093508b61f183d5045a0fba3e6c1f507ca0fec1e4423b87ee07c411d445f82960682207c4db08bd103620783b508191f2e1f183d10f990ef61de835684630f8c11843bf87c61f2a1a3c3e702e60d1c1af40c9876a0efc16b40c581920844062423184620f4c1f8456f8aa215b420f856e89970f8c11883f28337134427584ca832f065c107819a8f9b08c41f8423384660fca3e5c23307e11f261e883ec8f8f00a40d580770f8b07643e1c44309d611f23e0c447097f136c25f4479898e11e23dfc1c700fd01de037807680ff01c403f44df89da137a3dec38d06e5121e0ff84838412120c27784868f7702dc09447b989d211323dbc0c1043d119627484648f6b134c26384488f670d3c1b9417187ce05c410f425182e20d7a055c0ab05bd0586110825104f9056e0ad81610039) (q (ReplayFast.packedGroup 6 0x1ed21c9c2b3072506461c68190894301bc3f0449b874e224220ac33b08290f8e14984a085930a4c164437d838221a2111c0e704450dee1f483e284070f24101816a83db020c14481ec860f0cdc428418985d20c5c1bd837d0a7e126c18340a3868a0942032c32f0585010605b80988023004403280a300cd0046020803f09ae062400840d3823e034a120c1bf0482073c0cf40d38202034a457c2e910a9225e0d9888b0f9e225a456c2b51091222619b888891430ac44504829895610f4414476d81ba1db2455c021115306e4453c077104a12a4452c2b310c1228e4468444901721bc21f880a85530ca43e580fb05a60aa2012c17f00491aae01a86aa91430c9415f489f856a20b244ec2b900f9114601a84510f7d226e1a781b9005201dc22484d307eb0dbc1c3837284e70ad44304047808e09ca1f6c0e301ce1b121e7c3cf07d907fe1fa81fe91330b0c25484a7104a1ee426d4209807600f410443bf87a60efa0bac17503a1105620a8121061d148629082330996004244bc0f500f122560168201031e058a449c313061d092e12580d4844f076411381da8be700a42f94891856a00d40c087ec851f0a3c3dc84a70f6d223e21e880c82f308dc0bc445188a2223621e84de82270ae40894025804a014223dc47b03b1222e19882c28f7703c43dd4889817204a2443c24b033d221619b82bc9107041c059814291030a441d545f58bea12a200cc019068e0a8243fc02d0c8921f602182a08283041c059814080a30ad401a82c1087e01423f6c2c1087e1fb243dc0d90036067a43cc2fd10ef1f0403c487590961f2a29fc3170a7d21ce017829890e310241b7807a90bf0acc42f486f874e0b1a0d1c245034521b619b80bf009d21ae15982c089e313c40ff40cd85de038406648698296219e12281a490cb06cc03b485390a601e23c3c021009d011602287868e6b03e40768734858b137c21f82c4906700d426f404f806a0ad4419804e8f6f0acc1cb82c0815300d405440638f6e018a428c2b5057d044e08987d490430ac442840a980422082052c0a9014a0072431c2b500fd1f4615a80350fa201fa2bfc5b3006a15fa430c39b0581158603b855f8736112a2a1c2b50101150618e853f85620b121b4c2b505810d9e01a884286c70d8c1b4855f06ce158a1b4c36506d215821b1c5410a860d8c29f485f87160b0a42ec2d310a9216e1b782b3091521661d182c2908f0404423485783660e341ba4147820e051a42ac0fb0f96214e3e082fa893f0ba4158849e90a30c7415f484986520afa3eec0df036601e2057c8250f72212403a40a7815e029c032407b8fba01ea427c11f0619117e177845e909b0b4c1e5484b8f9e0b0a424c00100f9211e12280d700360692422c4a9104a1f2e01380fb00e908c63e5823105311ed6014834f0f69210e15a82c108ae01fa420c029037201da41fc2b3071e0b021c9c32f07260af2154c803055120f6010883781ea01d2419c43f057d1e361e582e90f1920c605d809a88af115c258482d86620afa413c4a7057910fe21f84b08d570084355481390260c0240fc4af05811ed61b987b500ed203e3e780768fef0bbc24f447b8f7211ea3ebc2dd045d1efe15d87be8fa7100419983008f7b026c004804e8f270b2c16b478d897e0aba374c36f0f7901ae03586e88987118c26142e1859e0b82399c00901351c7624883b08d5703b429c881e80d71aac013871d0d561e34035873301ea01d42238473088a117419680b90252041c3c9471d8f1a01ac39986ab0e3a127617781090939114e177810908a603323c9c6ab00d61ccc3c680f5020a1e4a3dbc01902d11e4e069808d0f230b4c407478f805a0194034818d01111e1e023821e8eaf0ae43ab476d8122026a3abc10d00f919160a588328beb20943ec440f881e111a2f9c1ab00ed17c60e681a0847f0244071823e887310e43dc828e89e70ae427945ef8036059a036c06d0fed110e01a802101f602ec22180748a73209c03a44f3822601f2241c02f090513ae1a2835e851f0aec14744d781861eda1e5c2e90795131e23684f303fd120e153804300c9117e04880e70199114e234845300f90de620083a106f10f6e01a80bb00990f2e18a82fa86ab010c00e435388020e841ba42f5905a018a035c06b0d550a3e01a87be850b03a403c406b898e1ba415d806a84e7052400e422986ea0ab417e415386a60d541e4411b862a0bf2051c0c1031101ae3c6879100de0dbc03581070146046c3b681b3038e01dc03c8081000a113c277849f05ea0dd208dc0fb01460dbc037883d0236133c0a980788237041c0b7811b0e39028e083836f00de17bc2f9844101461ee43b687d702361c74074816e8237020c2f885f5023a046c0c48787040b00bc021883682df1194177828f0199054e041836f0be217d40d481b90eae00b40c6814b02ce0d241b884010f260a440a9827303cd01ae3c8878d0bde17cc035876d0366028c09cc0fb00f1028e0e381b306de112422084d709a611fc26e87b906ea07640ed8191070201fc040840107fe05bc133822703fe00ec10484f080d71e443c6806b014604e407d883d00f2020c0dc8757031a06e43ab814b035200b40b3816307b6081411480c3028104e607d8447097e0c4c1428138819f119417780cf051f003c245428586260cec3c9840105a6) (ReplayFast.packedGroup 6 0x25a06fc035113900ce0258147006616cc28f80de8067051c0da81030066210c0e288da806700cc476857e8207040c0e281f703ea06f40cf410380620da425387b9056a07dc0fc810300fd06d61c5804a828f125c0254127895e21aa036c17f02fa1602025c5c500da17b40e3804b01a2162a025c04b0ba904960d480d881a3008c05d87d080db1824169860900da17442d687cb088a117401380e7012213242e285ff01a2120c2c5803500da174430482ef056a01443e5885508820c4c19787b90c1a01f4148814681a3171402880830b1600d42d6806d0ba2038c068406d8bfe01b402582170b1607dc0fc801d0066036c2d680d191461ff2036c04b03ee07e400e80330b8a0ad402881f501a2041c08f860900fa182c3dc8317057d012e2e2804b006200bc02881f503e60ad42d6858b0bc201b4273844f104a17cc27087fd0bda06a406d828904bd01b60fb81f5038a067c0e381bf0bd9012e2d680310bc2049400f812700ee11242228479087a117403685b703fa03e426f800b009501b60368127836a17da036c125006a007c0364125805e162a06bc317115d017627184a880a3014402e80d7038e163a06bc051024a16c42e281b3024e12a441280790fba036c06b85ae824f014409285c5074620042d8412580ba071c028405d80a2074c06c81a900ba16b42eb85c5072e049202ec05103a603640d483a300ba049c13985b0860f12a425388250f72136a139c84300022312093c337024e01441d182c6824f17d402e4125856a049c26d80810892209423f84a903b604941614127889e11543dc882508fe129c03c81db024e0b0a02ec0510746165c2c782b500ba02043dc84a7110901762c7810904e5016602e80590039084e06e888881b3085410981f703ea07440cf4057855a0bfa028c05700a203641e283c707760f04183823d0b710c1e06c85c50b1e037e159857901be03ce010856081bf07dc0f981a9037216cc01881630fbe05ec159838b00661fb206cc2b508de036408480df060e02be25480af094d036623780f301b215ec010886c81b311bc06b80db0fb2111c23980d907ef041c44440d983ea07e406c40f388de14ac22080f301ae036c03a8079003e00a40d4821707ee176a079c5d11082171c1fb81c30352172407980788a571ee415a81f503f215f403e8107047a03642e5446f8a560ad42ca827301ae036c23787b900fa1f542e9446f88de222215fc4a7057d14ae15a85ab0a56129c44f45d5842e17fa2e9c5770afb00cc476452b8f7211940664273820e07d40fc80d90b2901462d880570b2e01442eb82730952209442085d30a3f06f41fb4497805222a2028c5970afa16c402885d3091b0e3c0124051804212340bd838f00a1123601888df0352175c1cd88c487ef06344714355867e147a10bc1f703f20d5202bc0570b6a17542c0802310d9015e2f585d50776082c1e3821705ae031c16980b90a56015c285423d808623b2081c0330039016e44684aa80af015c02d87de81970fdc24b848d047a032c081449982fe0152236c019116109f60dd8868800f001c006885a81ef03dc4794119823209f4236849886371e9418d87a886031f0418048698042229a3e7c7cf10d5127e24f886891ff0dcc26984af107d23f6198887487270e4c26888b891f7137c21f88a491f3091413048d38802234a47bc1bf034523d607e88f388120c02478c0fb027223be3e0884c91db00bc3ef44ad895a14fa475c027114d104e1a7841291d313441b944b7896e12aa471c02d11bd1c7e071871e8f5f03d4471441383720dbc1c384128a670cc43d7433386661e82296c84b00ed0d9629983650a5917be44385ee91cf073c443c18b030a087a266c1cf110d033608484cd0199239610e8157841e031a04cc24504bd012e0ab8009009602622ddc24501b116e62dc85bb0791238e06f872a91c31d14074871091bf07cc0fb81628507073c14181e6914317d445048dd8bea2292440c88103cd236e0fa81f7034d0aae0e182aa8fc70a243f148b9880222e246cc4bf05fd235e0e2889290ff063443f48d5830a07340f348d386de0e241b848d186de0e1c1b848cf81f201aa466c2e905f1136626c88a491970ab417c48c98806149a0d2c1bd0349231e1a487e691730e2445c48c5856a203a461c11f0202091406a47e187fa10ce208843286eb0dbc1c5837486e70dbc1c5837285eb135c17a43e181fe1f821efc3df07c20dfa460c28d0202050a03dc0fb080201ea3e2c7c510c922f615988bc917f02ec073809a917b0dbc1c0482787160acc41348bb8382098a075c40901d60bf2077c0b901dd205e0bd8816916f01cc45b48b986de0dd2114c1b1081203dc11448b785de216a45ac0930039083610680c682d307cc0fb8168830f063c0c3821e903f137440f48b38036058a3e1c1b10f8522c61bd801c81c30bbc07082fa9127052c45844d990b6129a1c1c36f0952136442f83830822224a077c0ef025522c612281c1033d224612282628e1f038c07680fb0e1d17be00985ee82d707cc0fb816a901f203c160474b862e0cbc3a542ab83160aaa06bc1f903ea035a3d7c32506721eba438c0e300e921a6254853e90a3212c03a42ab840200520c4c2ab0311004604180108fc306ec438445381c2114a067c073019d05be039816e89b70ad426d47b58372))) (q (ReplayFast.packedGroup 6 0x12a425d841e82670ba418b82fd097e12b2098c4bd08ba000a097c0f90ff904b607f816c8143059c00a814d07ba0f2204ec2d110e5000e0508003013904860b981770039032e0db81f6814f109405340c187160e0a056c253019501ee013807a814f0e14210404180460102033c3310775006e33c80e70d75005e00b8133025e05c400d824b0206019c18840178036005c090830f00cf09c40d340178fe207e400b80c3005e135c00880a700ce04c4096813b061a02b408182cf054203541ae83ad07f61f3420b80c105320efc1ec843481830f441eb843480cf1fc40fc80170182030c01780670b56061c056884f012e0ee41e182cd06ae0a62053c7f103f2030c187830b025a029c056417183f2005c06080c3005e04f4033817104ea0c4443e80ac84eb03040fc802f002e04f4033833b07ca0c240c38275082e0a6c14c4275861a0c4419d80c9082d069e13a81a6883f0bbc073858a874b0e9421143f1871a06cc10481c700021f121e8c3d107e10d4e27784bb065e1004465835287f3052c0e08894807f00fc45a43ed889601e2152c045054909fe244848f04fd0f16071867a814f010c03380a70b550eee15a80cd05850dce197843706f1091e15a852c81cb0e8c0d9880e81c7038c07d8727004e0eec072872b0e361f3c43240e581f6091c071863101da031c0728727005e0dcc2e785cd00220fb424b8715029609021ddc39b0e550dce153872285571ee41b7848b001a1efa134c2970555091e07d824701c61c9a123c0e301f60e3c05d80270a561b3a11ec88300f9085e05d88290f6d085644784aa84170ab41b8420383661ba426784d50f72200c3df800110c907de0d685b883eb00c40a9820283e7040c14f41e3848e11ea0ccc31710e9031e0cc80c70e0e1c440d9866e8333066438641df902a0af20ccc0c70e0e0e9c3e784e10cdd02060e383a3099e1354269808109661204257819103b6109c42f40c7818e1c14386866f092e1c42063c1df0e12070c0cc862b031a00b40a58895014a01a438540a5814a031a0efc66f004e1b2c38682b501f201d441284a910c21c420ccc66f0e1a0e3c01080bb0a561b2a0c9c0930bdd05ae2048374824f0dbc15d84a4804b00940938033805e085c2fc8033009504d609a855282d300840a3844508ba058e04885ba824f009402580330b0a180422185be824b008405d80e30a7213a2025c5a50b3e08f42bb858f006a23ec02540258bce012c01285d904160854092819902c606a41cd85810b36008446285b4804b0094092c23d0bc501b6208842b0ab500960a883c507760d5c012834f0096179a012c5ed042a0544105819300da00941c38544804b0094092812682c707dc0f9803102c500960b485ad024e05ac01280330b31009609381690b5a05ac1c281b90b1e00942cf823d0aed05ae2ee81b90b4905a609381a903ee07d40188168824f049c1c285a502d617742d6836f0f6905ae1d681f5034905a646f81df033d049e134804b075a0e1401981690692049c1b941698b3200c40b481e302d509a61d68033070a09a42bb80250b1d09a61d6823d0066167a113c1db083e0642104c1c7057611ba040c2b306de133c25983df09aa12043dc81c703221efc04081db044e09a4003830504120fe4278412789a6049a0b4c03102d114d605d852a89a30084407443789a2216217bc5350a6e0bdc29e40dd8e1e10dc33d80dd0d1110de07884368b8b1ebc470425f804e097a1f6c3ed0e5514ae15a852a881f185c0bf868e84bf03ec3e5840f014105260a4816681cb039412f80fb0e3d097e072825e88e306f440340e581f2039423845bb80460b4c45f45b98ede16e425488250f961a6a2dcc6df00d622b43b743bd907a03d440843b5856620b2171c331102620b214dc3b5077902c61bd801d053602c417145b790b6209a211c4230f0516ce41285b08847108c3bf456f820e16ea2aac8e910bd108e15486a68233099c08c4281888a10f422e859684ff09ac11d42078502081c13f441d882215bc211855480d300bc153804300d11046208841c8b63009c4384283837e0a0a2d7c1bd11a90d9e198874a85c30e6c1b34191857606420d2c14b034902b605682e08b5b012c30245ab808a1f6a2cbc0230f79013622e8733009910e621c83da8b2b0cb4429452187d614822bec57d00d5162e19488188afb15f43ca457f80460ca405d804e8afb0aa4357457b857201c43dc848b001a1d5a2bcc38b1179114e07482bb021205bc22088370002000c2294573804e231228fc51f0f1611b6153802f008611b414f45718356203a2b0c7bf000200242abc0f10f21033625480cd094d147e28f87968a570b0421f84e88a3f01ac32483690dd9139e1e1835682b306b40ac44e386de215a264c1c70f8d0b5e1e183b705ad131615d84c488f7070440e447981f621e2217c3eb0ac505e61778178885b03ec209442b884615bc210c4230855107620e856f084611e220ec421084a10742ab442b885a15ca211c42f084610aa23cc4210836154a215c42b0ae111be23d807e88af1f2c07d88ee87df0ba418e885c87a70b1c1e3c4ab087a20ca1e0c0b901da0fbc3ec4369806a23ea066c4670f720332114c3310746222c25484bb09de08a215fc2b3109109ce1e9879284bf1ab40738674836b115c163414781d201d2081c2cf015a) (q (ReplayFast.packedGroup 6 0xe2c350833f026502ae02780b102b2013405588a10c661b441e38820815702c40268159009e02aa06fc38b0259035e1cd855c81570c7404480ab054e0d52055c31d02e61b8408683c0809f056405882b1009a02ac027831d07161a8415e82e9094e001c30b838b0589013e05581590162046c0268423051a0fbc31f8021063a208425484a7104a1ee43fe80db0c7e021c372804f0282037a055c04d01561dcc16980d682b30134058877905d21a7c18a885c8237013408d80b082430f9c151411b824216e40ac86a108120e6c08d4159856216e418681590736134431f85b902b202ac3b941218d3e0c342dc877905d20c54090415b870e0f820acc30d05d20c5c090408b82b20a1a026c15b011602c402682b10f3a1adc18b839710e906062d984a882db0c5c192874482b702ac0ad804d011602c40c083a705620b0c255843d02d90606362865509361c020b6c2b110ea2034310415b809a0c74058415983220c14262411d82fa0d3c0ac408b8162013404580ab023a0e8c2a084a705621acc33182e9050d022e02680b102b605b41d1808b03020d84309418185620c740ce415b809a056c058816d0c4606041ae416d81620474026415b809a02c40ad811d0746065c18780870a25056e02680b10562056c1898859095610f40ca816d062606541588859095212ec1d181d505d20ac4169858b083e09c40ef80db0c220ff430c8245051a22ea0eac2b10626067610a8858832b0ac4129885882b701341d180b105620b04255843d023a056c0b6c80d0c39056e1d1831702670ba4280812d8a06136208ec2b103ed046e07e813281eb0ff41a9404d809a1e8c02680b108ae1afa026c38d02da047407a80b1032a01ac0d8804d0c36193420480ff00f2111c25f811a809b02c407a811d02da0654096806b0d760ba40c083150d76102440d815b05fa02ec0118057097a10ec026412d816203d408e816d0302065403580210a96111421e812d07b61bda096c54b088e12fc1748315025906560ca8181063206cc360828d010e199428e81d500460ae20cac19d0c3505b61c6811d0555048607f81dc823b05b4055c1f9054e010c017829f0fd20dec09080ab0596047443940ab815606520b6c0b10d6206cc0b641dd90ee04b20b6c16d0d6104761dc84e681ab047412180d481eb03d4045838d018a144405c80bb0c6903d61ce80f5054e02c419f855d06420c5439d40f581620774358879905a206cc07a820083bb02c419f8799062a0e741698566833b06cc0ce40f585d203d20cec8f10c9905b6478879882bf05b4291415b85a61aea072c1ad03661a52058c31b01621e141cd80e50c821b9c15a805b806a016a072c7850d46125c3a981f90ee902c6058831b01ca195c147870281cb056c058831b010e039430f828f0cd103961d181b30a2a070428f819d030200840ee851301ca09dc0af825505e106762b9862882b702c418d815b0d321b0c1c2415b8366125c434863a81630c6c058879f0d8e07e438182b504961daa058c0b102b606740fcc2a70086128c1bd829e833b0e8c35a815d836615ca0adc3a3005e19a437981b300860a9c2a4819d06f600740ad815d00d20d8c1df8872833b0a7c37940b1874600bc1e182b50776010c15387e9053e0d6405883670d3206cc0fc854901b606741678716878719a424b86dc87771ad424b875c864f112426e8326874b06cc4754385835a0dae1a7855486cf0e8c0be834f06d612dc4354365838e22621b0c0c5067302e42884333838e15e2193c38d06de071c15d820307e20d841c04319810e0c62191c36f073a128218dc7a706de1e843bd839d0d7a226c3b1831b0942147a18dc6bd0ef600c437c83f1040605ec463431983821452036c06d027e0e12057c0ed015d0b3e07487668557021c0cb832f0a25035608080d484ab147412a8518802b1f2400a40c185660302143c0710555049e0388126846b0d9429840e781c6039a100c1730e6d063e34e82cf0ee5039e35980e70ced035e3b8869d01ae1dca0b6c16d06460c64199873c8187063c1008287018608d200ac22d099600520b6c16d06361d0218cc32706321cea191c33906ce0c8c3a143858a4a14a420d85268027004c4594103903601aa053c103003901b6208806d083a029c214855882db14cc0b642b9806a0ae41ed844d00fd0e0e1f5842286e70cd4211435d863a202a054c0bb01510d5e071807486a709dc21942e787d61b0216fc0b905cd08461d383a4832b01a40ca821105bd035e06b877483bf0ba407e81de869b0ff4138411b8c9a0ba408d40f581ea1652187c30f02fa1852197c32f0c7a05f431b432f830205fc3a7430f8302103a02dc05b05810c360dd81b30b710a6e0c6829a8617052c12083f9112600fc3f742cf81fe16e214dc0830fc509e6177867284eb101c1a6837084e30c5c46640eb85de03aa124c101049203520f5c88103d5094e254882509d9092e01483a70ae108ae422886a8417230c071405789de12ec20487c301fa015a032c3a900c906ae0d5802907520cbc123409d865e2164254837306a60d2404e41f983660e8c1f641f7804e03920c3c4090416061a0d3c1bf048a21ea0b5c1b702d5061e20487fe82ef07f400140ef84f203ba039c0730fed05ce39c82a90d0905c611580a482db0d9c3a3416787361eca0a6c2c10277) (ReplayFast.packedGroup 6 0xf400a82a700be0ea420c842f00c30a9c065405f80c200f402b8015072a1afc3d180fb01ce017a030c03d072a015c35f876509921bea00ac063007a018402b83350752106435b86f50f3a0ad403283eb095200541f68825060e0a1407f81c50e4a224c2be4063807a018402b86b70dea1d7c0d5879c80c3015c3cd405f80ae1e8c01e84190afa1034202827b0155015e01e8419005e01ec02b8063013a0e7c417405780ae00f420c809d06e60e7c02f840107061dcc15380df0ab9017e04e8057007a10641b9839f00f6017c073841906e60e7c06c405f807a1064206856b00be04f40c78043054e01a4030806c813b00f420c807b00ae00bc34f877908020cac1cc83eb01f602c4031856d013a1032058c05f079e15a409b853a80af00f402b80b10802035c06182a708321482061c03d0742030a06bc4010742035c06140cb8466032a036c419067a01b4184829e81cf0a9c02181f90946230c0f940d7854e0cd41f580d701bf158c09e80cb80c201a2061c6b302ba1bc2058c03d00f6032c06183a1007a106405840cb818600f420c807b0742037c04e80ca81bf015c061803d083201ec1d0833501b302742b5805f067a230c07340c3807a0e8420c840d0a4e00f41d08419081a015c06180cb854e1592061c419081a0e8419a88090ad60b0c09f84a90aa6209413d84ed0d5102c604e852680af00f41d0807b005e106402b80b10196100435d81b300c6030c0e080d8819702c402b803d00f6106404e83a10a4d018e119822d09961f2403140b18196015e01e807b0832015c04e803d00ae01ec1d083f9038202c420086bb0366036620c83f309c902c60e083a1083215340d986bb065615ac02f80b10679015e1d08419081a01ac201827b0206015a065c03d074203d204ec1e3013a0ecc205409d8296070406c81e308160ee41db81f480f700f404e807b0832037c1b980f90d42197c15a84010d1e0a9c1cf802f058612a425d84ef072606a406588d306920a64168884704f20be207cc09d00f600f420c8373073e03e43a886d7056a21d207cc39f037200a412386e5080200a40dc88410fea212a06fc07b0d3a01ec3a6809d00f600f420c8373073e06e401482470dc1027601e838900f61d3c34f803d0ef20cac200802903721f94156847880f701ec06f803d013a1a5c34982a70cba0ad403284af09ba0ccc1ac887c813b01ec06f803d01f206b41d0809d0cce0ad419a82c3095212bc277847f09ba071c1138374813b0a9c159809c81f306b403d80df007a0e4c359407b807a037c1d081b301f201ec36d82b5066a0d9203dc10f054e01ec01e410f807a037c1d080f904561d6a07cc5f3104a12a41d087fa80f706cc03d40df81be1aec01386f701cb0c9c43240df81ca00f41d080df01f101ee1d0807b02720b44224887309a60d241bc40f981ca0e8420c869505ce05f41a7836d03360de2030c02f046100560d480150ac615a42928061027e151c0eb855080f703ec200813900f6111c15688d881eb1064035840d1191037e195807b055a2172055c0570a4d017e29e81370ad5015e09a853c807b00f402b805f0d4a0e3c115878080bf015c01e804d08460cec02f869d054e035c19486a080bf108c1c5805f04561b9202fc0ab00860a9c1c5802f004e2314053805f061902ae1c5822b0ee5015e01e804d00ae02ac35b866b0d920e5c15387e9082a03d2055c0df01560e5c11587b081570a9c3f4841502ea0e5c055822b0e0102ae1cb80aa81bf0e5c115879c80af00f41d1804d01f2015c3f4835901be19b415a881f0665037e20a80df0cce1fa40ba82a7074602aa06fc2a706760ca406b40578d721acc19d866300e20e8c19482d310be037c25482ef00ae19dc02f86a881f30e9401e40f582ea02ae0e3854e814f0a7c00c80a6807b00f434f80ab01f61de2055c04d007a108c34f86e30efa17942f487790ee2010c05582d3054e017c14f871905b20244177802705760dbc03787cb0882111422387b902de122c1f1845d097e04440878295001a027c04d82ff00fe08941e683ff03920592055c0ab0ef9017e146833b01a6047c09988c100be005a055c06b004e056a01ec04d007a02ac36040b19186006a055c6bf0d6219940e3838d054e1fa420a81750a9d00f6026803d01f2082c035403d807a1bf405887aa807b013407a80ab00d6082c37d87a3004e01ac30386030f960b4c2208445088e1ee4232845d097e230c3df84c50e52002401e803b0222088c177809b05fe02f413f40ab81f21e6c3d181af0df6071c03c84490882111423f87b908ba1efc000800905a6026c05983910156076207ac04d022e1bdc02680f50416046a07ac06b01f206cc19d80790892134c23f84dd071a071c271819101ea076a08bc12d064603ec08b4133823e04040a2411780d60a341c685bd0b8206cc19d8303024601e42248441088a111c269846508ba138c37483fd080e0ffc21a81330d9a0bbc01382d30122117c111885d013e026c135822505ca02d408b82c908d6121424a834b03dd04ce080884f04e60bda096c0fb064601ac08dc28d03660cec03c844909a6137427187e1032102c60d9832700f102ae0bd8068809f071c1c681af089e1154277847f09c6095c0ed404d809e01343be80b10f020c5c174885d0d49013e02680b102b2013c0558681064a)))) (q (q (ReplayFast.packedGroup 6 0xa4159807e80530114026868b003e011402686c70cd6010425383b4803f0114026801f00be00a43a2405f808a017a014c01f010200041538045009a006415987690e0200a41c78337048e21440d4873510ce1712040c045009a1b1200fc2a9008a01343458045003e0acc1c78001054e010c3f4802f0586020405187eb003213ac10780a4810312ac25a8001054e010c14f82d910e60b4416f404580020a9c0218045005e005401980830022081410c87e909d6094416b887280fb06f403b4079838601de0c6802f029605c4402404d809a0186236800080bb0a9c00c404f868e17c4275404d809e013401b805f00ba06e446e872e80bb0e2c1b7805d0f6a1cba02ec33700ba217a026c04f07160acc1b780010fd20d6402686a1003e1a24333885f095e12c426e84750702071402f869706d606dc35688f7012a19ea027c38b0456013a02fc1bd00bd013e02781a900021fa400f835906de0e2c159885f095e13741c081c5068e068202fc001054e010c14f82dd0fd201440c6878f00be0d140ab835e80bf0a9c021829f05b60114017887301920282027c2b306de0e2c00087e906b2007c42f84af09ba0dfc1c0826d038a12a42778037060601341c98375081207fc27a83d5009e1a0c3468207051606fc47b84fd00e6031a027c2b306de0e2c00087e906b2007c42f84af09ba0e0425484ef06ea0a9c2aa834910e60b4420484bb006e0384000836f10fe013c0e2836f11ee059c348404f82ce19c2026c1d30746013c04483ad00c21064026404f83a600de0448001005e0a9c02187d7053d007e19483370d1100060008081006e017c0d980c100fa03441f88203038e05ec1a4808b108201dc03c84db003e0ca402786390fce191a045c037038e017c22088250f7202b42624081806e000402f81b309c200dc02f83a30ff1000600080c10c3e183c01b80b300be0e8c2a084af094e13743dc808a8003030430e83290c1e00dc04080c10c1e0ad401b805f019612a4253845b0f720a1c3df82ef0002002430888c30aae184a068c0c10652189a02fc0c10c4219543e588250952030402f8654819721bc01b405f80be00da060c217006d020631085750c3a18640d8840901020dd2059c2b5016501f6194807c81670ac431440ad820e030201cc185029100de01c80ad006e18fa056c039006e1a8437280ad01661e0415a80f305c2235c18640b38dca12343a840ad8d42049438d40958212084a01cc0370072195430e82b3092e18e404a837d004e191c0dd88a6812b18c42af85b080fb0c743294063836e059a01cc039006e0254380803700fa0e3c031409580fa009405988ab0db6025446e86d4812b02b404a88a503021b3a059c07d00420e2c29a40ab8c8a239c41a407d8cce0da4362405b837206ec3aa4039806e016c01c4063804214d202dc38b00c6008402d82b3016601f418f833d0586214425380db0f7202ac04280d681570a2405540b380420acc37f831d092e214436d837d01c501f6031805b006a0a2c01082b30582210c3f6852b101e12a425381c502f602cc0d481b9104a1ee40f481e70ffa01f404280db020e050c21882630b62032c44983c48197091438a405b8566018c056838b00b502b613e86ea80c70da4333404587d2048201cc38f0072018c02240ab806a08f43c34063837e068c0e280d10e01011602282b30896038c3fe4045808a19f433586c7036a044a02bc16d0f5900e601c804500420c7429a8702808b0c7436340398afa00e416384a9104a04ba01cc3d30cd500de01b80570c2e0acc321838b007216e403180ab008a18b2055c8c311fa18ca031c64307160acc0cc864080af00dc154857f0cbd01063dc8040808b0bbc0748056806f00dc0314041821a011402040638552018a03fc38f11f9018e31080630c220ca409d885e80c7018c307862106de0e2c03f861f11860214310836f071601fc30f88c3048a18841c582b30c26222c25884750952116c0788331018a035c16980b911121064171812b0a0a000c283810b015a058203fc071093e14fc00684a70f7213cc4318611038a23da031c2a90c3203f4310840906520b4c409885e80af0ca4037838b056616dc0028850808b06242a14037806e02ac0128063055215fc33084090b260e2c1b78329057e12a425d84ef01d605ac1b883750cb219741a481a90062052c32284cd0316221c02288b4806f015c0428063018601fc32d8591049e163401b407f87160acc01a80cb0662222c25384ab0f7210f403f81c5037e035c145881703cd035e1a183ab0a45032e170848d107e071433f84a9112611c423380c701ba05e2061c38b0455015e159828900c60e2c154857f057e12a425d81bf05a6015c46180b7069a19a205bc1011121018e154857f0cd500de05b8063006d02c6188833b082d02ae154857f0cc5027615486b6812b047c06987f300f7092404a8153038603540c980d280db0384261876c80cb03c409880f680ab08ec203805480c720fc21f849880ab0ffc38e403781e200da020c2e90af500e61b7838b094100de05b8331107e12a425584b108b610f423a8597104601543dd812b05aa002401c80370306099c243804080c30ebc1a0815e80bf0ca44374057829a196201ec32709d900561d6803d00ae00543be805f054e10640308211085d017e02b8777002b) (q (ReplayFast.packedGroup 6 0x7c0df8043054e00bc02e8867014d005e078836f071210043e984c1097a134c22e88b906e20554001401388ba004a003c123000d004e01188308023053c2f840078022001c00a80170886004a00bc017004200aa00bc0150027009c00c400783a600940088009005200d400d8013037a110c1b782bb00e203441c3802705a603ec174884d07c212e425e806b08ca122c22e8289047e003c04f80c703f6001a009c1d3004a110c181814b037a0dbc0188151057601c404a8107021202cc01382d301f6056c03588c3002e015402c821d008e06140e680970026067c166825d0a5d0166177809103c60b4c03d81a500b208dc11180cf08d2116425c82af01360bec17284fe80f7078c0a58241037a0b5c0fa835f05b60a7413482a480ab0244169838706de0aec0e281c90396067c11b80cf099e116413a809b013e02f405a8486806b0364014803480a70df40354035814200d401080a909be06ec21d806b104a0df41ab4029810620e405680831072028c070818d006206f40a581eb039a073c17a8895004e056c035401b8886039a008c0090052003402a80d7003e20ec07b82e9037a03e41b782bb00e20b4c05d802300a601ac144801106fa006a02ac00d01f2015400f406780f6034a02ac83b01ee06f4033836f057601c402a82d30176008c029806a80cf052c0de804b00c20bbc079811f099a069412680590162213a02cc03105ba0b6c0a980aa80ab0a24461801b0021014e20480fd05fe12e425e848b08ba003c04d402b81b6039406c4019813203940734009801203d404080cb01f6104c06f401781a2230c0634011849e02ec169810101fe004407988c3000e035c0fd8131079500461b782d30576058c177845908ba118c09380cf02de12f414a829304d6015417f400186de000403580b7036e07f4204846108ba134c24984bd06ee096c12c82ff06a20d2c13282ef05d60bb438e81f08013004400a80870052009c004401183a6009400c80110056110c0298017085a039a00bc083002d014e21680e08057226c06c401180fe110c0458067004e038c0ad806b015e00bc02182a7002203540534019801a01cc0158019006a02ec0bf8053087613bc22d816301e6016407c40b7800205dc0354059869e0fd446988d1035206dc07583fd00d60a4405b401981ee020c00f8017840a0a9c241801908da005c02c4009821a065c1d680090a2610e41c380dc8207104c07040018002040a086c001065d006e000801a8217000446741098002160a083c0010b1101ae000806a820300042d140ff8002169a07cc0010d7d03de000861a81eb000434340f3800219e2075c0010d8103a600085c281cf000432840e380021d92070c0010f35037e000873e81bb00043be40db80021de206cc0010f45035e00086bc81a3000432740cd80021cc2065c0010e75032600086cc818f000431740c380021c82060c0010e3102ce000864a815f00043ac40ad80021e62051c0010bf50286000864c813b000431a4099800218f204ac0010b0d022e000863681030004396407f80021d82039c0010d29019e00085de80c7000434f4061800216a202fc0010da5016e00086f880af000436c405180021bda026c0010b7d011600086ee80830004312403b8002199201bc0010df500ce00086fc801700043714009800218f431b8651035a000431e86370ca2071c1c8802b04120764005800908f900a6000869f002a114430d401f80021ac2006c0010d75002623b811c800b0b4c47a4001801a001400f800900521e243ce8001002a007c0dd889b0eb621fc1a488fe8053007c00286b2801b002400f80050f3a000435985fd002a020c0198289005e226c3ad818d07f216bc14182f48013001400f81730f3a2374359400782020262002c01f013a007c00280c30cc50016194838b06de0acc00f800902e6000400a808310be12a425784a709de137401b81a9000a00a4003887f06920dc420488750d51001e000818d0f7201c41c5836f05660a6c0f681c5075620ac43185430832003401d800704de127c08a82ed098d00a60d484ef104a0dbc014884700b601040318692800b217c25387b9095220941c582ef116e001c00284fb09f213cc0a383ab06761ad201bc85f095205cc0008555069221fc277837508120ff4412836f056600040418041037e00dc27b80730051010635488410ea900de14481bf016d00a633b88410e2500260048331003e00a43bb86f510de12a4253845b0f721582014c38b0566002400f80290dc2225c331402982460024044833107160acc00f83ad10ea01c4198838b09f616dc17582ed10be0acc066836f095e13741ef84a70f7212a4277869d0b3a19dc1148333098a09d4354835b02160ec412284910472146a004c38f003e0acc198800910ea198a004c2b3066221d403382b306620b0c25484ef0976048c0288001005e1adc2d08677001206f443f814b069200fc26681870d52224c1fc87ee8013019c33b86b706de0acc19882c3096211d425387b90952116c277869302d60d3c0b386a911a60dc40d482450d720ff414580f1005609840fd8029038a218c004800705e6027a014c3f7034d007e0308045006e011402680290e8a0104014801f0566011402687ad00ae1c04086838f015e0b0a020c08100530104014801f008a013422b87488083) (ReplayFast.packedGroup 4 0x36c076802700ea111c25f8473088a1174000836f08a6001406040018002003400e80e6800300043558008802302fc19683bc801b0124008800c803b0004004836f001a00441c380a108a6128402980c68023001c00e801101c100760c6807d00d100461b7814b003a074c012818d005a00040038387094201ac1fc8241014a01a4008803f11260734051821e803b06f40c68007015a01dc034401b837e23e2002c32d017200142ab8129003301ac046856e8023000400480ad093a030a006c001003200bc00d800d054e010c1508011009e0d7c16b8298801b002400080ed001a000200dc02f0002001c0df810b001a0a9c021805d020a007415080a7012608bc0f081e50fd608d447284ea8033039c44d808a801b040c057400980020024003844301950026003809d001a001c06f80010196009c004815b00f201aa006c0070012063403482008003001c000800d0032006c024808500c20cb405f804b00620124062850d05a603c419f850b0a0a04140e18509003e0a5c01c807a8037001c07a4019800e00040068009017e01240628073010a03e41a782d30a1e142c14b85088003000400680f701f2001c07a80b905a60cb40c6802d037a052c40281fb00ca01ac1fc80a500d2007a000c00d01ee002407c807301fe040416980b90002))) (q (ReplayFast.packedGroup 3 0x214062832d107a0044036845704be1434222844704420d0c22e84730832155c3dd808f02310016020800b00a200ec07d82d300de0024074803706de0034064801500ae001402d82b7109a1e3425e800f002500560dc88f11186016a006c1690081002e035803b004e01440ad80368013014401d800b05a603ec013800900be0cb405c87cb00da111422380c908ba11cc2ab812901de0062004c051007603ec1698015008202ec14087ca800f03ec16983010271001608f81d3004a019a000c0070002001407a80cd007a037a002c005038e00040038089075a0e4428b833911ca074410d820c800b000403180dd0002) (q (ReplayFast.packedGroup 2 0x2402680e900a200ec169802700160014017800d00be0cb405c806d019200dc001830b00ad000e01382d3065a02e403680c901f6005c0dc80330272001c145844507fa117400181fb00350036002803b0012014401b8083085a015c41c8044800b002c127803b004e0144169800903a6010405d800500be) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13492 : (runProg 6 (evenMask 217) (s13492,get4 s13492 0) p13492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h35 h36 h38 h44 h52 h55 h71 h74 h85 h98 h102 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u104 := (R u102 (R u101 (R u98 Z1932 98) 101) 102)
  have u110 := (R u102 (R u101 (R u98 Z1936 98) 101) 102)
  have u118 := (R u102 (R u101 (R u98 Z1937 98) 101) 102)
  have u70 := (R u102 (R u101 (R u98 Z1938 98) 101) 102)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13492 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1344,Z3172,(R (R Z6606 u104 104) u110 110)⟩,⟨(R Z324 u8 8),Z1632,Z3551,(R Z6934 u70 70)⟩,⟨Z700,(R Z2355 u38 38),Z4657,(R (R (R Z7160 u71 71) u110 110) u118 118)⟩,⟨(R u52 Z1008 52),(R u55 Z2829 55),Z5982,(R (R Z7675 u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z36 1),(R u27 Z1395 27),Z3269,(R (R Z6728 u70 70) u118 118)⟩,⟨(R u10 Z485 10),(R (R Z1814 u97 97) u103 103),Z3663,(R (R Z6976 u70 70) u110 110)⟩,⟨Z760,(R u44 Z2442 44),(R (R Z4865 u8 8) u36 36),(R (R Z7362 u35 35) u104 104)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z2874,(R (R Z6068 u35 35) u70 70),(R (R Z7803 u104 104) u110 110)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1475 85),Z3372,Z6824⟩,⟨Z596,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3747,(R (R Z7015 u70 70) u104 104)⟩,⟨Z824,(R (R Z2485 u104 104) u110 110),(R Z5378 u36 36),(R Z7467 u104 104)⟩,⟨(R u85 Z1126 85),(R u121 Z2941 121),(R (R Z6139 u71 71) u104 104),(R u85 Z1126 85)⟩⟩,⟨⟨Z186,Z1548,Z3418,(R (R Z6890 u70 70) u71 71)⟩,⟨Z675,(R Z2220 u108 108),Z3837,(R (R Z7109 u35 35) u71 71)⟩,⟨Z921,(R u52 Z2651 52),(R Z5776 u36 36),(R (R Z7540 u104 104) u110 110)⟩,⟨Z1239,(R u57 (R u27 Z3014 27) 57),(R Z6390 u118 118),Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u27 Z1377 27),Z3178,(R (R Z6662 u110 110) u118 118)⟩,⟨(R (R (R Z403 u70 70) u71 71) u104 104),Z1646,Z3574,(R (R Z6940 u70 70) u110 110)⟩,⟨Z726,Z2414,(R (R Z4741 u8 8) u36 36),Z7296⟩,⟨Z1021,(R u55 Z2861 55),(R Z6000 u104 104),(R (R Z7699 u35 35) u110 110)⟩⟩,⟨⟨(R u1 Z41 1),(R u91 Z1421 91),Z3275,(R Z6743 u71 71)⟩,⟨(R u91 Z546 91),(R u37 Z1879 37),Z3690,(R (R Z6983 u35 35) u70 70)⟩,⟨(R Z799 u8 8),(R u44 Z2446 44),(R Z4900 u8 8),(R (R Z7374 u104 104) u118 118)⟩,⟨Z1095,Z2879,(R (R Z6072 u70 70) u104 104),(R Z7811 u104 104)⟩⟩,⟨⟨Z141,Z1483,Z3378,Z6834⟩,⟨(R (R Z617 u74 74) u108 108),Z2086,Z3763,(R (R Z7035 u70 70) u118 118)⟩,⟨(R u65 Z859 65),Z2541,(R Z5469 u36 36),(R Z7480 u118 118)⟩,⟨(R u55 Z1167 55),(R u121 Z2945 121),Z6250,(R u55 Z1167 55)⟩⟩,⟨⟨Z191,(R u27 Z1560 27),Z3446,(R (R Z6896 u70 70) u71 71)⟩,⟨Z680,(R u37 Z2278 37),Z3866,(R (R Z7120 u71 71) u104 104)⟩,⟨Z933,(R u52 Z2665 52),Z5847,(R (R Z7554 u110 110) u118 118)⟩,⟨Z1249,(R u121 (R u91 Z3041 91) 121),(R Z6463 u104 104),Z1249⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u91 Z1381 91),Z3211,(R Z6715 u70 70)⟩,⟨(R u10 (R u1 Z411 1) 10),Z1652,Z3596,(R Z6948 u70 70)⟩,⟨Z738,(R (R Z2434 u103 103) u109 109),(R Z4747 u8 8),(R Z7304 u118 118)⟩,⟨Z1032,(R u55 (R u52 Z2866 52) 55),(R (R Z6031 u70 70) u71 71),(R (R Z7709 u104 104) u118 118)⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u91 Z1429 91),Z3304,(R Z6773 u110 110)⟩,⟨(R u91 Z558 91),(R u37 Z1960 37),Z3696,(R (R (R Z7001 u35 35) u70 70) u104 104)⟩,⟨Z814,Z2450,(R Z5151 u36 36),(R Z7426 u104 104)⟩,⟨Z1110,(R u57 Z2929 57),(R Z6110 u71 71),(R (R Z7841 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1501,Z3385,(R (R Z6860 u104 104) u118 118)⟩,⟨(R Z665 u69 69),Z2117,Z3811,(R Z7070 u71 71)⟩,⟨Z883,Z2559,Z5747,(R Z7506 u110 110)⟩,⟨(R (R Z1199 u71 71) u119 119),(R u121 Z2974 121),(R Z6282 u118 118),(R (R Z1199 u71 71) u119 119)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u91 Z1592 91),Z3470,(R Z6918 u70 70)⟩,⟨(R u10 Z684 10),(R u37 Z2291 37),Z3883,(R (R (R Z7139 u35 35) u71 71) u110 110)⟩,⟨(R u91 Z971 91),(R Z2774 u38 38),Z5871,(R (R Z7652 u35 35) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z3102 u108 108) u116 116),(R Z6502 u104 104),(R u57 (R u27 Z1267 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1387 91),Z3264,(R Z6720 u70 70)⟩,⟨(R u10 Z480 10),(R u98 (R Z1762 u97 97) 98),Z3618,(R Z6954 u70 70)⟩,⟨Z750,Z2438,(R Z4834 u8 8),(R Z7335 u104 104)⟩,⟨(R Z1040 u116 116),(R u52 Z2870 52),(R Z6046 u70 70),(R (R (R Z7770 u35 35) u104 104) u110 110)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1468 u21 21),Z3351,(R Z6800 u110 110)⟩,⟨(R u44 (R u10 Z578 10) 44),(R u37 Z1973 37),Z3742,(R (R Z7008 u35 35) u70 70)⟩,⟨Z819,Z2455,Z5176,(R (R Z7455 u35 35) u110 110)⟩,⟨Z1114,(R u121 Z2933 121),(R (R Z6134 u35 35) u71 71),Z1114⟩⟩,⟨⟨Z175,Z1525,Z3412,(R (R Z6885 u70 70) u71 71)⟩,⟨(R (R Z670 u69 69) u109 109),Z2170,Z3820,(R (R Z7087 u71 71) u104 104)⟩,⟨Z906,Z2594,Z5751,(R (R Z7531 u35 35) u104 104)⟩,⟨(R Z1224 u8 8),(R u121 Z2978 121),Z6354,(R Z1224 u8 8)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z1620,Z3495,(R (R Z6924 u70 70) u104 104)⟩,⟨(R u10 Z688 10),(R Z2350 u38 38),(R Z4023 u8 8),(R (R Z7147 u71 71) u104 104)⟩,⟨Z985,(R Z2779 u38 38),(R Z5958 u71 71),(R (R Z7661 u104 104) u110 110)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u57 Z3117 57),(R (R Z6570 u35 35) u104 104),(R u121 (R u91 Z1296 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1351,Z3173,(R (R Z6617 u104 104) u118 118)⟩,⟨Z396,Z1634,Z3563,(R Z6935 u70 70)⟩,⟨(R (R (R Z719 u70 70) u74 74) u110 110),Z2382,Z4659,(R (R Z7164 u71 71) u118 118)⟩,⟨(R u52 Z1009 52),(R u55 Z2830 55),(R Z5997 u104 104),(R Z7677 u110 110)⟩⟩,⟨⟨(R u10 (R u1 Z37 1) 10),(R u27 Z1396 27),Z3271,(R Z6730 u70 70)⟩,⟨(R u27 Z524 27),(R Z1815 u97 97),Z3666,(R Z6977 u70 70)⟩,⟨Z777,Z2443,(R Z4885 u8 8),(R (R Z7364 u35 35) u110 110)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z2875,(R (R Z6069 u70 70) u104 104),(R (R (R Z7805 u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R u65 Z118 65),Z1476,Z3373,(R Z6826 u118 118)⟩,⟨Z608,(R (R Z2035 u8 8) u38 38),Z3749,(R (R Z7022 u70 70) u110 110)⟩,⟨Z826,(R (R (R Z2487 u104 104) u108 108) u110 110),(R Z5379 u36 36),(R Z7474 u110 110)⟩,⟨Z1132,(R u121 Z2942 121),(R (R Z6140 u71 71) u104 104),Z1132⟩⟩,⟨⟨Z188,Z1550,Z3420,(R (R (R Z6892 u35 35) u70 70) u71 71)⟩,⟨(R u10 Z676 10),(R Z2221 u108 108),Z3841,(R (R Z7110 u71 71) u104 104)⟩,⟨Z930,(R u52 Z2658 52),(R Z5783 u36 36),(R Z7541 u104 104)⟩,⟨Z1240,(R u121 (R u91 Z3029 91) 121),(R Z6458 u35 35),Z1240⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u91 Z1378 91),(R (R Z3205 u110 110) u118 118),(R Z6678 u118 118)⟩,⟨(R (R Z405 u70 70) u104 104),Z1647,Z3575,(R (R Z6943 u70 70) u118 118)⟩,⟨Z732,(R (R Z2429 u103 103) u109 109),(R Z4742 u8 8),(R Z7298 u35 35)⟩,⟨Z1026,(R u55 Z2862 55),(R Z6018 u118 118),(R Z7700 u35 35)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u91 Z1423 91),Z3277,Z6764⟩,⟨(R u91 Z548 91),(R u37 Z1880 37),Z3691,(R (R Z6984 u70 70) u104 104)⟩,⟨(R Z803 u8 8),(R u44 Z2447 44),(R Z5012 u36 36),(R (R Z7385 u110 110) u118 118)⟩,⟨Z1107,(R (R (R (R Z2906 u104 104) u116 116) u118 118) u119 119),(R (R Z6078 u70 70) u110 110),(R (R Z7816 u104 104) u118 118)⟩⟩,⟨⟨Z149,(R u85 Z1487 85),Z3380,(R (R Z6848 u35 35) u104 104)⟩,⟨Z618,(R u121 Z2093 121),Z3794,(R Z7053 u71 71)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2548,Z5503,Z7482⟩,⟨(R u55 Z1168 55),(R u57 Z2951 57),(R Z6258 u35 35),(R u55 Z1168 55)⟩⟩,⟨⟨Z192,(R u27 Z1565 27),Z3463,(R (R (R Z6898 u70 70) u71 71) u118 118)⟩,⟨Z681,(R u37 Z2281 37),Z3868,(R (R Z7122 u71 71) u110 110)⟩,⟨Z934,(R u52 (R Z2670 u36 36) 52),Z5848,(R Z7558 u118 118)⟩,⟨Z1250,(R u52 (R u44 Z3069 44) 52),(R Z6470 u110 110),Z1250⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1383 91),Z3234,(R Z6716 u70 70)⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1677 1) 37),Z3603,(R (R Z6950 u35 35) u70 70)⟩,⟨Z739,Z2435,(R Z4795 u8 8),(R Z7311 u35 35)⟩,⟨Z1036,(R u55 Z2867 55),(R (R Z6032 u70 70) u71 71),(R Z7711 u104 104)⟩⟩,⟨⟨Z88,(R u91 Z1430 91),Z3314,Z6781⟩,⟨Z565,(R u55 (R u37 Z1961 37) 55),Z3697,(R (R (R Z7003 u35 35) u70 70) u110 110)⟩,⟨Z816,Z2451,(R Z5153 u36 36),(R Z7436 u104 104)⟩,⟨Z1111,(R u121 Z2930 121),(R Z6114 u71 71),Z1111⟩⟩,⟨⟨(R Z165 u36 36),Z1507,Z3386,(R Z6869 u110 110)⟩,⟨(R (R Z666 u69 69) u109 109),(R u44 (R u10 Z2130 10) 44),Z3816,(R (R Z7074 u71 71) u104 104)⟩,⟨Z898,(R u98 Z2577 98),Z5748,Z7507⟩,⟨Z1201,(R u121 Z2975 121),Z6294,Z1201⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u91 Z1596 91),Z3472,(R Z6920 u70 70)⟩,⟨Z685,Z2335,Z3885,(R (R Z7140 u35 35) u71 71)⟩,⟨(R u91 Z977 91),(R Z2776 u38 38),Z5872,(R (R Z7654 u35 35) u110 110)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z3103 u108 108) u116 116),(R Z6503 u104 104),(R u121 (R u91 Z1284 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1388 91),Z3265,(R (R Z6723 u70 70) u104 104)⟩,⟨(R u10 Z481 10),Z1811,Z3619,(R Z6971 u70 70)⟩,⟨Z751,Z2439,(R Z4845 u8 8),(R Z7337 u110 110)⟩,⟨(R Z1041 u116 116),(R u52 Z2871 52),(R Z6054 u70 70),(R (R (R Z7773 u35 35) u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z99 1),(R Z1469 u21 21),Z3352,Z6801⟩,⟨(R u44 (R u10 Z580 10) 44),(R u55 (R u37 Z1974 37) 55),Z3743,(R (R (R Z7010 u70 70) u104 104) u110 110)⟩,⟨Z820,Z2471,Z5187,(R (R Z7462 u104 104) u110 110)⟩,⟨Z1115,(R u121 Z2934 121),(R (R Z6136 u35 35) u71 71),Z1115⟩⟩,⟨⟨Z180,Z1526,Z3413,(R (R Z6886 u70 70) u71 71)⟩,⟨Z671,Z2207,Z3823,(R (R Z7089 u71 71) u110 110)⟩,⟨Z910,(R u55 (R u52 Z2595 52) 55),Z5752,(R (R Z7533 u35 35) u110 110)⟩,⟨(R Z1225 u8 8),(R u121 Z2981 121),(R Z6366 u35 35),(R Z1225 u8 8)⟩⟩,⟨⟨(R Z272 u38 38),Z1621,Z3545,(R (R Z6926 u70 70) u110 110)⟩,⟨(R u10 Z689 10),(R Z2351 u38 38),(R Z4035 u8 8),(R (R (R Z7149 u71 71) u104 104) u118 118)⟩,⟨Z989,(R u55 Z2810 55),Z5966,(R Z7662 u104 104)⟩,⟨Z1307,(R u121 Z3144 121),(R (R Z6572 u35 35) u104 104),Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1356 u74 74),Z3174,(R (R Z6618 u104 104) u118 118)⟩,⟨(R (R (R Z401 u70 70) u71 71) u104 104),Z1640,Z3566,(R (R Z6937 u35 35) u70 70)⟩,⟨(R (R (R Z723 u70 70) u74 74) u110 110),Z2398,(R Z4733 u8 8),Z7293⟩,⟨Z1016,Z2859,(R Z5998 u104 104),(R Z7679 u118 118)⟩⟩,⟨⟨(R u1 Z38 1),(R u27 Z1397 27),Z3273,(R (R Z6740 u71 71) u104 104)⟩,⟨(R u91 Z541 91),(R (R Z1817 u97 97) u103 103),Z3670,(R (R Z6979 u70 70) u118 118)⟩,⟨Z787,Z2444,(R Z4898 u8 8),(R (R Z7367 u35 35) u118 118)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R u52 Z2876 52),(R (R Z6070 u70 70) u104 104),(R (R Z7807 u104 104) u110 110)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1481 85),Z3375,(R Z6831 u104 104)⟩,⟨(R (R Z613 u74 74) u108 108),(R (R Z2036 u8 8) u36 36),Z3750,(R (R (R Z7024 u70 70) u110 110) u118 118)⟩,⟨Z827,(R u121 Z2516 121),Z5404,(R (R Z7476 u110 110) u118 118)⟩,⟨Z1148,(R u121 Z2943 121),(R (R Z6158 u71 71) u118 118),Z1148⟩⟩,⟨⟨Z189,(R u27 Z1554 27),Z3441,(R (R (R Z6893 u70 70) u71 71) u104 104)⟩,⟨(R u10 Z677 10),(R u44 Z2230 44),Z3854,(R (R Z7112 u71 71) u110 110)⟩,⟨Z931,(R u52 Z2660 52),(R Z5784 u36 36),(R (R Z7543 u104 104) u118 118)⟩,⟨Z1243,(R u121 (R u91 Z3038 91) 121),(R Z6461 u104 104),Z1243⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u91 Z1379 91),(R (R Z3208 u110 110) u118 118),(R Z6706 u118 118)⟩,⟨Z406,Z1648,Z3589,(R Z6945 u70 70)⟩,⟨Z733,(R (R Z2430 u103 103) u109 109),(R Z4744 u8 8),(R Z7299 u104 104)⟩,⟨Z1027,(R u55 Z2863 55),(R (R Z6029 u70 70) u71 71),(R (R Z7706 u104 104) u110 110)⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1424 91),Z3279,Z6767⟩,⟨(R u91 Z554 91),(R u37 Z1885 37),Z3692,(R (R Z6986 u70 70) u110 110)⟩,⟨Z808,(R u44 Z2448 44),(R Z5078 u36 36),(R Z7403 u104 104)⟩,⟨Z1108,(R (R (R (R Z2908 u104 104) u116 116) u118 118) u119 119),(R (R Z6090 u70 70) u118 118),(R (R Z7834 u110 110) u118 118)⟩⟩,⟨⟨(R Z162 u8 8),(R u85 Z1493 85),Z3382,(R (R Z6857 u104 104) u110 110)⟩,⟨Z640,(R u121 Z2100 121),Z3795,(R (R Z7060 u71 71) u104 104)⟩,⟨(R u65 Z866 65),(R u52 Z2552 52),Z5504,(R Z7503 u35 35)⟩,⟨(R u85 Z1175 85),(R u57 Z2953 57),(R Z6270 u110 110),(R u85 Z1175 85)⟩⟩,⟨⟨Z193,(R u27 Z1571 27),Z3465,(R (R Z6900 u70 70) u71 71)⟩,⟨(R u10 Z682 10),(R u37 Z2284 37),Z3875,(R Z7123 u71 71)⟩,⟨Z935,(R u52 (R Z2673 u36 36) 52),Z5869,(R Z7635 u104 104)⟩,⟨Z1253,(R (R Z3099 u108 108) u116 116),(R Z6482 u118 118),Z1253⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1384 91),Z3247,(R Z6717 u70 70)⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1678 1) 37),Z3613,(R (R Z6951 u70 70) u104 104)⟩,⟨Z747,(R u44 Z2436 44),(R Z4809 u8 8),(R Z7314 u110 110)⟩,⟨(R Z1037 u116 116),(R u55 Z2868 55),(R Z6038 u70 70),(R (R Z7720 u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z89 1),Z1446,Z3316,(R Z6785 u104 104)⟩,⟨(R u44 (R u10 Z569 10) 44),(R u37 Z1962 37),Z3703,(R (R Z7004 u35 35) u70 70)⟩,⟨Z817,(R u44 Z2452 44),Z5161,(R Z7441 u118 118)⟩,⟨Z1112,(R u121 Z2931 121),(R Z6122 u71 71),Z1112⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z1513,Z3388,(R (R Z6871 u110 110) u118 118)⟩,⟨(R (R Z668 u69 69) u109 109),(R u10 Z2136 10),Z3817,(R (R Z7076 u71 71) u110 110)⟩,⟨Z901,(R u98 Z2587 98),Z5749,(R Z7513 u35 35)⟩,⟨Z1203,(R u121 Z2976 121),Z6302,Z1203⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u91 Z1597 91),Z3475,(R Z6921 u70 70)⟩,⟨Z686,Z2339,Z3886,(R (R (R Z7142 u35 35) u71 71) u118 118)⟩,⟨(R u91 Z980 91),(R Z2777 u38 38),(R Z5953 u70 70),(R Z7655 u35 35)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u57 Z3106 57),(R Z6504 u104 104),(R u121 (R u91 Z1293 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u91 Z1390 91),Z3266,(R (R Z6725 u70 70) u110 110)⟩,⟨(R u10 Z482 10),(R (R Z1812 u97 97) u103 103),Z3620,(R (R Z6973 u35 35) u70 70)⟩,⟨Z753,(R u44 Z2440 44),(R Z4855 u8 8),(R Z7345 u104 104)⟩,⟨(R u85 Z1073 85),(R u52 Z2872 52),(R (R Z6065 u35 35) u70 70),(R (R (R Z7784 u35 35) u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z100 1),Z1470,Z3353,(R Z6821 u104 104)⟩,⟨(R u44 (R u10 Z581 10) 44),(R (R Z2032 u36 36) u38 38),Z3745,(R (R Z7011 u70 70) u104 104)⟩,⟨Z821,(R (R (R Z2482 u104 104) u108 108) u110 110),Z5188,(R Z7463 u104 104)⟩,⟨(R u85 Z1122 85),(R u121 Z2939 121),(R (R Z6137 u71 71) u104 104),(R u85 Z1122 85)⟩⟩,⟨⟨Z181,Z1532,Z3415,(R (R Z6887 u70 70) u71 71)⟩,⟨(R u10 Z672 10),Z2214,Z3824,(R Z7090 u71 71)⟩,⟨Z916,Z2636,(R Z5770 u36 36),(R Z7534 u35 35)⟩,⟨(R Z1227 u8 8),(R u121 Z2982 121),(R Z6370 u104 104),(R Z1227 u8 8)⟩⟩,⟨⟨(R Z322 u8 8),Z1628,Z3546,(R (R Z6929 u70 70) u118 118)⟩,⟨(R u10 Z690 10),(R Z2353 u38 38),Z4327,(R (R Z7151 u71 71) u104 104)⟩,⟨(R u52 Z1002 52),(R u55 Z2821 55),Z5970,(R (R Z7664 u104 104) u118 118)⟩,⟨(R u10 Z1324 10),Z3158,(R (R Z6580 u35 35) u110 110),(R u10 Z1324 10)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u27 Z1363 27),Z3175,(R (R Z6619 u104 104) u118 118)⟩,⟨(R (R (R Z402 u70 70) u71 71) u104 104),Z1644,Z3572,(R (R Z6938 u70 70) u104 104)⟩,⟨Z724,Z2406,(R Z4739 u8 8),Z7295⟩,⟨Z1018,(R u55 (R u52 Z2860 52) 55),(R Z5999 u104 104),(R (R Z7697 u35 35) u104 104)⟩⟩,⟨⟨(R u10 (R u1 Z40 1) 10),(R u27 Z1399 27),Z3274,(R (R Z6742 u71 71) u110 110)⟩,⟨(R u91 Z544 91),(R u98 Z1848 98),Z3689,(R Z6981 u70 70)⟩,⟨Z793,Z2445,(R Z4899 u8 8),(R (R Z7371 u104 104) u110 110)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R u52 Z2878 52),(R (R Z6071 u70 70) u104 104),(R (R Z7809 u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1482 85),Z3376,(R Z6833 u110 110)⟩,⟨(R (R Z614 u74 74) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),Z3756,(R (R Z7028 u70 70) u118 118)⟩,⟨Z828,(R u121 Z2529 121),Z5412,(R Z7478 u110 110)⟩,⟨(R u55 Z1158 55),(R u121 Z2944 121),Z6238,(R u55 Z1158 55)⟩⟩,⟨⟨Z190,(R u27 Z1559 27),Z3443,(R (R (R Z6895 u70 70) u71 71) u110 110)⟩,⟨(R u10 Z678 10),(R u44 (R Z2245 u36 36) 44),Z3861,(R Z7113 u71 71)⟩,⟨Z932,(R u52 Z2662 52),Z5798,(R Z7552 u110 110)⟩,⟨Z1248,(R u121 (R u91 Z3040 91) 121),(R Z6462 u104 104),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1380 91),(R (R Z3210 u110 110) u118 118),(R (R Z6713 u70 70) u71 71)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1649,Z3591,(R Z6947 u70 70)⟩,⟨Z735,(R (R Z2432 u103 103) u109 109),(R Z4745 u8 8),(R Z7301 u110 110)⟩,⟨Z1029,(R u55 (R u52 Z2865 52) 55),(R (R Z6030 u70 70) u71 71),(R Z7707 u104 104)⟩⟩,⟨⟨(R u98 (R u65 Z65 65) 98),(R u91 Z1428 91),Z3282,(R Z6771 u104 104)⟩,⟨(R u91 Z555 91),(R (R u37 Z1888 37) u38 38),Z3694,(R (R Z6989 u70 70) u118 118)⟩,⟨Z810,Z2449,Z5106,(R Z7405 u110 110)⟩,⟨Z1109,(R (R (R Z2910 u104 104) u116 116) u119 119),(R Z6106 u71 71),(R Z7836 u110 110)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z1500,Z3384,(R Z6858 u104 104)⟩,⟨Z643,(R u121 Z2106 121),Z3810,(R (R Z7062 u71 71) u110 110)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u52 Z2554 52),(R Z5547 u36 36),(R Z7504 u104 104)⟩,⟨(R u85 Z1176 85),(R u121 Z2973 121),(R Z6272 u110 110),(R u85 Z1176 85)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u27 Z1572 27),Z3469,(R Z6917 u70 70)⟩,⟨(R u10 Z683 10),(R u37 Z2285 37),Z3881,(R (R (R Z7137 u35 35) u71 71) u104 104)⟩,⟨(R u27 Z945 27),(R u55 (R u37 Z2703 37) 55),Z5870,(R Z7637 u110 110)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z3100 u116 116),(R Z6501 u104 104),(R u57 (R u27 Z1258 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1385 91),(R Z3259 u119 119),(R Z6719 u70 70)⟩,⟨(R Z455 u74 74),(R u98 Z1752 98),Z3614,(R (R Z6953 u70 70) u110 110)⟩,⟨Z749,Z2437,(R Z4822 u8 8),Z7315⟩,⟨(R Z1038 u116 116),(R u55 Z2869 55),(R Z6042 u70 70),(R Z7724 u118 118)⟩⟩,⟨⟨(R u1 Z90 1),Z1447,Z3339,(R Z6798 u104 104)⟩,⟨(R u10 Z576 10),(R u55 (R u37 Z1972 37) 55),Z3727,(R (R (R Z7006 u35 35) u70 70) u118 118)⟩,⟨Z818,(R u44 Z2453 44),Z5174,(R (R Z7453 u35 35) u104 104)⟩,⟨Z1113,(R u121 Z2932 121),(R Z6126 u71 71),Z1113⟩⟩,⟨⟨Z174,Z1516,Z3390,(R Z6875 u118 118)⟩,⟨(R (R Z669 u69 69) u109 109),(R (R (R Z2166 u74 74) u108 108) u110 110),Z3818,(R Z7083 u71 71)⟩,⟨Z904,(R (R Z2589 u116 116) u118 118),Z5750,(R Z7514 u104 104)⟩,⟨Z1212,(R u121 Z2977 121),(R Z6338 u118 118),Z1212⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1606,Z3489,(R (R Z6923 u35 35) u70 70)⟩,⟨Z687,Z2341,(R Z3991 u8 8),(R (R (R Z7146 u71 71) u104 104) u110 110)⟩,⟨(R u91 Z982 91),(R Z2778 u38 38),(R Z5954 u70 70),(R (R Z7657 u35 35) u118 118)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u57 Z3112 57),(R Z6522 u118 118),(R u121 (R u91 Z1295 91) 121)⟩⟩⟩,⟨⟨⟨Z35,(R u91 Z1393 91),Z3268,(R Z6726 u70 70)⟩,⟨(R u10 Z484 10),(R (R Z1813 u97 97) u103 103),Z3661,(R (R Z6974 u70 70) u104 104)⟩,⟨Z754,(R u44 Z2441 44),(R (R Z4861 u8 8) u36 36),(R Z7347 u110 110)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z2873,(R (R Z6066 u35 35) u70 70),(R (R Z7788 u35 35) u118 118)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1473 u21 21),Z3359,(R Z6823 u110 110)⟩,⟨(R u44 Z583 44),(R (R (R Z2033 u8 8) u36 36) u38 38),Z3746,(R (R (R Z7013 u70 70) u104 104) u118 118)⟩,⟨Z823,(R (R (R Z2483 u104 104) u108 108) u110 110),(R Z5376 u36 36),(R (R Z7465 u104 104) u118 118)⟩,⟨(R u85 Z1123 85),(R u121 Z2940 121),(R (R Z6138 u71 71) u104 104),(R u85 Z1123 85)⟩⟩,⟨⟨Z185,Z1547,Z3417,(R (R Z6889 u70 70) u71 71)⟩,⟨Z673,(R Z2219 u108 108),Z3835,(R Z7107 u71 71)⟩,⟨Z920,(R (R Z2642 u116 116) u119 119),(R Z5775 u36 36),(R (R Z7536 u35 35) u118 118)⟩,⟨Z1234,(R u57 (R u27 Z3012 27) 57),(R Z6372 u104 104),Z1234⟩⟩,⟨⟨(R Z323 u8 8),Z1630,Z3550,(R Z6932 u70 70)⟩,⟨Z691,(R Z2354 u38 38),Z4591,(R (R Z7158 u71 71) u110 110)⟩,⟨(R u52 Z1005 52),(R u55 Z2827 55),Z5974,(R Z7666 u104 104)⟩,⟨Z1329,Z3166,(R (R Z6590 u35 35) u118 118),Z1329⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13492 ok13492)
